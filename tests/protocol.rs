use ed25519_dalek::{Signer, SigningKey};
use twinpeaks::{
    Digest, Domain, Error, FallbackReason, FrontierTracker, FrontierWriter, IdentityResolver,
    KeepPredicate, NodeHash, PeakProof, PublicKey, RootSeed, Seed, SeedMode, Signature,
    StepOutcome, TableResolver, Tracker, Writer, redact_proof, redact_proof_with, reunite_proof,
    slice_proof, slice_proof_with, verify_proof, verify_proof_with,
};

fn digest(label: &str) -> Digest {
    Digest(*blake3::hash(label.as_bytes()).as_bytes())
}

/// Raw keyed-BLAKE3 primitives of specification section 2.2, so these tests need nothing from the
/// crate beyond its public API (the crate's own hash functions are checked against the same
/// layouts by its unit tests).
mod raw {
    use twinpeaks::{Domain, NodeHash, Seed, SequenceId};

    pub fn key(name: &str) -> [u8; 32] {
        blake3::derive_key(&format!("twinpeaks-v1 {name}"), b"")
    }

    fn keyed(key: &[u8; 32], parts: &[&[u8]]) -> [u8; 32] {
        *blake3::keyed_hash(key, &parts.concat()).as_bytes()
    }

    fn ggm(name: &str, seed: &Seed, seq_id: &SequenceId, child_h: u8, child_p: u64) -> Seed {
        let parts: [&[u8]; 4] = [&seed.0, &seq_id.0, &[child_h], &child_p.to_be_bytes()];
        Seed(keyed(&key(name), &parts)[..16].try_into().unwrap())
    }

    pub fn ggm_left(seed: &Seed, seq_id: &SequenceId, child_h: u8, child_p: u64) -> Seed {
        ggm("ggm-left", seed, seq_id, child_h, child_p)
    }

    pub fn ggm_right(seed: &Seed, seq_id: &SequenceId, child_h: u8, child_p: u64) -> Seed {
        ggm("ggm-right", seed, seq_id, child_h, child_p)
    }

    pub fn hash_leaf(d: &twinpeaks::Digest, salt: &Seed, seq_id: &SequenceId) -> NodeHash {
        NodeHash(keyed(&key("leaf"), &[&d.0, &salt.0, &seq_id.0]))
    }

    pub fn hash_node(left: &NodeHash, right: &NodeHash) -> NodeHash {
        NodeHash(keyed(&key("node"), &[&left.0, &right.0]))
    }

    pub fn hash_unwritten(pad: &Seed, h: u8, p: u64) -> NodeHash {
        NodeHash(keyed(&key("unwritten"), &[&pad.0, &[h], &p.to_be_bytes()]))
    }

    pub fn hash_sign(
        domain: &Domain,
        root: &NodeHash,
        seq_id: &SequenceId,
        height: u8,
    ) -> [u8; 32] {
        keyed(&domain.0, &[&root.0, &seq_id.0, &[height]])
    }
}
use raw::{ggm_left, ggm_right, hash_leaf, hash_node, hash_sign, hash_unwritten};

fn sign_with(sk: &SigningKey) -> impl FnMut(&[u8; 32]) -> Signature + '_ {
    move |msg| Signature(sk.sign(msg).to_bytes())
}

#[test]
fn worked_example_two_tab_adoption_collapse_forks_and_reunification() {
    let sk = SigningKey::from_bytes(&[7u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"stockfoil-v1");
    let other_domain = Domain::from_context(b"other-app-v1");

    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([1u8; 16]));
    let mut tracker = FrontierTracker::new(domain, author, writer.seq_id());

    let leaves: Vec<Digest> = [
        "a0", "a1", "a2", "a3", "b0", "b1", "a4", "a5", "a6", "a7", "a8",
    ]
    .into_iter()
    .map(digest)
    .collect();

    // Steps 0..3: Tab A commits a0..a3 (m = 0)
    for (idx, &d) in leaves[0..4].iter().enumerate() {
        let out = writer.step(&[], d, sign_with(&sk)).unwrap();
        assert!(out.adopted.is_empty());
        assert!(out.own_proof.is_loose_form());
        assert_eq!(out.own_proof.loose_leaf_index(), Some(idx as u64));
        assert_eq!(
            out.own_proof.hashes.len(),
            (idx as u64).count_ones() as usize
        );

        // Stateless verification
        let verified = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
        assert_eq!(verified.root(), out.own_root);

        // Cross-domain verification MUST fail
        assert_eq!(
            verify_proof(&other_domain, &out.own_proof, &IdentityResolver),
            Err(Error::InvalidSignature)
        );

        match tracker
            .admit_step(&verified, d, &[], &out.extra_seeds)
            .unwrap()
        {
            StepOutcome::Advanced { new_len } => assert_eq!(new_len, (idx + 1) as u64),
            StepOutcome::Fallback { .. } => panic!("expected contiguous advance at step {idx}"),
        }
    }
    assert_eq!(tracker.len(), 4);
    assert_eq!(tracker.snapshot().unwrap().seeds.len(), 1);

    // Step 4: Tab A adopts [b0, b1] while committing a4 (n: 4 -> 7, k = 6) with one signature.
    let mut sign_calls = 0usize;
    let out_a4 = writer
        .step(&leaves[4..6], leaves[6], |msg| {
            sign_calls += 1;
            Signature(sk.sign(msg).to_bytes())
        })
        .unwrap();
    assert_eq!(sign_calls, 1, "adoption requires only 1 signature");
    assert!(!out_a4.adopted.is_empty());
    assert_eq!(out_a4.extra_seeds.len(), 1);
    let verified_a4 = verify_proof(&domain, &out_a4.own_proof, &IdentityResolver).unwrap();
    assert_eq!(verified_a4.root(), out_a4.own_root);

    match tracker
        .admit_step(&verified_a4, leaves[6], &leaves[4..6], &out_a4.extra_seeds)
        .unwrap()
    {
        StepOutcome::Advanced { new_len } => assert_eq!(new_len, 7),
        StepOutcome::Fallback { .. } => panic!("expected advance on adoption step"),
    }
    assert_eq!(tracker.snapshot().unwrap().seeds.len(), 3); // cover(0, 7) = [4, 2, 1]

    // Full-tree proof for n = 7 (not a power of two): one signature, no hashes.
    let snap7 = tracker.snapshot().unwrap();
    assert_eq!(snap7.len, 7);
    assert_eq!(snap7.height, 3);
    assert_eq!(snap7.unwritten, 1);
    assert_eq!(snap7.seeds.len(), 3);
    let full7 = PeakProof::full_tree(
        author,
        writer.seq_id(),
        7,
        snap7.seeds.clone(),
        snap7.pad,
        leaves[0..7].to_vec(),
        snap7.signature,
    )
    .unwrap();
    assert!(full7.hashes.is_empty());
    let verified_full7 = verify_proof(&domain, &full7, &IdentityResolver).unwrap();
    assert_eq!(verified_full7.root(), snap7.root);

    // Forking non-power-of-two tree (n = 7, H = 3) keeping prefix {0..=4}:
    // excised {5, 6} and unwritten {7} merge into one hidden run [5, 8) with unwritten == 0.
    let fork7_prefix = redact_proof_with(&full7, |d| Some(*d), |i, _| i <= 4).unwrap();
    assert_eq!(fork7_prefix.seed_mode, SeedMode::Revealed);
    assert_eq!(fork7_prefix.unwritten, 0);
    assert_eq!(fork7_prefix.run_lengths, vec![5, 3]);
    assert_eq!(fork7_prefix.seeds.len(), 2); // cover(0, 5) = [(2,0), (0,4)]
    assert_eq!(fork7_prefix.hashes.len(), 2); // cover(5, 3) = [(0,5), (1,6)]
    assert_eq!(
        verify_proof(&domain, &fork7_prefix, &IdentityResolver)
            .unwrap()
            .root(),
        snap7.root
    );

    // Step 5: Tab A commits a5 at leaf 7 (n = 8, exact power of two)
    let out_a5 = writer.step(&[], leaves[7], sign_with(&sk)).unwrap();
    assert_eq!(out_a5.own_proof.hashes.len(), 3); // popcount(7) = 3
    let verified_a5 = verify_proof(&domain, &out_a5.own_proof, &IdentityResolver).unwrap();
    match tracker
        .admit_step(&verified_a5, leaves[7], &[], &out_a5.extra_seeds)
        .unwrap()
    {
        StepOutcome::Advanced { new_len } => assert_eq!(new_len, 8),
        StepOutcome::Fallback { .. } => panic!("expected advance at n = 8"),
    }
    assert_eq!(tracker.snapshot().unwrap().seeds.len(), 1);
    let snap8 = tracker.snapshot().unwrap();
    assert_eq!(snap8.seeds.len(), 1);

    let full8 = PeakProof::full_tree(
        author,
        writer.seq_id(),
        8,
        snap8.seeds.clone(),
        snap8.pad,
        leaves[0..8].to_vec(),
        snap8.signature,
    )
    .unwrap();
    let verified_full8 = verify_proof(&domain, &full8, &IdentityResolver).unwrap();
    assert_eq!(verified_full8.root(), snap8.root);

    // Fork keeping Branch B {0, 1, 2, 4, 5}: Revealed, runs=[3,1,2,2], 3 seeds, 2 hashes
    let fork_b =
        redact_proof_with(&full8, |d| Some(*d), |i, _| matches!(i, 0 | 1 | 2 | 4 | 5)).unwrap();
    assert_eq!(fork_b.seed_mode, SeedMode::Revealed);
    assert_eq!(fork_b.unwritten, 0);
    assert!(!fork_b.first_hidden);
    assert_eq!(fork_b.run_lengths, vec![3, 1, 2, 2]);
    assert_eq!(fork_b.seeds.len(), 3);
    assert_eq!(fork_b.hashes.len(), 2);
    assert_eq!(fork_b.entries.len(), 5);
    let verified_fork_b = verify_proof(&domain, &fork_b, &IdentityResolver).unwrap();
    assert_eq!(verified_fork_b.root(), snap8.root);

    // A boundary slice (slice_proof) of an already-redacted proof is rejected
    assert_eq!(
        slice_proof_with(&fork_b, |d| Some(*d), |i, _| i == 0),
        Err(Error::MissingPrefixSeeds)
    );

    // Nested fork: slicing already-sliced fork_b down to {0, 5}
    let nested = redact_proof_with(&fork_b, |d| Some(*d), |i, _| i == 0 || i == 5).unwrap();
    assert_eq!(nested.seed_mode, SeedMode::Revealed);
    assert_eq!(nested.entries, vec![leaves[0], leaves[5]]);
    assert_eq!(
        verify_proof(&domain, &nested, &IdentityResolver)
            .unwrap()
            .root(),
        snap8.root
    );

    // A boundary slice [5..=10] of n = 11 (not a power of two) keeps SeedMode::Prefix
    for &d in &leaves[8..11] {
        let out = writer.step(&[], d, sign_with(&sk)).unwrap();
        let verified = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
        match tracker
            .admit_step(&verified, d, &[], &out.extra_seeds)
            .unwrap()
        {
            StepOutcome::Advanced { .. } => {}
            StepOutcome::Fallback { .. } => panic!("expected advance"),
        }
    }
    assert_eq!(tracker.len(), 11);
    let snap11 = tracker.snapshot().unwrap();
    assert_eq!(snap11.height, 4);
    assert_eq!(snap11.unwritten, 5);
    let full11 = PeakProof::full_tree(
        author,
        writer.seq_id(),
        11,
        snap11.seeds.clone(),
        snap11.pad,
        leaves[0..11].to_vec(),
        snap11.signature,
    )
    .unwrap();
    let bnd11 = slice_proof_with(&full11, |d| Some(*d), |i, _| i >= 5).unwrap();
    assert_eq!(bnd11.seed_mode, SeedMode::Prefix);
    assert_eq!(bnd11.unwritten, 5);
    assert_eq!(bnd11.seeds.len(), 3); // cover(0, 11) = [8, 2, 1]
    assert_eq!(
        verify_proof(&domain, &bnd11, &IdentityResolver)
            .unwrap()
            .root(),
        snap11.root
    );

    // Keyless §8.2 reunification of a boundary slice (n not a power of two) into one proof with
    // no hashes.
    let idx_entries: Vec<u32> = (0..11u32).collect();
    let bnd_u32 = bnd11
        .clone()
        .map_entries(|d| leaves.iter().position(|x| *x == d).unwrap() as u32);
    let resolver = TableResolver::new(&leaves);
    let (reunited, reunited_summary) =
        reunite_proof(&domain, &bnd_u32, idx_entries, &resolver).unwrap();
    assert_eq!(reunited.seed_mode, SeedMode::Prefix);
    assert!(reunited.hashes.is_empty());
    assert_eq!(reunited.unwritten, 5);
    assert_eq!(reunited_summary.root, snap11.root);
    // Reunification needs the prefix seeds of a `SeedMode::Prefix` proof.
    assert_eq!(
        reunite_proof(&domain, &fork_b, leaves[0..8].to_vec(), &IdentityResolver),
        Err(Error::NotPrefixProof)
    );

    // §7.2 Gap fallback: tracker at n=0 receiving loose commit k=7 never blocks, keeps n=0,
    // and yields a valid one-leaf SeedMode::Revealed proof.
    let mut gapped = FrontierTracker::new(domain, author, writer.seq_id());
    match gapped
        .admit_step(&verified_a5, leaves[7], &[], &[])
        .unwrap()
    {
        StepOutcome::Fallback { proof: fb, reason } => {
            assert_eq!(reason, FallbackReason::Gap { needs_len: 7 });
            assert_eq!(gapped.len(), 0);
            assert_eq!(fb.seed_mode, SeedMode::Revealed);
            assert_eq!(fb.seeds.len(), 1);
            assert_eq!(
                verify_proof(&domain, &fb, &IdentityResolver)
                    .unwrap()
                    .root(),
                verified_a5.root()
            );
        }
        StepOutcome::Advanced { .. } => panic!("expected fallback on sequence gap"),
    }

    // §7.3 Fragment advancement across arbitrary non-power-of-two counts:
    // a syncing peer advances 0 -> 7 (from full7), then 7 -> 11 (from full11), then admits
    // loose commit #11.
    let mut synced = FrontierTracker::new(domain, author, writer.seq_id());
    assert_eq!(
        synced.advance_from_proof(&verified_full7, &leaves[0..7]),
        Ok(7)
    );
    assert_eq!(synced.len(), 7);
    let verified_full11 = verify_proof(&domain, &full11, &IdentityResolver).unwrap();
    assert_eq!(
        synced.advance_from_proof(&verified_full11, &leaves[7..11]),
        Ok(11)
    );
    assert_eq!(synced.len(), 11);
    assert_eq!(synced.snapshot(), Some(snap11.clone()));

    let d11 = digest("a9");
    let out_a9 = writer.step(&[], d11, sign_with(&sk)).unwrap();
    let verified_a9 = verify_proof(&domain, &out_a9.own_proof, &IdentityResolver).unwrap();
    match synced
        .admit_step(&verified_a9, d11, &[], &out_a9.extra_seeds)
        .unwrap()
    {
        StepOutcome::Advanced { new_len } => assert_eq!(new_len, 12),
        StepOutcome::Fallback { .. } => {
            panic!("expected seamless advance after §7.3 fragment sync")
        }
    }
    assert_eq!(synced.snapshot().unwrap().seeds.len(), 2); // cover(0, 12) = [8, 4]
}

#[test]
fn tampered_proofs_are_rejected() {
    let sk = SigningKey::from_bytes(&[12u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([5u8; 16]));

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
    assert_eq!(
        redact_proof_with(&missing_pad, |d| Some(*d), |_, _| true),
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
    assert_eq!(
        redact_proof_with(&extra_pad, |d| Some(*d), |_, _| true),
        Err(Error::InvalidPad)
    );
    // A present but wrong pad changes the root and fails the signature check.
    let mut wrong_pad = out2.own_proof.clone();
    wrong_pad.pad = Some(Seed([0u8; 16]));
    assert_eq!(
        verify_proof(&domain, &wrong_pad, &IdentityResolver),
        Err(Error::InvalidSignature)
    );

    // Empty slice rejected
    assert_eq!(
        redact_proof_with(&out1.own_proof, |d| Some(*d), |_, _| false),
        Err(Error::EmptySlice)
    );
}

#[test]
fn redacted_fork_hides_padding_and_leaf_count() {
    // H = 10, n = 600: cover(600, 424) = [(3, 600), (5, 608), (7, 640), (8, 768)], so the blocks
    // (7, 640) and (8, 768) lie wholly in the unwritten region.
    let sk = SigningKey::from_bytes(&[42u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"pad-hiding-test");
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([77u8; 16]));
    let mut tracker = FrontierTracker::new(domain, author, writer.seq_id());

    let n: u64 = 600;
    let leaves: Vec<Digest> = (0..n).map(|i| digest(&format!("pad-{i}"))).collect();
    for &d in &leaves {
        let out = writer.step(&[], d, sign_with(&sk)).unwrap();
        let verified = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
        match tracker
            .admit_step(&verified, d, &[], &out.extra_seeds)
            .unwrap()
        {
            StepOutcome::Advanced { .. } => {}
            StepOutcome::Fallback { .. } => panic!("expected contiguous advance"),
        }
    }
    let snap = tracker.snapshot().unwrap();
    assert_eq!((snap.len, snap.height, snap.unwritten), (600, 10, 424));
    let pad = snap.pad.expect("n = 600 is not a power of two");
    let full = PeakProof::full_tree(
        author,
        writer.seq_id(),
        snap.len,
        snap.seeds.clone(),
        snap.pad,
        leaves.clone(),
        snap.signature,
    )
    .unwrap();
    assert_eq!(
        verify_proof(&domain, &full, &IdentityResolver)
            .unwrap()
            .root(),
        snap.root
    );

    // Fork keeping leaves 0..=520: the hidden suffix [521, 1024) absorbs the padding.
    let forked = redact_proof_with(&full, |d| Some(*d), |i, _| i <= 520).unwrap();
    assert_eq!(forked.seed_mode, SeedMode::Revealed);
    assert_eq!(forked.unwritten, 0);
    assert_eq!(forked.pad, None);
    assert_eq!(forked.run_lengths, vec![521, 503]);
    assert_eq!(
        verify_proof(&domain, &forked, &IdentityResolver)
            .unwrap()
            .root(),
        snap.root
    );

    // The minimal dyadic cover of the hidden run [521, 1024), left to right (checked against the
    // crate's cover iterator by a unit test in src/block.rs).
    let cover: [(u8, u64); 8] = [
        (0, 521),
        (1, 522),
        (2, 524),
        (4, 528),
        (5, 544),
        (6, 576),
        (7, 640),
        (8, 768),
    ];
    assert_eq!(forked.hashes.len(), cover.len());
    let hidden: Vec<(u8, u64, NodeHash)> = cover
        .iter()
        .zip(forked.hashes.iter())
        .map(|(&(h, p), x)| (h, p, *x))
        .collect();

    // No hidden hash equals a publicly computable padding value: neither the old recursive
    // UNWRITTEN[h] constants nor a padding hash under any pad the verifier could guess.
    let mut public_padding = Vec::new();
    let mut u = NodeHash(*blake3::keyed_hash(&raw::key("unwritten"), b"").as_bytes());
    for _ in 0..=10 {
        public_padding.push(u);
        u = hash_node(&u, &u);
    }
    for &(h, p, x) in &hidden {
        assert!(
            !public_padding.contains(&x),
            "hidden block ({h}, {p}) is a public constant"
        );
        assert_ne!(x, hash_unwritten(&Seed([0u8; 16]), h, p));
    }

    // The wholly-unwritten blocks are recognisable only with the dropped per-signature pad.
    assert_eq!(hidden[6].2, hash_unwritten(&pad, 7, 640));
    assert_eq!(hidden[7].2, hash_unwritten(&pad, 8, 768));

    // The pad is per-n: the loose proof at a different n carries an unrelated pad.
    let out_next = writer
        .step(&[], digest("pad-next"), sign_with(&sk))
        .unwrap();
    assert_eq!(out_next.own_proof.unwritten, 423);
    assert_ne!(out_next.own_proof.pad, Some(pad));
}

/// Keeps the revealed leaves whose entry is one of the listed digests, ignoring the index.
struct KeepDigests(Vec<Digest>);

impl KeepPredicate<Digest> for KeepDigests {
    fn keep(&self, _leaf_index: u64, entry: &Digest) -> bool {
        self.0.contains(entry)
    }
}

#[test]
fn keep_predicate_selects_by_entry() {
    let sk = SigningKey::from_bytes(&[61u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"keep-by-entry");
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([62u8; 16]));
    let mut tracker = FrontierTracker::new(domain, author, writer.seq_id());
    let leaves: Vec<Digest> = (0..11).map(|i| digest(&format!("entry-{i}"))).collect();
    for (out, &d) in sign_steps(&mut writer, &sk, &leaves).iter().zip(&leaves) {
        let verified = verify_proof(&domain, &out.own_proof, &IdentityResolver).unwrap();
        match tracker
            .admit_step(&verified, d, &[], &out.extra_seeds)
            .unwrap()
        {
            StepOutcome::Advanced { .. } => {}
            StepOutcome::Fallback { .. } => panic!("expected advance"),
        }
    }
    let snap = tracker.snapshot().unwrap();
    let full = PeakProof::full_tree(
        author,
        writer.seq_id(),
        snap.len,
        snap.seeds,
        snap.pad,
        leaves.clone(),
        snap.signature,
    )
    .unwrap();

    // Boundary slice selected by digest value. `keep` sees every revealed leaf once, in order,
    // with the entry at that index.
    let wanted_slice = vec![leaves[2], leaves[3], leaves[7], leaves[9]];
    let calls = std::cell::RefCell::new(Vec::new());
    let sliced = slice_proof_with(
        &full,
        |d| Some(*d),
        |i, d| {
            calls.borrow_mut().push((i, *d));
            wanted_slice.contains(d)
        },
    )
    .unwrap();
    let expected_calls: Vec<(u64, Digest)> = (0u64..).zip(leaves.iter().copied()).collect();
    assert_eq!(calls.take(), expected_calls);
    assert_eq!(sliced.seed_mode, SeedMode::Prefix);
    assert_eq!(sliced.entries, wanted_slice);
    assert_eq!(
        verify_proof(&domain, &sliced, &IdentityResolver)
            .unwrap()
            .root(),
        snap.root
    );

    // Redacting the slice: only the revealed leaves {2, 3, 7, 9} are offered, each with its
    // own entry.
    let wanted_fork = vec![leaves[3], leaves[9]];
    let forked = redact_proof_with(
        &sliced,
        |d| Some(*d),
        |i, d| {
            calls.borrow_mut().push((i, *d));
            wanted_fork.contains(d)
        },
    )
    .unwrap();
    assert_eq!(
        calls.take(),
        [2u64, 3, 7, 9].map(|i| (i, leaves[i as usize])).to_vec()
    );
    assert_eq!(forked.seed_mode, SeedMode::Revealed);
    assert_eq!((forked.unwritten, forked.pad), (0, None));
    assert_eq!(forked.entries, wanted_fork);
    assert_eq!(
        verify_proof(&domain, &forked, &IdentityResolver)
            .unwrap()
            .root(),
        snap.root
    );

    // The trait forms with a predicate that ignores the index entirely.
    let by_value = KeepDigests(vec![leaves[0], leaves[10]]);
    let sliced_t = slice_proof(&full, &IdentityResolver, &by_value).unwrap();
    assert_eq!(sliced_t.entries, by_value.0);
    assert_eq!(sliced_t.unwritten, full.unwritten);
    assert_eq!(
        verify_proof(&domain, &sliced_t, &IdentityResolver)
            .unwrap()
            .root(),
        snap.root
    );
    let forked_t = redact_proof(&full, &IdentityResolver, &by_value).unwrap();
    assert_eq!(forked_t.entries, by_value.0);
    assert_eq!(forked_t.seed_mode, SeedMode::Revealed);
    assert_eq!(
        verify_proof(&domain, &forked_t, &IdentityResolver)
            .unwrap()
            .root(),
        snap.root
    );
    // A digest that is not in the proof selects nothing.
    assert_eq!(
        redact_proof(
            &full,
            &IdentityResolver,
            &KeepDigests(vec![digest("absent")])
        ),
        Err(Error::EmptySlice)
    );
}

/// Sign `n` loose commits with `writer`, returning each step's output.
fn sign_steps(
    writer: &mut FrontierWriter,
    sk: &SigningKey,
    leaves: &[Digest],
) -> Vec<twinpeaks::StepOutput> {
    leaves
        .iter()
        .map(|&d| writer.step(&[], d, sign_with(sk)).unwrap())
        .collect()
}

#[test]
fn tracker_rejects_tokens_for_other_sequences_and_non_loose_proofs() {
    let sk = SigningKey::from_bytes(&[5u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"tracker-tokens");
    let other_domain = Domain::from_context(b"tracker-tokens-other");
    let seed = [3u8; 16];

    let leaves: Vec<Digest> = (0..5).map(|i| digest(&format!("t{i}"))).collect();
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes(seed));
    let steps = sign_steps(&mut writer, &sk, &leaves);
    let mut tracker = FrontierTracker::new(domain, author, writer.seq_id());
    for (s, &d) in steps[..3].iter().zip(&leaves) {
        let v = verify_proof(&domain, &s.own_proof, &IdentityResolver).unwrap();
        assert!(matches!(
            tracker.admit_step(&v, d, &[], &s.extra_seeds),
            Ok(StepOutcome::Advanced { .. })
        ));
    }
    let before = tracker.snapshot();
    assert_eq!(tracker.len(), 3);

    // A proof that verifies, but is not a loose step, is an error (not a garbage fallback).
    let full3 = {
        let snap = tracker.snapshot().unwrap();
        PeakProof::full_tree(
            author,
            writer.seq_id(),
            3,
            snap.seeds,
            snap.pad,
            leaves[..3].to_vec(),
            snap.signature,
        )
        .unwrap()
    };
    let v_full3 = verify_proof(&domain, &full3, &IdentityResolver).unwrap();
    assert_eq!(
        tracker
            .admit_step(&v_full3, leaves[2], &[], &[])
            .unwrap_err(),
        Error::NotLooseStep
    );
    assert_eq!(full3.convert_loose_to_fallback(), None);
    let fallback = steps[3].own_proof.convert_loose_to_fallback().unwrap();
    let v_fallback = verify_proof(&domain, &fallback, &IdentityResolver).unwrap();
    assert_eq!(
        tracker
            .admit_step(&v_fallback, leaves[3], &[], &steps[3].extra_seeds)
            .unwrap_err(),
        Error::NotLooseStep
    );
    assert_eq!(tracker.snapshot(), before);

    // The same session signed under another domain has the same sequence ID and verifies under
    // that domain, but its token is rejected by a tracker for `domain`.
    let mut other_dom_writer =
        FrontierWriter::new(other_domain, author, RootSeed::from_bytes(seed));
    assert_eq!(other_dom_writer.seq_id(), writer.seq_id());
    let other_dom_steps = sign_steps(&mut other_dom_writer, &sk, &leaves[..4]);
    let v_other_dom = verify_proof(
        &other_domain,
        &other_dom_steps[3].own_proof,
        &IdentityResolver,
    )
    .unwrap();
    assert_eq!(v_other_dom.domain(), other_domain);
    assert_eq!(
        tracker
            .admit_step(
                &v_other_dom,
                leaves[3],
                &[],
                &other_dom_steps[3].extra_seeds
            )
            .unwrap_err(),
        Error::WrongSequence
    );
    assert_eq!(tracker.snapshot(), before);

    // A token for another sequence ID of the same author is rejected.
    let mut other_seq_writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([4u8; 16]));
    assert_ne!(other_seq_writer.seq_id(), writer.seq_id());
    let other_seq_steps = sign_steps(&mut other_seq_writer, &sk, &leaves[..4]);
    let v_other_seq =
        verify_proof(&domain, &other_seq_steps[3].own_proof, &IdentityResolver).unwrap();
    assert_eq!(
        tracker
            .admit_step(
                &v_other_seq,
                leaves[3],
                &[],
                &other_seq_steps[3].extra_seeds
            )
            .unwrap_err(),
        Error::WrongSequence
    );

    // A token for another author is rejected.
    let other_sk = SigningKey::from_bytes(&[6u8; 32]);
    let other_author = PublicKey(other_sk.verifying_key().to_bytes());
    let mut other_author_writer =
        FrontierWriter::new(domain, other_author, RootSeed::from_bytes(seed));
    let other_author_steps = sign_steps(&mut other_author_writer, &other_sk, &leaves[..4]);
    let v_other_author =
        verify_proof(&domain, &other_author_steps[3].own_proof, &IdentityResolver).unwrap();
    assert_eq!(
        tracker
            .admit_step(
                &v_other_author,
                leaves[3],
                &[],
                &other_author_steps[3].extra_seeds
            )
            .unwrap_err(),
        Error::WrongSequence
    );
    assert_eq!(tracker.snapshot(), before);

    // A wrong `own_digest` is not trusted: the rebuilt root differs, so the step falls back.
    let v3 = verify_proof(&domain, &steps[3].own_proof, &IdentityResolver).unwrap();
    assert!(matches!(
        tracker.admit_step(&v3, digest("not t3"), &[], &steps[3].extra_seeds),
        Ok(StepOutcome::Fallback {
            reason: FallbackReason::Mismatch,
            ..
        })
    ));
    assert_eq!(tracker.snapshot(), before);

    // The correct token still advances the untouched tracker.
    assert!(matches!(
        tracker.admit_step(&v3, leaves[3], &[], &steps[3].extra_seeds),
        Ok(StepOutcome::Advanced { new_len: 4 })
    ));
}

#[test]
fn advance_from_proof_happy_path_and_errors() {
    let sk = SigningKey::from_bytes(&[8u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"advance-from-proof");
    let other_domain = Domain::from_context(b"advance-from-proof-other");
    let seed = [9u8; 16];

    let leaves: Vec<Digest> = (0..5).map(|i| digest(&format!("f{i}"))).collect();
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes(seed));
    let seq_id = writer.seq_id();
    let steps = sign_steps(&mut writer, &sk, &leaves);

    // An honest tracker over all 5 commits gives the compacted prefix proof.
    let mut full_tracker = FrontierTracker::new(domain, author, seq_id);
    for (s, &d) in steps.iter().zip(&leaves) {
        let v = verify_proof(&domain, &s.own_proof, &IdentityResolver).unwrap();
        full_tracker.admit_step(&v, d, &[], &s.extra_seeds).unwrap();
    }
    let snap5 = full_tracker.snapshot().unwrap();
    let full5 = PeakProof::full_tree(
        author,
        seq_id,
        5,
        snap5.seeds.clone(),
        snap5.pad,
        leaves.clone(),
        snap5.signature,
    )
    .unwrap();
    let v_full5 = verify_proof(&domain, &full5, &IdentityResolver).unwrap();

    // A peer that has the first 2 commits.
    let mut peer = FrontierTracker::new(domain, author, seq_id);
    for (s, &d) in steps[..2].iter().zip(&leaves) {
        let v = verify_proof(&domain, &s.own_proof, &IdentityResolver).unwrap();
        peer.admit_step(&v, d, &[], &s.extra_seeds).unwrap();
    }
    let before = peer.snapshot();

    // Not a Prefix proof.
    let v_loose = verify_proof(&domain, &steps[4].own_proof, &IdentityResolver).unwrap();
    assert_eq!(
        peer.advance_from_proof(&v_loose, &leaves[2..5]),
        Err(Error::NotPrefixProof)
    );

    // Wrong tail length, and wrong tail digests.
    assert_eq!(
        peer.advance_from_proof(&v_full5, &leaves[2..4]),
        Err(Error::CannotAdvance)
    );
    assert_eq!(
        peer.advance_from_proof(&v_full5, &leaves[1..5]),
        Err(Error::CannotAdvance)
    );
    let mut wrong_tail = leaves[2..5].to_vec();
    wrong_tail[1] = digest("forged");
    assert_eq!(
        peer.advance_from_proof(&v_full5, &wrong_tail),
        Err(Error::CannotAdvance)
    );

    // Token verified under another domain (same session re-signed there).
    let mut other_writer = FrontierWriter::new(other_domain, author, RootSeed::from_bytes(seed));
    let other_steps = sign_steps(&mut other_writer, &sk, &leaves);
    let mut other_tracker = FrontierTracker::new(other_domain, author, seq_id);
    for (s, &d) in other_steps.iter().zip(&leaves) {
        let v = verify_proof(&other_domain, &s.own_proof, &IdentityResolver).unwrap();
        other_tracker
            .admit_step(&v, d, &[], &s.extra_seeds)
            .unwrap();
    }
    let other_snap = other_tracker.snapshot().unwrap();
    let other_full5 = PeakProof::full_tree(
        author,
        seq_id,
        5,
        other_snap.seeds,
        other_snap.pad,
        leaves.clone(),
        other_snap.signature,
    )
    .unwrap();
    let v_other_full5 = verify_proof(&other_domain, &other_full5, &IdentityResolver).unwrap();
    assert_eq!(
        peer.advance_from_proof(&v_other_full5, &leaves[2..5]),
        Err(Error::WrongSequence)
    );

    // Token for another sequence ID.
    let mut other_seq_writer =
        FrontierWriter::new(domain, author, RootSeed::from_bytes([10u8; 16]));
    let other_seq_steps = sign_steps(&mut other_seq_writer, &sk, &leaves);
    let mut other_seq_tracker = FrontierTracker::new(domain, author, other_seq_writer.seq_id());
    for (s, &d) in other_seq_steps.iter().zip(&leaves) {
        let v = verify_proof(&domain, &s.own_proof, &IdentityResolver).unwrap();
        other_seq_tracker
            .admit_step(&v, d, &[], &s.extra_seeds)
            .unwrap();
    }
    let os_snap = other_seq_tracker.snapshot().unwrap();
    let other_seq_full5 = PeakProof::full_tree(
        author,
        other_seq_writer.seq_id(),
        5,
        os_snap.seeds,
        os_snap.pad,
        leaves.clone(),
        os_snap.signature,
    )
    .unwrap();
    let v_other_seq = verify_proof(&domain, &other_seq_full5, &IdentityResolver).unwrap();
    assert_eq!(
        peer.advance_from_proof(&v_other_seq, &leaves[2..5]),
        Err(Error::WrongSequence)
    );

    // A correctly signed Prefix proof for the same sequence whose seeds disagree with the
    // tracked frontier (the signer used a different seed for [0, 4)).
    // Salts of [0, 4) under the height-2 seed `s_block`, one GGM level at a time (section 3.2).
    let s_block = Seed([0x42u8; 16]);
    let s_halves = [
        ggm_left(&s_block, &seq_id, 1, 0),
        ggm_right(&s_block, &seq_id, 1, 2),
    ];
    let leaf_hashes: Vec<NodeHash> = leaves[..4]
        .iter()
        .enumerate()
        .map(|(i, d)| {
            let (half, p) = (&s_halves[i / 2], i as u64);
            let salt = if i % 2 == 0 {
                ggm_left(half, &seq_id, 0, p)
            } else {
                ggm_right(half, &seq_id, 0, p)
            };
            hash_leaf(d, &salt, &seq_id)
        })
        .collect();
    let forged_root = hash_node(
        &hash_node(&leaf_hashes[0], &leaf_hashes[1]),
        &hash_node(&leaf_hashes[2], &leaf_hashes[3]),
    );
    let forged = PeakProof::full_tree(
        author,
        seq_id,
        4,
        vec![s_block],
        None,
        leaves[..4].to_vec(),
        Signature(
            sk.sign(&hash_sign(&domain, &forged_root, &seq_id, 2))
                .to_bytes(),
        ),
    )
    .unwrap();
    let v_forged = verify_proof(&domain, &forged, &IdentityResolver).unwrap();
    assert_eq!(v_forged.root(), forged_root);
    assert_eq!(
        peer.advance_from_proof(&v_forged, &leaves[2..4]),
        Err(Error::CannotAdvance)
    );
    assert_eq!(peer.snapshot(), before);

    // Happy path: 2 -> 5, ending in exactly the honest tracker's state.
    assert_eq!(peer.advance_from_proof(&v_full5, &leaves[2..5]), Ok(5));
    assert_eq!(peer.snapshot(), Some(snap5.clone()));

    // A proof that does not extend the tracked count is stale.
    let after = peer.snapshot();
    assert_eq!(
        peer.advance_from_proof(&v_full5, &[]),
        Err(Error::StaleProof)
    );
    let snap2 = before.clone().unwrap();
    let full2 = PeakProof::full_tree(
        author,
        seq_id,
        2,
        snap2.seeds,
        snap2.pad,
        leaves[..2].to_vec(),
        snap2.signature,
    )
    .unwrap();
    let v_full2 = verify_proof(&domain, &full2, &IdentityResolver).unwrap();
    assert_eq!(
        peer.advance_from_proof(&v_full2, &[]),
        Err(Error::StaleProof)
    );
    assert_eq!(peer.snapshot(), after);

    // The advanced tracker keeps admitting loose steps.
    let d5 = digest("f5");
    let step5 = writer.step(&[], d5, sign_with(&sk)).unwrap();
    let v5 = verify_proof(&domain, &step5.own_proof, &IdentityResolver).unwrap();
    assert!(matches!(
        peer.admit_step(&v5, d5, &[], &step5.extra_seeds),
        Ok(StepOutcome::Advanced { new_len: 6 })
    ));
}

#[test]
fn verify_proof_rejects_a_non_minimal_height() {
    // A dishonest author signs a `Prefix` proof for n = 4 leaves at height 3 instead of the
    // minimal height 2: `unwritten = 4`, padded by one height-2 block (2, 4).
    let sk = SigningKey::from_bytes(&[19u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"non-minimal-height");
    let seq_id = FrontierWriter::new(domain, author, RootSeed::from_bytes([20u8; 16])).seq_id();
    let leaves: Vec<Digest> = (0..4).map(|i| digest(&format!("h{i}"))).collect();

    // Salts of [0, 4) under the height-2 seed `s_block` (section 3.2), then the subtree root.
    let s_block = Seed([0x24u8; 16]);
    let s_halves = [
        ggm_left(&s_block, &seq_id, 1, 0),
        ggm_right(&s_block, &seq_id, 1, 2),
    ];
    let leaf_hashes: Vec<NodeHash> = leaves
        .iter()
        .enumerate()
        .map(|(i, d)| {
            let (half, p) = (&s_halves[i / 2], i as u64);
            let salt = if i % 2 == 0 {
                ggm_left(half, &seq_id, 0, p)
            } else {
                ggm_right(half, &seq_id, 0, p)
            };
            hash_leaf(d, &salt, &seq_id)
        })
        .collect();
    let written = hash_node(
        &hash_node(&leaf_hashes[0], &leaf_hashes[1]),
        &hash_node(&leaf_hashes[2], &leaf_hashes[3]),
    );
    let pad = Seed([0x25u8; 16]);
    let root = hash_node(&written, &hash_unwritten(&pad, 2, 4));
    let proof = PeakProof {
        author,
        seq_id,
        height: 3,
        unwritten: 4,
        pad: Some(pad),
        first_hidden: false,
        run_lengths: vec![4],
        seed_mode: SeedMode::Prefix,
        seeds: vec![s_block],
        hashes: vec![],
        entries: leaves.clone(),
        signature: Signature(sk.sign(&hash_sign(&domain, &root, &seq_id, 3)).to_bytes()),
    };

    // The proof is well formed and correctly signed, but its height is not the minimal
    // `tree_height(4) = 2` for its span, so `verify_proof` rejects it whatever its seed mode.
    assert_eq!(proof.leaf_span(), Some(4));
    assert_eq!(
        verify_proof(&domain, &proof, &IdentityResolver).unwrap_err(),
        Error::InvalidGeometry
    );
}

#[test]
fn full_tree_rejects_malformed_inputs() {
    let sk = SigningKey::from_bytes(&[13u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"full-tree-errors");
    let leaves: Vec<Digest> = (0..3).map(|i| digest(&format!("e{i}"))).collect();
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([14u8; 16]));
    let seq_id = writer.seq_id();
    let steps = sign_steps(&mut writer, &sk, &leaves);
    let mut tracker = FrontierTracker::new(domain, author, seq_id);
    for (s, &d) in steps.iter().zip(&leaves) {
        let v = verify_proof(&domain, &s.own_proof, &IdentityResolver).unwrap();
        tracker.admit_step(&v, d, &[], &s.extra_seeds).unwrap();
    }
    let snap = tracker.snapshot().unwrap();
    assert_eq!((snap.seeds.len(), snap.pad.is_some()), (2, true)); // n = 3: popcount 2, unwritten 1
    let build = |n: u64, seeds: Vec<Seed>, pad: Option<Seed>, entries: Vec<Digest>| {
        PeakProof::full_tree(author, seq_id, n, seeds, pad, entries, snap.signature)
    };

    let ok = build(3, snap.seeds.clone(), snap.pad, leaves.clone()).unwrap();
    assert_eq!(
        verify_proof(&domain, &ok, &IdentityResolver)
            .unwrap()
            .root(),
        snap.root
    );
    assert_eq!(
        build(0, vec![], None, vec![]).unwrap_err(),
        Error::InvalidGeometry
    );
    assert_eq!(
        build(twinpeaks::MAX_LEAVES + 1, vec![], None, vec![]).unwrap_err(),
        Error::InvalidGeometry
    );
    assert_eq!(
        build(3, snap.seeds.clone(), snap.pad, leaves[..2].to_vec()).unwrap_err(),
        Error::InvalidEntries
    );
    assert_eq!(
        build(3, snap.seeds[..1].to_vec(), snap.pad, leaves.clone()).unwrap_err(),
        Error::InvalidSeeds
    );
    assert_eq!(
        build(3, snap.seeds.clone(), None, leaves.clone()).unwrap_err(),
        Error::InvalidPad
    );
    assert_eq!(
        build(2, snap.seeds[..1].to_vec(), snap.pad, leaves[..2].to_vec()).unwrap_err(),
        Error::InvalidPad
    );
    // A loose proof converts; any other shape does not.
    assert!(steps[2].own_proof.convert_loose_to_fallback().is_some());
    assert_eq!(ok.convert_loose_to_fallback(), None);
}

#[test]
fn complete_step_rejects_a_step_prepared_by_another_writer() {
    let sk = SigningKey::from_bytes(&[21u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let sign = |m: &[u8; 32]| Signature(sk.sign(m).to_bytes());
    let domain = Domain::from_context(b"foreign-prepared-step");
    let seed = [22u8; 16];
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes(seed));
    // A reference writer with the same seed takes the same honest steps.
    let mut reference = FrontierWriter::new(domain, author, RootSeed::from_bytes(seed));

    // Another writer (different root seed, so a different sequence ID) at the same count.
    let other = FrontierWriter::new(domain, author, RootSeed::from_bytes([23u8; 16]));
    let foreign = other.prepare_step(&[], digest("f0")).unwrap();
    let sig = sign(foreign.message());
    assert_eq!(
        writer.complete_step(foreign, sig).unwrap_err(),
        Error::StalePreparedStep
    );
    assert_eq!(writer.len(), 0);

    // The writer is unchanged: its next step matches the reference writer's.
    let out = writer.step(&[], digest("w0"), sign).unwrap();
    let ref_out = reference.step(&[], digest("w0"), sign).unwrap();
    assert_eq!(out.own_root, ref_out.own_root);
    assert_eq!(out.own_proof, ref_out.own_proof);

    // A writer with the same root seed (the same sequence ID) under another domain, at the same
    // count: its prepared step is rejected too, and the writer is unchanged.
    let mut twin = FrontierWriter::new(
        Domain::from_context(b"another-domain"),
        author,
        RootSeed::from_bytes(seed),
    );
    assert_eq!(twin.seq_id(), writer.seq_id());
    twin.step(&[], digest("t0"), sign).unwrap();
    let twin_step = twin.prepare_step(&[], digest("t1")).unwrap();
    let sig = sign(twin_step.message());
    assert_eq!(
        writer.complete_step(twin_step, sig).unwrap_err(),
        Error::StalePreparedStep
    );
    assert_eq!(writer.len(), 1);
    let out = writer.step(&[], digest("w1"), sign).unwrap();
    let ref_out = reference.step(&[], digest("w1"), sign).unwrap();
    assert_eq!(out.own_root, ref_out.own_root);
    assert_eq!(
        verify_proof(&domain, &out.own_proof, &IdentityResolver)
            .unwrap()
            .root(),
        out.own_root
    );
}

#[test]
fn complete_step_rejects_a_stale_prepared_step() {
    let sk = SigningKey::from_bytes(&[15u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"stale-prepared-step");
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([16u8; 16]));

    // Two candidate steps prepared against the same empty writer.
    let first = writer.prepare_step(&[], digest("s0")).unwrap();
    let second = writer.prepare_step(&[], digest("s1")).unwrap();
    let sig_first = Signature(sk.sign(first.message()).to_bytes());
    let sig_second = Signature(sk.sign(second.message()).to_bytes());

    writer.complete_step(first, sig_first).unwrap();
    assert_eq!(writer.len(), 1);

    // The second no longer extends the writer: rejected, writer unchanged.
    assert_eq!(
        writer.complete_step(second, sig_second).unwrap_err(),
        Error::StalePreparedStep
    );
    assert_eq!(writer.len(), 1);

    // A step prepared after the commit still completes.
    let third = writer.prepare_step(&[], digest("s1")).unwrap();
    let sig_third = Signature(sk.sign(third.message()).to_bytes());
    let out = writer.complete_step(third, sig_third).unwrap();
    assert_eq!(writer.len(), 2);
    assert_eq!(
        verify_proof(&domain, &out.own_proof, &IdentityResolver)
            .unwrap()
            .root(),
        out.own_root
    );
}

/// The `snapshot()` + `full_tree` construction that `FrontierTracker::full_proof` and
/// `FrontierWriter::full_proof` are meant to reproduce.
fn snapshot_full_tree(
    tracker: &FrontierTracker,
    author: PublicKey,
    writer: &FrontierWriter,
    entries: Vec<Digest>,
) -> PeakProof {
    let snap = tracker.snapshot().unwrap();
    PeakProof::full_tree(
        author,
        writer.seq_id(),
        snap.len,
        snap.seeds,
        snap.pad,
        entries,
        snap.signature,
    )
    .unwrap()
}

#[test]
fn writer_and_tracker_full_proofs_match_the_snapshot_construction() {
    let sk = SigningKey::from_bytes(&[17u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"full-proof-helpers");
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([18u8; 16]));
    let mut tracker = FrontierTracker::new(domain, author, writer.seq_id());

    // Nothing signed yet.
    assert_eq!(
        writer.full_proof(Vec::<Digest>::new()).unwrap_err(),
        Error::EmptySequence
    );
    assert_eq!(
        tracker.full_proof(Vec::<Digest>::new()).unwrap_err(),
        Error::EmptySequence
    );
    // A prepared but uncompleted step changes nothing.
    let _pending = writer.prepare_step(&[], digest("pending")).unwrap();
    assert_eq!(
        writer.full_proof(vec![digest("pending")]).unwrap_err(),
        Error::EmptySequence
    );

    let c0 = digest("f0");
    let c1 = digest("f1");
    let other_tab = digest("f-other-tab");
    let c2 = digest("f2");
    let c3 = digest("f3");
    let c4 = digest("f4");
    // Leaf counts after each step: 1, 2, 4 (adoption step, power of two), 5, 6.
    let steps: [(&[Digest], Digest); 5] = [
        (&[], c0),
        (&[], c1),
        (&[other_tab], c2),
        (&[], c3),
        (&[], c4),
    ];
    let mut entries = Vec::new();
    for (adopted, own) in steps {
        let step = writer.step(adopted, own, sign_with(&sk)).unwrap();
        let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
        assert!(matches!(
            tracker.admit_step(&verified, own, adopted, &step.extra_seeds),
            Ok(StepOutcome::Advanced { .. })
        ));
        entries.extend_from_slice(adopted);
        entries.push(own);

        let from_writer = writer.full_proof(entries.clone()).unwrap();
        let from_tracker = tracker.full_proof(entries.clone()).unwrap();
        assert_eq!(from_writer, from_tracker);
        assert_eq!(
            from_tracker,
            snapshot_full_tree(&tracker, author, &writer, entries.clone())
        );
        assert!(from_writer.hashes.is_empty());
        assert_eq!(from_writer.seed_mode, SeedMode::Prefix);
        assert_eq!(from_writer.leaf_span(), Some(writer.len()));
        assert_eq!(from_writer.pad.is_some(), !writer.len().is_power_of_two());
        assert_eq!(
            verify_proof(&domain, &from_writer, &IdentityResolver)
                .unwrap()
                .root(),
            step.own_root
        );
    }
    assert_eq!(writer.len(), 6);

    // Entry count must be the leaf count.
    for wrong in [entries[..5].to_vec(), [entries.clone(), vec![c0]].concat()] {
        assert_eq!(
            writer.full_proof(wrong.clone()).unwrap_err(),
            Error::InvalidEntries
        );
        assert_eq!(
            tracker.full_proof(wrong).unwrap_err(),
            Error::InvalidEntries
        );
    }

    // Neither helper checks the entries themselves: swapped entries build a proof that fails
    // verification.
    let mut swapped = entries.clone();
    swapped.swap(0, 1);
    let bad = writer.full_proof(swapped.clone()).unwrap();
    assert_eq!(bad, tracker.full_proof(swapped).unwrap());
    assert_eq!(
        verify_proof(&domain, &bad, &IdentityResolver).unwrap_err(),
        Error::InvalidSignature
    );

    // A failed completion keeps the previous signature.
    let before = writer.full_proof(entries.clone()).unwrap();
    let prepared = writer.prepare_step(&[], digest("rejected")).unwrap();
    assert_eq!(
        writer
            .complete_step(prepared, Signature([0u8; 64]))
            .unwrap_err(),
        Error::InvalidSignature
    );
    assert_eq!(writer.full_proof(entries.clone()).unwrap(), before);

    // Entries may be table keys instead of digests.
    let keyed = writer.full_proof((0u32..6).collect()).unwrap();
    assert_eq!(keyed, tracker.full_proof((0u32..6).collect()).unwrap());
    assert_eq!(keyed.map_entries(|i| entries[i as usize]), before);
}

/// Keeps every revealed leaf whose entry is not `0` (table-index entries).
struct KeepNonZero;

impl KeepPredicate<u32> for KeepNonZero {
    fn keep(&self, _leaf_index: u64, entry: &u32) -> bool {
        *entry != 0
    }
}

#[test]
fn unresolved_entries_are_rejected() {
    let sk = SigningKey::from_bytes(&[23u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"unresolved-entries");
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([24u8; 16]));
    let table: Vec<Digest> = (0..5).map(|i| digest(&format!("u{i}"))).collect();

    // `step` accepts a signer that can only be called once (it consumes its key).
    for &d in &table {
        let key = sk.clone();
        writer
            .step(&[], d, move |m| {
                let key = key;
                Signature(key.sign(m).to_bytes())
            })
            .unwrap();
    }

    // In range: the table-index proof verifies to the same root as the digest proof.
    let indexed = writer.full_proof((0u32..5).collect()).unwrap();
    let resolver = TableResolver::new(&table);
    let root = verify_proof(&domain, &indexed, &resolver).unwrap().root();
    let by_digest = writer.full_proof(table.clone()).unwrap();
    assert_eq!(
        verify_proof(&domain, &by_digest, &IdentityResolver)
            .unwrap()
            .root(),
        root
    );
    let boundary = slice_proof(&indexed, &resolver, &KeepNonZero).unwrap();
    assert_eq!(boundary.entries, vec![1, 2, 3, 4]);
    assert_eq!(
        verify_proof(&domain, &boundary, &resolver).unwrap().root(),
        root
    );

    // One entry indexes past the end of the table.
    let mut out_of_range = indexed.clone();
    out_of_range.entries[3] = 5;
    assert_eq!(
        verify_proof(&domain, &out_of_range, &resolver).unwrap_err(),
        Error::UnresolvedEntry
    );
    assert_eq!(
        slice_proof(&out_of_range, &resolver, &KeepNonZero).unwrap_err(),
        Error::UnresolvedEntry
    );
    assert_eq!(
        redact_proof(&out_of_range, &resolver, &KeepNonZero).unwrap_err(),
        Error::UnresolvedEntry
    );
    // An excised entry must still resolve: slicing hashes every revealed leaf.
    let mut excised_out_of_range = indexed.clone();
    excised_out_of_range.entries[0] = u32::MAX;
    assert_eq!(
        slice_proof(&excised_out_of_range, &resolver, &KeepNonZero).unwrap_err(),
        Error::UnresolvedEntry
    );
    assert_eq!(
        reunite_proof(&domain, &boundary, vec![0, 1, 2, 5, 4], &resolver).unwrap_err(),
        Error::UnresolvedEntry
    );
    // The same boundary reunites when every entry resolves.
    let (_, summary) = reunite_proof(&domain, &boundary, (0u32..5).collect(), &resolver).unwrap();
    assert_eq!(summary.root, root);

    // A closure resolver returning `None` fails the same way through the `_with` forms.
    let missing = table[2];
    let lookup = |d: &Digest| (*d != missing).then_some(*d);
    assert_eq!(
        verify_proof_with(&domain, &by_digest, lookup).unwrap_err(),
        Error::UnresolvedEntry
    );
    assert_eq!(
        slice_proof_with(&by_digest, lookup, |i, _| i >= 1).unwrap_err(),
        Error::UnresolvedEntry
    );
    assert_eq!(
        redact_proof_with(&by_digest, lookup, |i, _| i >= 1).unwrap_err(),
        Error::UnresolvedEntry
    );
    // A closure that resolves everything verifies.
    assert_eq!(
        verify_proof_with(&domain, &by_digest, |d| Some(*d))
            .unwrap()
            .root(),
        root
    );
}

/// Sparse keeps, contiguous keeps and re-redaction of a redacted proof (the shapes that exercise
/// the output pass's cursors) give proofs that verify with the original root and reveal exactly
/// the kept leaves.
#[test]
fn sparse_and_repeated_slices_verify_with_the_original_root() {
    let sk = SigningKey::from_bytes(&[33u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"sparse-slices");
    for n in [1usize, 2, 3, 7, 64, 333] {
        let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes([4u8; 16]));
        let leaves: Vec<Digest> = (0..n).map(|i| digest(&format!("sparse {i}"))).collect();
        for &d in &leaves {
            writer.step(&[], d, sign_with(&sk)).unwrap();
        }
        let full = writer.full_proof(leaves.clone()).unwrap();
        let root = verify_proof(&domain, &full, &IdentityResolver)
            .unwrap()
            .root();
        let half = (n as u64).div_ceil(2);
        let kept = |p: &PeakProof<Digest>, f: &dyn Fn(u64) -> bool| {
            let want: Vec<Digest> = (0..n as u64)
                .filter(|&i| f(i))
                .map(|i| leaves[i as usize])
                .collect();
            assert_eq!(p.entries, want);
            assert_eq!(
                verify_proof(&domain, p, &IdentityResolver).unwrap().root(),
                root
            );
        };
        let alt = |i: u64| i.is_multiple_of(2);
        let quarter = |i: u64| i.is_multiple_of(4);
        let contiguous = move |i: u64| i < half;

        let sliced = slice_proof_with(&full, |d| Some(*d), |i, _| alt(i)).unwrap();
        kept(&sliced, &alt);
        let redacted = redact_proof_with(&full, |d| Some(*d), |i, _| alt(i)).unwrap();
        kept(&redacted, &alt);
        kept(
            &slice_proof_with(&full, |d| Some(*d), |i, _| contiguous(i)).unwrap(),
            &contiguous,
        );
        kept(
            &redact_proof_with(&full, |d| Some(*d), |i, _| contiguous(i)).unwrap(),
            &contiguous,
        );
        kept(
            &redact_proof_with(&redacted, |d| Some(*d), |i, _| quarter(i)).unwrap(),
            &quarter,
        );
        kept(
            &redact_proof_with(&sliced, |d| Some(*d), |i, _| quarter(i)).unwrap(),
            &quarter,
        );
        kept(
            &slice_proof_with(&sliced, |d| Some(*d), |i, _| quarter(i)).unwrap(),
            &quarter,
        );
    }
}

/// A `Writer` and a `Tracker` following it, after `steps` steps where step `i`
/// adopts `i % 3` concurrent digests.
fn logged_pair(sk: &SigningKey, domain: Domain, steps: usize) -> (Writer, Tracker) {
    let author = PublicKey(sk.verifying_key().to_bytes());
    let mut writer = Writer::new(domain, author, RootSeed::from_bytes([31u8; 16]));
    let mut tracker = Tracker::new(domain, author, writer.seq_id());
    for i in 0..steps {
        let adopted: Vec<Digest> = (0..i % 3).map(|j| digest(&format!("a{i}-{j}"))).collect();
        let own = digest(&format!("own{i}"));
        let step = writer
            .step(&adopted, own, |m| Signature(sk.sign(m).to_bytes()))
            .unwrap();
        let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
        let outcome = tracker
            .admit_step(&verified, &step.adopted, &step.extra_seeds)
            .unwrap();
        assert!(matches!(outcome, StepOutcome::Advanced { .. }));
    }
    (writer, tracker)
}

#[test]
fn writer_and_tracker_keep_the_same_log_and_proof() {
    let sk = SigningKey::from_bytes(&[30u8; 32]);
    let domain = Domain::from_context(b"logged-flow");
    let (writer, tracker) = logged_pair(&sk, domain, 6);
    assert_eq!(writer.len(), 12);
    assert_eq!(writer.leaves().len(), 12);
    assert_eq!(writer.leaves(), tracker.leaves());
    assert_eq!(writer.leaves()[0], digest("own0"));
    assert_eq!(writer.leaves()[1], digest("a1-0"));
    assert_eq!(writer.leaves()[2], digest("own1"));

    let from_writer = writer.full_proof().unwrap();
    let from_tracker = tracker.full_proof().unwrap();
    assert_eq!(from_writer, from_tracker);
    assert_eq!(from_writer.entries, writer.leaves());
    let verified = verify_proof(&domain, &from_writer, &IdentityResolver).unwrap();
    assert_eq!(verified.root(), tracker.snapshot().unwrap().root);

    // Before any step there is nothing to prove.
    let author = PublicKey(sk.verifying_key().to_bytes());
    let empty = Writer::new(domain, author, RootSeed::from_bytes([32u8; 16]));
    assert_eq!(empty.full_proof().unwrap_err(), Error::EmptySequence);
    let empty = Tracker::new(domain, author, empty.seq_id());
    assert_eq!(empty.full_proof().unwrap_err(), Error::EmptySequence);
}

#[test]
fn tracker_resumes_from_a_full_proof_alone() {
    let sk = SigningKey::from_bytes(&[36u8; 32]);
    let domain = Domain::from_context(b"logged-resume-full");
    let (mut writer, tracker) = logged_pair(&sk, domain, 6);
    let stored_proof = tracker.full_proof().unwrap();
    let verified = verify_proof(&domain, &stored_proof, &IdentityResolver).unwrap();

    // The proof's entries are the log.
    let mut resumed = Tracker::resume(&verified).unwrap();
    assert_eq!(resumed.leaves(), tracker.leaves());
    assert_eq!(resumed.snapshot(), tracker.snapshot());
    assert_eq!(resumed.full_proof().unwrap(), stored_proof);

    // The resumed tracker keeps admitting the writer's steps.
    for i in 0..3 {
        let adopted = [digest(&format!("full-a{i}"))];
        let step = writer
            .step(&adopted, digest(&format!("full{i}")), |m| {
                Signature(sk.sign(m).to_bytes())
            })
            .unwrap();
        let v = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
        let outcome = resumed
            .admit_step(&v, &step.adopted, &step.extra_seeds)
            .unwrap();
        assert!(matches!(outcome, StepOutcome::Advanced { .. }));
    }
    assert_eq!(resumed.leaves(), writer.leaves());
    assert_eq!(resumed.full_proof().unwrap(), writer.full_proof().unwrap());

    // A boundary slice keeps SeedMode::Prefix but lists fewer entries than its span.
    let leaves = tracker.leaves();
    let keep = KeepDigests(vec![leaves[1], leaves[2]]);
    let boundary = slice_proof(&stored_proof, &IdentityResolver, &keep).unwrap();
    assert_eq!(boundary.seed_mode, SeedMode::Prefix);
    let v = verify_proof(&domain, &boundary, &IdentityResolver).unwrap();
    assert_eq!(Tracker::resume(&v).unwrap_err(), Error::CannotAdvance);
    // With the stored log it resumes.
    let from_slice = Tracker::resume_with_leaves(&v, leaves.to_vec()).unwrap();
    assert_eq!(from_slice.full_proof().unwrap(), stored_proof);

    // A redacted proof is not a Prefix proof.
    let redacted = redact_proof(&stored_proof, &IdentityResolver, &keep).unwrap();
    let v = verify_proof(&domain, &redacted, &IdentityResolver).unwrap();
    assert_eq!(Tracker::resume(&v).unwrap_err(), Error::NotPrefixProof);

    // A table-indexed full proof resumes with the stored log.
    let indexed = stored_proof
        .clone()
        .map_entries(|d| leaves.iter().position(|x| *x == d).unwrap() as u32);
    let table = TableResolver::new(leaves);
    let v = verify_proof(&domain, &indexed, &table).unwrap();
    let from_table = Tracker::resume_with_leaves(&v, leaves.to_vec()).unwrap();
    assert_eq!(from_table.full_proof().unwrap(), stored_proof);
}

#[test]
fn tracker_resumes_with_a_stored_log() {
    let sk = SigningKey::from_bytes(&[33u8; 32]);
    let domain = Domain::from_context(b"logged-resume");
    let (mut writer, tracker) = logged_pair(&sk, domain, 5);
    let stored_log = tracker.leaves().to_vec();
    let stored_proof = tracker.full_proof().unwrap();
    let verified = verify_proof(&domain, &stored_proof, &IdentityResolver).unwrap();

    let mut resumed = Tracker::resume_with_leaves(&verified, stored_log.clone()).unwrap();
    assert_eq!(resumed.len(), tracker.len());
    assert_eq!(resumed.leaves(), tracker.leaves());
    assert_eq!(resumed.snapshot(), tracker.snapshot());
    assert_eq!(resumed.full_proof().unwrap(), stored_proof);

    // The resumed tracker keeps admitting the writer's steps.
    for i in 0..3 {
        let adopted = [digest(&format!("late-a{i}"))];
        let own = digest(&format!("late{i}"));
        let step = writer
            .step(&adopted, own, |m| Signature(sk.sign(m).to_bytes()))
            .unwrap();
        let v = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
        let outcome = resumed
            .admit_step(&v, &step.adopted, &step.extra_seeds)
            .unwrap();
        assert!(matches!(outcome, StepOutcome::Advanced { .. }));
    }
    assert_eq!(resumed.leaves(), writer.leaves());
    assert_eq!(resumed.full_proof().unwrap(), writer.full_proof().unwrap());

    // A log with one wrong digest, a swapped pair, or a wrong length is rejected.
    let mut wrong = stored_log.clone();
    wrong[3] = digest("not-a-leaf");
    assert_eq!(
        Tracker::resume_with_leaves(&verified, wrong).unwrap_err(),
        Error::CannotAdvance
    );
    let mut swapped = stored_log.clone();
    swapped.swap(1, 2);
    assert_eq!(
        Tracker::resume_with_leaves(&verified, swapped).unwrap_err(),
        Error::CannotAdvance
    );
    assert_eq!(
        Tracker::resume_with_leaves(&verified, stored_log[..stored_log.len() - 1].to_vec())
            .unwrap_err(),
        Error::CannotAdvance
    );
    let mut longer = stored_log.clone();
    longer.push(digest("extra"));
    assert_eq!(
        Tracker::resume_with_leaves(&verified, longer).unwrap_err(),
        Error::CannotAdvance
    );

    // A loose step is not a compacted proof.
    let step = writer
        .step(&[], digest("loose"), |m| Signature(sk.sign(m).to_bytes()))
        .unwrap();
    let loose = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
    assert_eq!(
        Tracker::resume_with_leaves(&loose, stored_log).unwrap_err(),
        Error::NotPrefixProof
    );
}

#[test]
fn tracker_log_is_unchanged_on_fallback_and_error() {
    let sk = SigningKey::from_bytes(&[34u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"logged-fallback");
    let mut writer = Writer::new(domain, author, RootSeed::from_bytes([35u8; 16]));
    let mut tracker = Tracker::new(domain, author, writer.seq_id());
    let sign = |m: &[u8; 32]| Signature(sk.sign(m).to_bytes());

    let first = writer.step(&[], digest("g0"), sign).unwrap();
    let v = verify_proof(&domain, &first.own_proof, &IdentityResolver).unwrap();
    tracker.admit_step(&v, &[], &[]).unwrap();
    let before = tracker.leaves().to_vec();

    // A step after a gap falls back and leaves the log unchanged.
    writer.step(&[], digest("g1"), sign).unwrap();
    let third = writer.step(&[], digest("g2"), sign).unwrap();
    let v = verify_proof(&domain, &third.own_proof, &IdentityResolver).unwrap();
    let outcome = tracker
        .admit_step(&v, &third.adopted, &third.extra_seeds)
        .unwrap();
    assert!(matches!(
        outcome,
        StepOutcome::Fallback {
            reason: FallbackReason::Gap { needs_len: 2 },
            ..
        }
    ));
    assert_eq!(tracker.leaves(), before.as_slice());
    assert_eq!(tracker.len(), 1);

    // A token for another sequence is an error and leaves the log unchanged.
    let mut other = Writer::new(domain, author, RootSeed::from_bytes([36u8; 16]));
    let foreign = other.step(&[], digest("o0"), sign).unwrap();
    let v = verify_proof(&domain, &foreign.own_proof, &IdentityResolver).unwrap();
    assert_eq!(
        tracker.admit_step(&v, &[], &[]).unwrap_err(),
        Error::WrongSequence
    );
    assert_eq!(tracker.leaves(), before.as_slice());

    // A failed completion leaves the writer's log unchanged.
    let writer_log = writer.leaves().to_vec();
    let prepared = writer.prepare_step(&[], digest("bad")).unwrap();
    assert_eq!(
        writer
            .complete_step(prepared, Signature([0u8; 64]))
            .unwrap_err(),
        Error::InvalidSignature
    );
    assert_eq!(writer.leaves(), writer_log.as_slice());
    assert_eq!(writer.len(), 3);
    verify_proof(&domain, &writer.full_proof().unwrap(), &IdentityResolver).unwrap();
}

/// A tracker offered a later step out of order falls back with `Gap { needs_len }` and is left
/// unchanged; once the missing steps are admitted in order and its length is `needs_len`, the
/// same step, verified again from its original loose proof, advances it. A step offered after
/// the tracker passed it is `Stale`, and a contiguous step with the wrong `adopted` or
/// `extra_seeds` is a `Mismatch`.
#[test]
fn fallback_reasons_gap_retry_stale_and_mismatch() {
    let sk = SigningKey::from_bytes(&[37u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"fallback-reasons");
    let mut writer = Writer::new(domain, author, RootSeed::from_bytes([38u8; 16]));
    let mut tracker = Tracker::new(domain, author, writer.seq_id());

    // Eight steps; steps 3, 5 and 7 adopt digests. `attach[i]` is the writer's length before
    // step `i`, where the step attaches.
    let adopt_counts = [0usize, 0, 0, 2, 0, 1, 0, 2];
    let mut steps = Vec::new();
    let mut attach = Vec::new();
    for (i, &count) in adopt_counts.iter().enumerate() {
        let adopted: Vec<Digest> = (0..count)
            .map(|j| digest(&format!("adopted {i}-{j}")))
            .collect();
        attach.push(writer.len());
        steps.push(
            writer
                .step(&adopted, digest(&format!("own {i}")), sign_with(&sk))
                .unwrap(),
        );
    }
    let admit = |tracker: &mut Tracker, i: usize| {
        let step = &steps[i];
        let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
        tracker
            .admit_step(&verified, &step.adopted, &step.extra_seeds)
            .unwrap()
    };

    for i in 0..2 {
        assert!(matches!(
            admit(&mut tracker, i),
            StepOutcome::Advanced { .. }
        ));
    }
    let before = tracker.leaves().to_vec();

    // Step 5 (which adopted a digest) arrives before steps 2 to 4.
    let needs_len = match admit(&mut tracker, 5) {
        StepOutcome::Fallback {
            proof,
            reason: FallbackReason::Gap { needs_len },
        } => {
            // The fallback form verifies on its own, with the step's root.
            let fallback_root = verify_proof(&domain, &proof, &IdentityResolver)
                .unwrap()
                .root();
            let step_root = verify_proof(&domain, &steps[5].own_proof, &IdentityResolver)
                .unwrap()
                .root();
            assert_eq!(fallback_root, step_root);
            needs_len
        }
        other => panic!("expected a gap, got {other:?}"),
    };
    assert_eq!(needs_len, attach[5]);
    assert_eq!(needs_len, 7); // 1 + 1 + 1 + (2 + 1) + 1 leaves for steps 0 to 4
    assert_eq!(tracker.leaves(), before.as_slice());
    assert_eq!(tracker.len(), 2);

    // The missing steps arrive and are admitted in order, up to the length the gap named.
    for i in 2..5 {
        assert!(matches!(
            admit(&mut tracker, i),
            StepOutcome::Advanced { .. }
        ));
    }
    assert_eq!(tracker.len(), needs_len);

    // Step 5 is retried from its original loose proof, `adopted` and `extra_seeds`.
    assert!(matches!(
        admit(&mut tracker, 5),
        StepOutcome::Advanced { new_len: 9 }
    ));
    assert!(matches!(
        admit(&mut tracker, 6),
        StepOutcome::Advanced { .. }
    ));
    assert_eq!(tracker.leaves(), &writer.leaves()[..tracker.len() as usize]);

    // Offered again, steps 3 and 6 are stale: the tracker is past where they attach.
    let before = tracker.leaves().to_vec();
    for i in [3, 6] {
        assert!(matches!(
            admit(&mut tracker, i),
            StepOutcome::Fallback {
                reason: FallbackReason::Stale,
                ..
            }
        ));
    }
    assert_eq!(tracker.leaves(), before.as_slice());

    // Step 7 attaches at the tracker's length, but with the wrong `adopted` or `extra_seeds` it
    // does not fit.
    let step = &steps[7];
    assert_eq!(tracker.len(), attach[7]);
    let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
    let swapped = [step.adopted[1], step.adopted[0]];
    let mut extra_seeds = step.extra_seeds.clone();
    extra_seeds.push(Seed([0u8; 16]));
    // `adopted` longer than the step's leaf index: no tracker length makes it contiguous.
    let too_many = vec![step.adopted[0]; attach[7] as usize + 3];
    for (adopted, extra) in [
        (&swapped[..], &step.extra_seeds[..]),
        (&step.adopted[..], &extra_seeds[..]),
        (&too_many[..], &step.extra_seeds[..]),
    ] {
        assert!(matches!(
            tracker.admit_step(&verified, adopted, extra).unwrap(),
            StepOutcome::Fallback {
                reason: FallbackReason::Mismatch,
                ..
            }
        ));
    }
    assert_eq!(tracker.leaves(), before.as_slice());
    assert!(matches!(
        tracker
            .admit_step(&verified, &step.adopted, &step.extra_seeds)
            .unwrap(),
        StepOutcome::Advanced { .. }
    ));
    assert_eq!(tracker.leaves(), writer.leaves());
}

/// A tracker that admits only some of a writer's steps, and so falls behind, catches up from the
/// writer's compacted proof and the digests it is missing at every point (Verus proves this for
/// a tracker whose stored seeds, like the proof's, come from the writer's root seed).
#[test]
fn behind_tracker_always_catches_up_from_the_writers_full_proof() {
    let sk = SigningKey::from_bytes(&[33u8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(b"catch-up");
    let mut writer = Writer::new(domain, author, RootSeed::from_bytes([34u8; 16]));
    let mut tracker = Tracker::new(domain, author, writer.seq_id());
    // Deterministic xorshift64.
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut label = 0u64;
    let (mut admitted, mut caught_up) = (0u32, 0u32);
    for _ in 0..100 {
        let r = next();
        let adopt = if r % 4 == 0 {
            ((r >> 8) % 4) as usize
        } else {
            0
        };
        let adopted: Vec<Digest> = (0..adopt)
            .map(|_| {
                label += 1;
                digest(&format!("adopted {label}"))
            })
            .collect();
        label += 1;
        let step = writer
            .step(&adopted, digest(&format!("own {label}")), sign_with(&sk))
            .unwrap();
        let contiguous = tracker.len() + adopted.len() as u64 + 1 == writer.len();
        if contiguous && (r >> 16) % 3 != 0 {
            let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
            let outcome = tracker
                .admit_step(&verified, &step.adopted, &step.extra_seeds)
                .unwrap();
            assert!(matches!(outcome, StepOutcome::Advanced { .. }));
            admitted += 1;
        }
        if tracker.len() < writer.len() && (r >> 24) % 4 == 0 {
            let full = writer.full_proof().unwrap();
            let verified = verify_proof(&domain, &full, &IdentityResolver).unwrap();
            let tail = &writer.leaves()[tracker.len() as usize..];
            assert_eq!(
                tracker.advance_from_proof(&verified, tail),
                Ok(writer.len())
            );
            caught_up += 1;
            assert_eq!(tracker.full_proof().unwrap(), full);
        }
        assert_eq!(tracker.leaves(), &writer.leaves()[..tracker.len() as usize]);
    }
    assert!(admitted > 10 && caught_up > 10, "{admitted} {caught_up}");
}

#[test]
fn debug_output_is_compact_and_hides_the_root_seed() {
    let domain = Domain::from_context(b"debug-test");
    let author = PublicKey([3u8; 32]);
    let seed_bytes = [0xABu8; 16];

    let writer = Writer::new(domain, author, RootSeed::from_bytes(seed_bytes));
    let frontier_writer = FrontierWriter::new(domain, author, RootSeed::from_bytes(seed_bytes));
    let tracker = Tracker::new(domain, author, writer.seq_id());
    let frontier_tracker = FrontierTracker::new(domain, author, writer.seq_id());

    let printed = [
        ("Writer", format!("{writer:?}")),
        ("FrontierWriter", format!("{frontier_writer:?}")),
        ("Tracker", format!("{tracker:?}")),
        ("FrontierTracker", format!("{frontier_tracker:?}")),
    ];
    for (name, text) in &printed {
        assert!(text.starts_with(&format!("{name} {{ domain: ")), "{text}");
        assert!(text.contains("author: PublicKey("), "{text}");
        assert!(text.contains("seq_id: SequenceId("), "{text}");
        assert!(text.ends_with("len: 0, .. }"), "{text}");
        // Sixteen 0xAB bytes would print as a run of "171, 171".
        assert!(!text.contains("171, 171"), "{text}");
        assert!(text.len() < 700, "{text}");
    }
}
