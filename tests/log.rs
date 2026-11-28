//! End-to-end checks of single-root logs: writer sessions, verification, and
//! the proofs they emit.
use ed25519_dalek::{Signer, SigningKey};
use twinpeaks::log::head::Head;
use twinpeaks::log::reunite::reunite_log;
use twinpeaks::log::slice::slice_log;
use twinpeaks::log::tracker::{Ingested, Tracker};
use twinpeaks::log::verify::verify_log;
use twinpeaks::log::writer::Writer;
use twinpeaks::{
    CoverIter, Digest, Domain, IdentityResolver, KeepPredicate, PublicKey, SessionSeed, Signature,
};

fn digest(i: u64) -> Digest {
    Digest(*blake3::hash(&i.to_le_bytes()).as_bytes())
}

fn signer(sk: &SigningKey) -> impl Fn(&[u8; 32]) -> Signature + '_ {
    move |m| Signature(sk.sign(m).to_bytes())
}

#[test]
fn every_single_commit_proof_verifies_across_sessions() {
    let sk = SigningKey::from_bytes(&[7; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let mut writer = Writer::resume(
        domain,
        author,
        Head::new(),
        SessionSeed::from_bytes([1; 16]),
    );
    for i in 0..40u64 {
        if i == 17 {
            writer = Writer::resume(
                domain,
                author,
                writer.head(),
                SessionSeed::from_bytes([2; 16]),
            );
        }
        let step = writer.sign(digest(i), signer(&sk)).expect("signs");
        let v = verify_log(&domain, &step.proof, &IdentityResolver).expect("verifies");
        assert_eq!((v.author, v.n, v.root), (author, i + 1, step.root));
        assert_eq!(step.proof.openings.len(), 1);
        assert_eq!(step.proof.openings[0].entries, vec![digest(i)]);
        assert!(step.cover.block.end_excl() == i + 1);
    }
}

#[test]
fn proofs_do_not_replay_across_domains_or_lengths() {
    let sk = SigningKey::from_bytes(&[9; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let mut writer = Writer::resume(
        domain,
        author,
        Head::new(),
        SessionSeed::from_bytes([3; 16]),
    );
    let mut last = None;
    for i in 0..5u64 {
        last = Some(writer.sign(digest(i), signer(&sk)).expect("signs"));
    }
    let step = last.expect("signed");
    let other = Domain::from_context(b"other-app-v1");
    assert!(verify_log(&other, &step.proof, &IdentityResolver).is_err());
    let mut longer = step.proof.clone();
    longer.n += 1;
    assert!(verify_log(&domain, &longer, &IdentityResolver).is_err());
    let mut tampered = step.proof.clone();
    tampered.openings[0].entries[0] = digest(99);
    assert!(verify_log(&domain, &tampered, &IdentityResolver).is_err());
}

#[test]
fn tracker_folds_sessions_and_compacts_with_cover_updates() {
    let sk = SigningKey::from_bytes(&[5; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let mut tracker = Tracker::new(domain, author);
    let mut writer = Writer::resume(
        domain,
        author,
        tracker.head(),
        SessionSeed::from_bytes([1; 16]),
    );
    let mut commits = Vec::new();
    for i in 0..45u64 {
        if i == 13 || i == 30 {
            writer = Writer::resume(
                domain,
                author,
                tracker.head(),
                SessionSeed::from_bytes([i as u8; 16]),
            );
        }
        let step = writer.sign(digest(i), signer(&sk)).expect("signs");
        assert_eq!(tracker.ingest(&step.proof), Ok(Ingested::Folded));
        assert!(tracker.apply_cover(step.cover));
        commits.push(digest(i));
        let proof = tracker.compact(&commits).expect("compacts");
        let v = verify_log(&domain, &proof, &IdentityResolver).expect("compact proof verifies");
        assert_eq!((v.n, v.root), (i + 1, step.root));
        assert!(proof.openings.iter().all(|o| o.hashes.is_empty()));
    }
    // The holder keeps exactly the minimal aligned cover of each session's range.
    let expected: usize = [(0, 13), (13, 17), (30, 15)]
        .iter()
        .map(|&(start, len)| CoverIter::new(start, len).count())
        .sum();
    assert_eq!(tracker.block_count(), expected);
}

#[test]
fn tracker_keeps_out_of_order_proofs_standalone() {
    let sk = SigningKey::from_bytes(&[6; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let mut tracker = Tracker::new(domain, author);
    let mut writer = Writer::resume(
        domain,
        author,
        Head::new(),
        SessionSeed::from_bytes([4; 16]),
    );
    let first = writer.sign(digest(0), signer(&sk)).expect("signs");
    let second = writer.sign(digest(1), signer(&sk)).expect("signs");
    assert_eq!(tracker.ingest(&second.proof), Ok(Ingested::Standalone));
    assert_eq!(tracker.ingest(&first.proof), Ok(Ingested::Folded));
    assert_eq!(tracker.ingest(&second.proof), Ok(Ingested::Folded));
    // A cover update that does not derive the held salts is refused.
    let mut bogus = second.cover;
    bogus.seed.0[0] ^= 1;
    assert!(!tracker.apply_cover(bogus));
}

struct Keep<F: Fn(u64) -> bool>(F);

impl<F: Fn(u64) -> bool> KeepPredicate for Keep<F> {
    fn keep(&self, leaf_index: u64) -> bool {
        (self.0)(leaf_index)
    }
}

/// A 45-commit log over three sessions, compacted by a tracker.
fn compact_log() -> (Domain, PublicKey, twinpeaks::log::LogProof, Vec<Digest>) {
    let sk = SigningKey::from_bytes(&[8; 32]);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::DEFAULT;
    let mut tracker = Tracker::new(domain, author);
    let mut writer = Writer::resume(
        domain,
        author,
        tracker.head(),
        SessionSeed::from_bytes([1; 16]),
    );
    let mut commits = Vec::new();
    for i in 0..45u64 {
        if i == 13 || i == 30 {
            writer = Writer::resume(
                domain,
                author,
                tracker.head(),
                SessionSeed::from_bytes([i as u8; 16]),
            );
        }
        let step = writer.sign(digest(i), signer(&sk)).expect("signs");
        tracker.ingest(&step.proof).expect("ingests");
        tracker.apply_cover(step.cover);
        commits.push(digest(i));
    }
    let proof = tracker.compact(&commits).expect("compacts");
    (domain, author, proof, commits)
}

fn revealed(proof: &twinpeaks::log::LogProof) -> Vec<Digest> {
    proof
        .openings
        .iter()
        .flat_map(|o| o.entries.iter().copied())
        .collect()
}

#[test]
fn slices_keep_exactly_the_selected_commits_and_verify() {
    let (domain, author, proof, commits) = compact_log();
    let full = verify_log(&domain, &proof, &IdentityResolver).expect("verifies");
    let cases: Vec<Box<dyn Fn(u64) -> bool>> = vec![
        Box::new(|i| i < 20),
        Box::new(|i| i >= 40),
        Box::new(|i| i == 44),
        Box::new(|i| i.is_multiple_of(3)),
        Box::new(|i| (10..=31).contains(&i)),
        Box::new(|i| i == 0 || i == 29 || i == 30),
    ];
    for keep in cases {
        let sliced = slice_log(&proof, &IdentityResolver, &Keep(&*keep), true).expect("slices");
        let v = verify_log(&domain, &sliced, &IdentityResolver).expect("slice verifies");
        assert_eq!((v.author, v.n, v.root), (author, full.n, full.root));
        let expected: Vec<Digest> = commits
            .iter()
            .enumerate()
            .filter(|(i, _)| keep(*i as u64))
            .map(|(_, d)| *d)
            .collect();
        assert_eq!(revealed(&sliced), expected);
        assert!(sliced.redacted);
        // Slicing again keeps working on an already-sliced proof.
        let twice = |i: u64| keep(i) && i.is_multiple_of(2);
        let again = slice_log(&sliced, &IdentityResolver, &Keep(twice), true);
        if (0..45).any(twice) {
            let again = again.expect("re-slices");
            assert_eq!(
                verify_log(&domain, &again, &IdentityResolver)
                    .expect("verifies")
                    .root,
                full.root
            );
        } else {
            assert!(again.is_err());
        }
    }
    assert!(slice_log(&proof, &IdentityResolver, &Keep(|_| false), true).is_err());
}

#[test]
fn keeping_only_the_newest_commit_folds_older_peaks() {
    let (_, _, proof, _) = compact_log();
    // 45 = 32 + 8 + 4 + 1: keeping commit 44 folds the first three peaks.
    let sliced = slice_log(&proof, &IdentityResolver, &Keep(|i| i == 44), true).expect("slices");
    assert!(sliced.left.is_some());
    assert_eq!(sliced.openings.len(), 1);
    // A fork keeping a prefix hides the rest behind a handful of hashes.
    let fork = slice_log(&proof, &IdentityResolver, &Keep(|i| i < 20), true).expect("slices");
    let hashes: usize = fork.openings.iter().map(|o| o.hashes.len()).sum();
    assert!(hashes <= 6, "fork carries {hashes} hashes");
}

#[test]
fn storage_slices_reunite_into_the_compact_proof() {
    let (domain, _, proof, commits) = compact_log();
    let full = verify_log(&domain, &proof, &IdentityResolver).expect("verifies");
    for split in [1u64, 13, 20, 30, 44] {
        let left =
            slice_log(&proof, &IdentityResolver, &Keep(|i| i < split), false).expect("slices");
        let right =
            slice_log(&proof, &IdentityResolver, &Keep(|i| i >= split), false).expect("slices");
        let whole = reunite_log(&left, &right, &IdentityResolver).expect("reunites");
        let v = verify_log(&domain, &whole, &IdentityResolver).expect("reunited proof verifies");
        assert_eq!(v.root, full.root);
        assert_eq!(revealed(&whole), commits);
        assert!(whole.left.is_none() && whole.openings.iter().all(|o| o.hashes.is_empty()));
        // Reunite is symmetric in its inputs.
        assert!(reunite_log(&right, &left, &IdentityResolver).is_ok());
    }
    // Redacted slices never reunite, and neither do slices that leave a gap.
    let a = slice_log(&proof, &IdentityResolver, &Keep(|i| i < 20), true).expect("slices");
    let b = slice_log(&proof, &IdentityResolver, &Keep(|i| i >= 20), false).expect("slices");
    assert!(reunite_log(&a, &b, &IdentityResolver).is_err());
    let c = slice_log(&proof, &IdentityResolver, &Keep(|i| i < 19), false).expect("slices");
    assert!(reunite_log(&c, &b, &IdentityResolver).is_err());
}
