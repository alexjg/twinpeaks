//! Unit tests that need crate-private internals (`block`, `ggm`, `merkle`).
//!
//! Mounted only by the Cargo build (`src/lib.rs`); the Verus harness does not see this file.
use crate::block::{Block, CoverIter};
use crate::domain::{
    K_GGM_L, K_GGM_R, K_LEAF, K_NODE, K_SEQ, ggm_left, ggm_right, hash_leaf, hash_node, hash_seq,
    hash_sign,
};
use crate::ggm::{BlockSaltCursor, SpineCache, derive_subseed};
use crate::merkle::MerkleStack;
use crate::{
    Digest, Domain, IdentityResolver, NodeHash, PeakProof, PublicKey, Seed, SeedMode, SequenceId,
    Signature, redact_proof_with, verify_proof,
};
use ed25519_dalek::{Signer, SigningKey};

fn digest(label: &str) -> Digest {
    Digest(*blake3::hash(label.as_bytes()).as_bytes())
}

/// One GGM step straight from section 3.2:
/// `BLAKE3_KEYED(K_GGM_L|R, seed || seq_id || BE1(c) || BE8(child_p))[0..16]`.
fn raw_ggm_child(key: &[u8; 32], seed: &[u8; 16], seq_id: &[u8; 16], c: u8, child_p: u64) -> Seed {
    let mut msg = Vec::with_capacity(41);
    msg.extend_from_slice(seed);
    msg.extend_from_slice(seq_id);
    msg.push(c);
    msg.extend_from_slice(&child_p.to_be_bytes());
    Seed(
        blake3::keyed_hash(key, &msg).as_bytes()[..16]
            .try_into()
            .unwrap(),
    )
}

/// `salt[i] = seed(0, i)`, walking down from `K_root` at `(64, 0)` with raw BLAKE3 (section 3.2),
/// as `tests/vectors.rs` does.
fn raw_leaf_salt(k_root: &Seed, seq_id: &SequenceId, i: u64) -> Seed {
    let (mut s, mut p) = (*k_root, 0u64);
    for c in (0..64u8).rev() {
        let mid = p + (1u64 << c);
        if i < mid {
            s = raw_ggm_child(&K_GGM_L, &s.0, &seq_id.0, c, p);
        } else {
            s = raw_ggm_child(&K_GGM_R, &s.0, &seq_id.0, c, mid);
            p = mid;
        }
    }
    s
}

/// Iterate a [`CoverIter`] to completion.
fn cover(pos: u64, rem: u64) -> Vec<Block> {
    let mut it = CoverIter::new(pos, rem);
    let mut out = Vec::new();
    while let Some(blk) = it.next_block() {
        out.push(blk);
    }
    out
}

#[test]
fn derive_subseed_matches_raw_blake3_derivation() {
    // `tests/vectors.rs` derives the published salts with raw BLAKE3 only; this ties them to the
    // crate's own derivation (it used to call `derive_subseed` directly).
    let root_bytes: [u8; 16] = core::array::from_fn(|i| 0xf0 + i as u8);
    let k_root = Seed(root_bytes);
    let seq_id = hash_seq(&root_bytes);
    for i in [0u64, 1, 2, 3, 4, 5, 6, 7, 1 << 40, u64::MAX - 1, u64::MAX] {
        assert_eq!(
            derive_subseed(&seq_id, 64, 0, k_root, 0, i),
            raw_leaf_salt(&k_root, &seq_id, i),
            "salt[{i}]"
        );
    }
    // One step of `ggm_left` / `ggm_right` is the raw keyed hash.
    let s = Seed([0x5Au8; 16]);
    assert_eq!(
        ggm_left(&s, &seq_id, 3, 8),
        raw_ggm_child(&K_GGM_L, &s.0, &seq_id.0, 3, 8)
    );
    assert_eq!(
        ggm_right(&s, &seq_id, 3, 16),
        raw_ggm_child(&K_GGM_R, &s.0, &seq_id.0, 3, 16)
    );
}

#[test]
fn hash_functions_match_raw_blake3_layouts() {
    // The integration tests and `tests/vectors.rs` recompute these with raw BLAKE3; this checks
    // the crate's implementations against the same byte layouts (specification section 2.2).
    let root_bytes = [0x3Cu8; 16];
    let seq_id = hash_seq(&root_bytes);
    assert_eq!(
        seq_id.0[..],
        blake3::keyed_hash(&K_SEQ, &root_bytes).as_bytes()[..16]
    );
    let d = digest("leaf");
    let salt = Seed([0x77u8; 16]);
    let leaf = hash_leaf(&d, &salt, &seq_id);
    assert_eq!(
        leaf.0,
        *blake3::keyed_hash(&K_LEAF, &[&d.0[..], &salt.0, &seq_id.0].concat()).as_bytes()
    );
    let other = NodeHash([0x99u8; 32]);
    assert_eq!(
        hash_node(&leaf, &other).0,
        *blake3::keyed_hash(&K_NODE, &[leaf.0, other.0].concat()).as_bytes()
    );
    let domain = Domain::from_context(b"raw-layouts");
    assert_eq!(
        hash_sign(&domain, &leaf, &seq_id, 7),
        *blake3::keyed_hash(&domain.0, &[&leaf.0[..], &seq_id.0, &[7]].concat()).as_bytes()
    );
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
    let s_block = derive_subseed(&seq_id, 64, 0, k_root, h, 0);

    let mut stack = MerkleStack::new();
    let mut hidden_hashes = Vec::new();
    for b in cover(0, hidden_len) {
        let fake = NodeHash(*blake3::hash(&b.start.to_be_bytes()).as_bytes());
        hidden_hashes.push(fake);
        stack.push_and_merge(b.height, fake).unwrap();
    }
    assert_eq!(hidden_hashes.len(), 61);

    let d0 = digest("penultimate");
    let d1 = digest("last");
    let s0 = derive_subseed(&seq_id, h, 0, s_block, 0, hidden_len);
    let s1 = derive_subseed(&seq_id, h, 0, s_block, 0, hidden_len + 1);
    stack
        .push_and_merge(0, hash_leaf(&d0, &s0, &seq_id))
        .unwrap();
    stack
        .push_and_merge(0, hash_leaf(&d1, &s1, &seq_id))
        .unwrap();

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
        seeds: vec![s_block],
        hashes: hidden_hashes,
        entries: vec![d0, d1],
        signature: sig,
    };

    let verified = verify_proof(&domain, &sparse, &IdentityResolver).unwrap();
    assert_eq!(verified.root(), root);

    // Slice down to the single last leaf (index 2^62 - 1) in O(|entries| + |hashes| + h).
    let target_idx = (1u64 << h) - 1;
    let sliced = redact_proof_with(&sparse, |d| Some(*d), |idx, _| idx == target_idx).unwrap();
    assert_eq!(sliced.seed_mode, SeedMode::Revealed);
    assert_eq!(sliced.unwritten, 0);
    assert_eq!(sliced.run_lengths, vec![(1u64 << h) - 1, 1]);
    assert_eq!(sliced.hashes.len(), 62);
    assert_eq!(sliced.seeds.len(), 1);
    assert_eq!(sliced.entries, vec![d1]);
    assert_eq!(
        verify_proof(&domain, &sliced, &IdentityResolver)
            .unwrap()
            .root(),
        root
    );
}

#[test]
fn seeds_and_leaf_hashes_are_bound_to_seq_id() {
    // Identical seed, position, digest and salt in two sequences: every derived value must differ,
    // so a guess checked against one sequence says nothing about another (spec section 9.3).
    let seq_a = SequenceId([0x11u8; 16]);
    let seq_b = SequenceId([0x22u8; 16]);
    let parent = Seed([0x5Au8; 16]);

    assert_ne!(
        ggm_left(&parent, &seq_a, 3, 8),
        ggm_left(&parent, &seq_b, 3, 8)
    );
    assert_ne!(
        ggm_right(&parent, &seq_a, 3, 16),
        ggm_right(&parent, &seq_b, 3, 16)
    );

    let blk = Block::new(4, 16).unwrap();
    let leaf = Block::new(0, 21).unwrap();
    let sa = derive_subseed(
        &seq_a,
        blk.height,
        blk.start,
        parent,
        leaf.height,
        leaf.start,
    );
    let sb = derive_subseed(
        &seq_b,
        blk.height,
        blk.start,
        parent,
        leaf.height,
        leaf.start,
    );
    assert_ne!(sa, sb);
    assert_ne!(
        derive_subseed(&seq_a, 64, 0, parent, 0, 0),
        derive_subseed(&seq_b, 64, 0, parent, 0, 0)
    );
    assert_eq!(SpineCache::new(seq_a, blk, parent).derive(leaf), sa);
    assert_eq!(SpineCache::new(seq_b, blk, parent).derive(leaf), sb);
    let mut ca = BlockSaltCursor::new(seq_a, blk, parent);
    let mut cb = BlockSaltCursor::new(seq_b, blk, parent);
    for _ in 0..16 {
        assert_ne!(ca.next_salt().unwrap(), cb.next_salt().unwrap());
    }

    let d = digest("same digest");
    let salt = Seed([0x77u8; 16]);
    assert_ne!(hash_leaf(&d, &salt, &seq_a), hash_leaf(&d, &salt, &seq_b));
}
