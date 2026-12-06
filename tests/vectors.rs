//! Known-answer test vectors (specification Appendix A).
//!
//! Builds one fixed sequence and checks every value against `design/test-vectors.txt`. To
//! regenerate that file after a deliberate protocol change, run:
//!
//! ```sh
//! TWINPEAKS_BLESS_VECTORS=1 cargo test --test vectors
//! ```
//!
//! Every key, hash and seed below is computed with raw `blake3` from the byte layouts of
//! specification §2.2, independently of the crate's own hash code; the crate is used only through
//! its public protocol API, and must reproduce the same root, signature and proofs.
use ed25519_dalek::{Signer, SigningKey};
use std::fmt::Write as _;
use twinpeaks::{
    Digest, Domain, FrontierTracker, FrontierWriter, IdentityResolver, NodeHash, PeakProof,
    PublicKey, RootSeed, SeedMode, SequenceId, Signature, StepOutcome, redact_proof_with,
    reunite_proof, slice_proof_with, verify_proof,
};

const CONTEXT: &[u8] = b"twinpeaks-test-vectors";
const N: u64 = 6;

fn hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(s, "{b:02x}").unwrap();
    }
    s
}

fn line(out: &mut String, name: &str, value: impl AsRef<str>) {
    writeln!(out, "{name} = {}", value.as_ref()).unwrap();
}

fn dump_proof(out: &mut String, name: &str, p: &PeakProof) {
    line(out, &format!("{name}.author"), hex(&p.author.0));
    line(out, &format!("{name}.seq_id"), hex(&p.seq_id.0));
    line(out, &format!("{name}.height"), p.height.to_string());
    line(out, &format!("{name}.unwritten"), p.unwritten.to_string());
    line(
        out,
        &format!("{name}.pad"),
        p.pad.map_or("none".to_string(), |s| hex(&s.0)),
    );
    line(
        out,
        &format!("{name}.first_hidden"),
        p.first_hidden.to_string(),
    );
    let runs: Vec<String> = p.run_lengths.iter().map(u64::to_string).collect();
    line(out, &format!("{name}.run_lengths"), runs.join(" "));
    let mode = match p.seed_mode {
        SeedMode::Revealed => "Revealed",
        SeedMode::Prefix => "Prefix",
        SeedMode::LooseStep => "LooseStep",
    };
    line(out, &format!("{name}.seed_mode"), mode);
    for (i, s) in p.seeds.iter().enumerate() {
        line(out, &format!("{name}.seeds[{i}]"), hex(&s.0));
    }
    for (i, h) in p.hashes.iter().enumerate() {
        line(out, &format!("{name}.hashes[{i}]"), hex(&h.0));
    }
    for (i, d) in p.entries.iter().enumerate() {
        line(out, &format!("{name}.entries[{i}]"), hex(&d.0));
    }
    line(out, &format!("{name}.signature"), hex(&p.signature.0));
}

/// Fixed key `derive_key("twinpeaks-v1 <name>", b"")` (section 2.2).
fn key(name: &str) -> [u8; 32] {
    blake3::derive_key(&format!("twinpeaks-v1 {name}"), b"")
}

/// `BLAKE3_KEYED(key, parts[0] || parts[1] || ...)`, checking the message length of section 2.2.
fn keyed(key: &[u8; 32], parts: &[&[u8]], len: usize) -> [u8; 32] {
    let msg = parts.concat();
    assert_eq!(msg.len(), len);
    *blake3::keyed_hash(key, &msg).as_bytes()
}

fn first16(x: [u8; 32]) -> [u8; 16] {
    x[..16].try_into().unwrap()
}

/// One GGM step straight from section 3.2:
/// `BLAKE3_KEYED(K_GGM_L|R, seed || seq_id || BE1(c) || BE8(child_p))[0..16]`.
fn ggm_child(key: &[u8; 32], seed: &[u8; 16], seq_id: &[u8; 16], c: u8, child_p: u64) -> [u8; 16] {
    first16(keyed(
        key,
        &[seed, seq_id, &[c], &child_p.to_be_bytes()],
        41,
    ))
}

/// `salt[i] = seed(0, i)`, walking down from `K_root` at `(64, 0)` (section 3.2).
fn leaf_salt(k_root: &[u8; 16], seq_id: &[u8; 16], i: u64) -> [u8; 16] {
    let (k_ggm_l, k_ggm_r) = (key("ggm-left"), key("ggm-right"));
    let (mut s, mut p) = (*k_root, 0u64);
    for c in (0..64u8).rev() {
        let mid = p + (1u64 << c);
        if i < mid {
            s = ggm_child(&k_ggm_l, &s, seq_id, c, p);
        } else {
            s = ggm_child(&k_ggm_r, &s, seq_id, c, mid);
            p = mid;
        }
    }
    s
}

/// `H(0, i) = BLAKE3_KEYED(K_LEAF, d_i || salt[i] || seq_id)` (section 3.3).
fn leaf_hash(d: &[u8; 32], salt: &[u8; 16], seq_id: &[u8; 16]) -> [u8; 32] {
    keyed(&key("leaf"), &[d, salt, seq_id], 64)
}

/// `BLAKE3_KEYED(K_NODE, left || right)` (section 3.3).
fn node_hash(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    keyed(&key("node"), &[left, right], 64)
}

fn generate() -> String {
    let sk_bytes: [u8; 32] = core::array::from_fn(|i| i as u8);
    let root_bytes: [u8; 16] = core::array::from_fn(|i| 0xf0 + i as u8);
    let sk = SigningKey::from_bytes(&sk_bytes);
    let author = PublicKey(sk.verifying_key().to_bytes());
    let domain = Domain::from_context(CONTEXT);
    let digests: Vec<Digest> = (0..N as u8).map(|i| Digest([0xa0 + i; 32])).collect();

    let mut out = String::new();
    out.push_str(
        "# Twin Peaks known-answer test vectors (specification Appendix A).\n\
         # Generated and checked by tests/vectors.rs. Do not edit by hand.\n\
         # All byte strings are lowercase hex; integers are decimal.\n",
    );

    out.push_str("\n# Fixed domain keys (section 2.2)\n");
    for (label, name) in [
        ("K_LEAF", "leaf"),
        ("K_NODE", "node"),
        ("K_UNWRITTEN", "unwritten"),
        ("K_PAD", "pad"),
        ("K_SEQ", "seq"),
        ("K_GGM_L", "ggm-left"),
        ("K_GGM_R", "ggm-right"),
    ] {
        line(&mut out, label, hex(&key(name)));
    }

    out.push_str("\n# Inputs\n");
    line(
        &mut out,
        "app_domain",
        format!("\"{}\"", core::str::from_utf8(CONTEXT).unwrap()),
    );
    line(&mut out, "ed25519_secret_seed", hex(&sk_bytes));
    line(&mut out, "K_root", hex(&root_bytes));
    for (i, d) in digests.iter().enumerate() {
        line(&mut out, &format!("d[{i}]"), hex(&d.0));
    }

    // Primitives computed directly from the definitions in sections 2 and 3.
    out.push_str("\n# Derived values for n = 6 (H = 3, unwritten = 2)\n");
    let k_sign = blake3::derive_key("twinpeaks-v1 root", CONTEXT);
    assert_eq!(domain.0, k_sign, "Domain::from_context matches section 2.2");
    line(&mut out, "K_SIGN", hex(&k_sign));
    line(&mut out, "author", hex(&author.0));
    let seq_id = first16(keyed(&key("seq"), &[&root_bytes], 16));
    line(&mut out, "seq_id", hex(&seq_id));
    let mut leaf = Vec::new();
    for (i, d) in digests.iter().enumerate() {
        let salt = leaf_salt(&root_bytes, &seq_id, i as u64);
        line(&mut out, &format!("salt[{i}]"), hex(&salt));
        leaf.push(leaf_hash(&d.0, &salt, &seq_id));
    }
    for (i, h) in leaf.iter().enumerate() {
        line(&mut out, &format!("H(0,{i})"), hex(h));
    }
    let pad = first16(keyed(&key("pad"), &[&root_bytes, &N.to_be_bytes()], 24));
    line(&mut out, "pad_6", hex(&pad));
    let u = keyed(&key("unwritten"), &[&pad, &[1], &6u64.to_be_bytes()], 25);
    line(&mut out, "U(pad_6,1,6)", hex(&u));
    let h10 = node_hash(&leaf[0], &leaf[1]);
    let h12 = node_hash(&leaf[2], &leaf[3]);
    let h14 = node_hash(&leaf[4], &leaf[5]);
    let h20 = node_hash(&h10, &h12);
    let h24 = node_hash(&h14, &u);
    let root = node_hash(&h20, &h24);
    line(&mut out, "H(1,0)", hex(&h10));
    line(&mut out, "H(1,2)", hex(&h12));
    line(&mut out, "H(1,4)", hex(&h14));
    line(&mut out, "H(2,0)", hex(&h20));
    line(&mut out, "H(2,4)", hex(&h24));
    line(&mut out, "R_6", hex(&root));
    let message = keyed(&k_sign, &[&root, &seq_id, &[3]], 49);
    line(&mut out, "M", hex(&message));
    line(&mut out, "sigma_6", hex(&sk.sign(&message).to_bytes()));

    // The same sequence through the public protocol API.
    let seq_id = SequenceId(seq_id);
    let root = NodeHash(root);
    let mut writer = FrontierWriter::new(domain, author, RootSeed::from_bytes(root_bytes));
    assert_eq!(writer.seq_id(), seq_id);
    let mut tracker = FrontierTracker::new(domain, author, seq_id);
    let mut last = None;
    for &d in &digests {
        let step = writer
            .step(&[], d, |m| Signature(sk.sign(m).to_bytes()))
            .unwrap();
        let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
        assert!(matches!(
            tracker.admit_step(&verified, d, &[], &step.extra_seeds),
            Ok(StepOutcome::Advanced { .. })
        ));
        last = Some(step);
    }
    let last = last.unwrap();
    assert_eq!(last.own_root, root, "writer root matches the definitions");
    assert_eq!(last.own_proof.signature.0, sk.sign(&message).to_bytes());
    assert_eq!(last.own_proof.pad.map(|p| p.0), Some(pad));

    out.push_str("\n# Loose proof for d[5] (section 4.2, loose form)\n");
    dump_proof(&mut out, "loose", &last.own_proof);

    let full = tracker.full_proof(digests.clone()).unwrap();
    assert_eq!(writer.full_proof(digests.clone()).unwrap(), full);
    assert_eq!(
        verify_proof(&domain, &full, &IdentityResolver)
            .unwrap()
            .root(),
        root
    );
    out.push_str("\n# Full-tree proof for d[0..6] (section 4.2, full tree)\n");
    dump_proof(&mut out, "full", &full);

    let boundary = slice_proof_with(&full, |d| Some(*d), |i, _| i >= 3).unwrap();
    assert_eq!(
        verify_proof(&domain, &boundary, &IdentityResolver)
            .unwrap()
            .root(),
        root
    );
    let (reunited, _) =
        reunite_proof(&domain, &boundary, digests.clone(), &IdentityResolver).unwrap();
    assert_eq!(reunited, full);
    out.push_str(
        "\n# Boundary slice of the full proof keeping leaves 3..6, redact = false (section 8.1)\n",
    );
    dump_proof(&mut out, "boundary", &boundary);

    let redacted = redact_proof_with(&full, |d| Some(*d), |i, _| i <= 2).unwrap();
    assert_eq!(
        verify_proof(&domain, &redacted, &IdentityResolver)
            .unwrap()
            .root(),
        root
    );
    out.push_str(
        "\n# Redacted fork of the full proof keeping leaves 0..3, redact = true (section 8.1)\n",
    );
    dump_proof(&mut out, "redacted", &redacted);

    out
}

#[test]
fn known_answer_vectors_match_checked_in_file() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/design/test-vectors.txt");
    let generated = generate();
    if std::env::var_os("TWINPEAKS_BLESS_VECTORS").is_some() {
        std::fs::write(path, &generated).unwrap();
        return;
    }
    let expected = std::fs::read_to_string(path)
        .expect("design/test-vectors.txt is missing; see the header of tests/vectors.rs");
    assert_eq!(
        generated, expected,
        "test vectors changed; if the protocol change is deliberate, regenerate with \
         TWINPEAKS_BLESS_VECTORS=1 cargo test --test vectors"
    );
}
