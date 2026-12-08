# Correspondence between the Verus and Lean specifications

## 1. What this document is for

There are two verifier specifications.

- Verus proves that the Rust `verify_proof` computes `spec_verify_proof`
  (`src/spec.rs`).
- Lean proves the security theorems about `verifyProofDetail`
  (`lean/TwinPeaks/Impl/Verifier.lean`).

The Lean theorems say something about the Rust code only if these are the
same function. This document says how that is established and what is left
for a reader to check.

It is established in two steps.

| Step | What | Checked by |
| --- | --- | --- |
| 1 | `lean/TwinPeaks/Impl/VerusSpec.lean` Part 1 is a faithful copy of `spec_verify_proof` and of every definition it depends on. | A reader, using [`TRANSCRIPTION.md`](TRANSCRIPTION.md) |
| 2 | That copy and `verifyProofDetail` accept the same proofs, with the same root and the same revealed leaves. | Lean (`Impl/VerusSpecProofs.lean`) |

Step 1 is the only comparison a reader has to make. `TRANSCRIPTION.md` shows
the 31 definitions in pairs, Verus above and Lean below. It is generated
from the two sources, and `verify.sh` fails if it is out of date or if a
definition is missing from it. The Lean copy keeps the Verus names, argument
order and branch structure, so each pair is compared line by line with a
fixed notation table.

This document does not rely on any proof body, lemma or executable code.

## 2. The chain

**Verus.** `verify_proof` (`src/verify.rs`, contract in
[`CONTRACTS.md`](CONTRACTS.md)) has two postconditions.

- If it returns `Ok`, every entry resolves, and
  `spec_verify_proof(*domain, abstract_peak_proof(proof, digests)) == Some(summary.root)`
  for the resolved `digests`.
- If every entry resolves and that expression is `Some`, it returns `Ok`.

**Lean, agreement.** The statements are in the "Results" section of
`Impl/VerusSpecProofs.lean`. `V` is any choice of the Verus hash and
signature functions, and `P` is any Verus proof value.

| Theorem | Statement |
| --- | --- |
| `spec_verify_proof_eq` | `(verifyProofDetail (toCryptoOps V ..) domain (toLean P) id).map Prod.fst = spec_verify_proof V domain P`. The two verifiers accept the same proofs and compute the same root. |
| `peak_proof_accepted_eq` | The same for the Boolean forms `verifyProof` and `peak_proof_accepted`. |
| `verifyProofDetail_fits` | If `verifyProofDetail` accepts `p`, under any `ops` and any `resolve`, then `p.height < 64`, `p.unwritten < 2^63` and every run length is at most `2^63`. |
| `toLean_ofLean` | A Lean proof whose numbers fit `u8` and `u64` is `toLean` of a Verus proof. |
| `verifyProofDetail_resolve` | Verifying `p` with `resolve` gives the same root as verifying `p` with its entries already resolved, with `id`. |
| `revealed_eq_spec_revealed_pairs` | If `verifyProofDetail` accepts `p`, the revealed `(index, entry)` pairs it returns are `spec_revealed_pairs 0 p.firstHidden p.runLengths p.entries`. |

The first theorem ranges over Verus values. The next three show that this
loses nothing: every proof the Lean verifier accepts, with any resolver, is
the image of a Verus value. Each theorem depends only on Lean's standard
axioms.

**Lean, security.** The security theorems hold for every `ops`, so they hold
for `toCryptoOps V ..`. [`CLAIMS.md`](CLAIMS.md) lists them with their
assumptions.

**Corresponding inputs.** The three definitions of Part 2 of
`VerusSpec.lean` say which Lean inputs correspond to which Verus inputs.

- `toLean` maps a Verus proof to a Lean proof. `u8` and `u64` fields become
  natural numbers. The resolved `digests` become the `entries`. Every other
  field is copied.
- `ofLean` is the map back, by wrapping casts.
- `toCryptoOps` builds the Lean `CryptoOps` from the Verus functions. Each
  Lean primitive takes natural-number heights and positions and casts them
  to `u8` and `u64` before calling the Verus function. `hashPad`, `hashSeq`,
  `pubOf` and `sign` are free parameters: neither verifier uses them.

## 3. What the transcription leaves out

The Lean copy starts at `AbstractPeakProof` and takes the hash functions as
black boxes. Three things on the Verus side lie outside it. None of them has
a Lean counterpart, so there is nothing to compare, but a reader should know
they are there.

### 3.1 The hash and signature functions

In Lean these are the eight fields of `VerusOps`, with no definition. The
agreement theorems hold for every choice of them. In Verus six of them are
byte layouts over one uninterpreted function, and two are uninterpreted.

<!-- excerpt: src/domain.rs -->
```rust
pub open spec fn spec_be8(x: u64) -> Seq<u8> {
    seq![
        ((x >> 56u64) & 0xffu64) as u8,
        ((x >> 48u64) & 0xffu64) as u8,
        ((x >> 40u64) & 0xffu64) as u8,
        ((x >> 32u64) & 0xffu64) as u8,
        ((x >> 24u64) & 0xffu64) as u8,
        ((x >> 16u64) & 0xffu64) as u8,
        ((x >> 8u64) & 0xffu64) as u8,
        (x & 0xffu64) as u8,
    ]
}

pub open spec fn spec_first16(x: [u8; 32]) -> [u8; 16] {
    [
        x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7],
        x[8], x[9], x[10], x[11], x[12], x[13], x[14], x[15],
    ]
}

pub open spec fn spec_hash_leaf(digest: Digest, salt: Seed, seq_id: SequenceId) -> NodeHash {
    NodeHash(keyed_digest(K_LEAF, digest.0@ + salt.0@ + seq_id.0@))
}

pub open spec fn spec_hash_node(left: NodeHash, right: NodeHash) -> NodeHash {
    NodeHash(keyed_digest(K_NODE, left.0@ + right.0@))
}
// …
pub open spec fn spec_hash_unwritten(pad: Seed, h: u8, p: u64) -> NodeHash {
    NodeHash(keyed_digest(K_UNWRITTEN, pad.0@ + seq![h] + spec_be8(p)))
}
// …
pub open spec fn spec_hash_sign(
    domain: Domain,
    root: NodeHash,
    seq_id: SequenceId,
    height: u8,
) -> [u8; 32] {
    keyed_digest(domain.0, root.0@ + seq_id.0@ + seq![height])
}
// …
pub open spec fn spec_ggm_msg(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seq<u8> {
    seed.0@ + seq_id.0@ + seq![child_h] + spec_be8(child_p)
}

pub open spec fn spec_ggm_left(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_L, spec_ggm_msg(seed, seq_id, child_h, child_p))))
}

pub open spec fn spec_ggm_right(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_R, spec_ggm_msg(seed, seq_id, child_h, child_p))))
}
```

<!-- excerpt: src/trusted/blake3_boundary.rs -->
```rust
pub uninterp spec fn keyed_digest(key: [u8; 32], msg: Seq<u8>) -> [u8; 32];
```

<!-- excerpt: src/trusted/ed25519_boundary.rs -->
```rust
pub uninterp spec fn valid_public_key(bytes: [u8; 32]) -> bool;
pub uninterp spec fn valid_signature(author: [u8; 32], message: Seq<u8>, signature: [u8; 64]) -> bool;
```

The layouts are those of `design/spec.md` §2.2. `spec_hash_sign` returns a
bare `[u8; 32]`; Lean types it as `Hash`.

### 3.2 The byte types and the concrete proof

The Lean copy is generic in the byte types. In Verus they are:

<!-- excerpt: src/types.rs -->
```rust
pub struct Digest(pub [u8; 32]);
// …
pub struct NodeHash(pub [u8; 32]);
// …
pub struct PublicKey(pub [u8; 32]);
// …
pub struct Signature(pub [u8; 64]);
// …
pub struct SequenceId(pub [u8; 16]);
// …
pub struct Seed(pub [u8; 16]);
```

`verify_proof` takes a concrete `PeakProof<R>`. Its contract applies
`spec_verify_proof` to this projection, which copies every field except
`entries` and puts the resolved digests in their place:

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn abstract_peak_proof<R>(
    proof: &PeakProof<R>,
    digests: Seq<Digest>,
) -> AbstractPeakProof {
    AbstractPeakProof {
        author: proof.author,
        seq_id: proof.seq_id,
        height: proof.height,
        unwritten: proof.unwritten,
        pad: proof.pad,
        first_hidden: proof.first_hidden,
        run_lengths: proof.run_lengths@,
        seed_mode: proof.seed_mode,
        seeds: proof.seeds@,
        hashes: proof.hashes@,
        digests,
        signature: proof.signature,
    }
}
```

### 3.3 Entry resolution

Verus resolves every entry before the specification runs, and rejects if one
does not resolve.

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_verify_resolved<R>(
    domain: Domain,
    proof: &PeakProof<R>,
    digests: Option<Seq<Digest>>,
) -> Option<NodeHash> {
    match digests {
        Some(ds) => spec_verify_proof(domain, abstract_peak_proof(proof, ds)),
        None => None,
    }
}
```

<!-- excerpt: src/verify.rs -->
```rust
pub open spec fn entries_resolve<R, Res: DigestResolver<R>>(entries: Seq<R>, resolver: &Res) -> bool {
    forall|i: int| 0 <= i < entries.len() ==> (#[trigger] resolver.spec_resolve(entries[i])) is Some
}
// …
pub open spec fn resolved_digest_seq<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Seq<Digest> {
    Seq::new(entries.len(), |i: int| resolver.spec_resolve(entries[i])->Some_0)
}
// …
pub open spec fn resolved_digests<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Option<Seq<Digest>> {
    if entries_resolve(entries, resolver) {
        Some(resolved_digest_seq(entries, resolver))
    } else {
        None
    }
}
```

Lean's `resolve` is a total function, so Lean has no proof with an
unresolved entry. On proofs whose entries all resolve, take
`resolve r := res.spec_resolve(r)->Some_0`. Then `verifyProofDetail_resolve`
and `spec_verify_proof_eq` give the same acceptance and root as
`spec_verify_resolved`. The rejection of unresolved entries is a Verus-only
rule. It matches `design/spec.md` §5.

## 4. Beyond the verifier

The other operations have no single specification function in Verus. They
have contracts, which are in [`CONTRACTS.md`](CONTRACTS.md). Nothing
mechanical links these contracts to the Lean laws. [`CLAIMS.md`](CLAIMS.md)
explains why the security claims do not need such a link: they are about any
proof the verifier accepts. This table records how the two sets of
statements relate.

| Operation | Lean law (`Spec.lean`) | Verus function | Relation |
| --- | --- | --- | --- |
| Slicing | `slice_empty`, `slice_complete` | `slice_proof` | Same claim. Lean `isSplittable` is Verus `spec_carries_prefix_seeds`. Where Verus returns `MissingPrefixSeeds`, Lean `slice` returns `none`. Lean `keep` is on commits; Verus `keep` is on `(index, entry)`. |
| Redaction | `slice_redact_marks_redacted`, `redaction_preserved`, `redaction_confidential`, `redaction_hides_count_shape`, `redaction_hides_count_opaque` | `redact_proof`, `redact_two_same_shape` | The structural parts agree. Shape equality is proved on both sides. Confidentiality and opacity are Lean only. |
| Reunite | `boundary_split_reunites`, `redacted_cannot_reunite` | `reunite_proof`, `full_proof_slice_reunite` | Different shapes. Lean reunites two slices. Verus takes one slice and all entries. Both prove success on a split of a full proof. |
| Writer step | `sign_complete` | `Writer::complete_step` | Same claim for the new proof. Lean signs internally. Verus takes the signature from the caller and requires it to verify. |
| Full proof, compaction | `compact_single` | `Writer::full_proof`, `Tracker::full_proof` | Same claim. Lean returns an empty list for an empty tracker; Verus returns `Err(EmptySequence)`. |
| Tracker admit | `in_order_compacts`, `ingest_nonblocking` | `Tracker::admit_step`, `verify_admit_fallback` | In-order folding agrees. Both prove that the fallback verifies with the same root. Lean `ingest` takes one commit and any proof; Verus takes a verified loose step and adoption data. |
| Tracker advance | none | `Tracker::advance_from_proof` | Verus only. |
| Unforgeability | `unforgeable` | none | Lean only. Verus treats hashes and signatures as uninterpreted. |

## 5. Differences that remain

None of these is a disagreement between the two verifiers. Lean proves there
is none.

1. **Unresolved entries.** Verus rejects them; Lean cannot express them
   (3.3).
2. **Salts.** The Lean verifier also returns the salt of each revealed leaf.
   `spec_verify_proof` returns only the root, and
   `revealed_eq_spec_revealed_pairs` covers only index and entry.
3. **Collision resistance is stated as injectivity.** The Lean hypothesis
   `CollisionResistant` cannot hold literally for 32-byte hashes. This is
   the stated idealisation (`VERIFICATION.md`, "What is assumed"). The casts
   in `toCryptoOps` add nothing to it: the only injectivity hypothesis with
   a numeric argument is `sign_inj`, and it is stated for heights below 256,
   the range of the one-byte encoding.
4. **Secrecy is symbolic.** `twinPeaks_satisfies_secrecy` requires seeds to
   be symbolic terms. It does not apply to `toCryptoOps V ..`, whose seeds
   are bytes.
5. **The honest root is not compared.** Lean defines the root of an honest
   tree top-down (`padTreeHash`). Verus defines the writer's root as a fold
   (`spec_hist_root`). No theorem relates them. `CLAIMS.md` records what
   depends on this.
6. **`design/spec.md` §3.5 has preconditions that the formal definitions do
   not.** §3.5 requires `h < 63` and at most 64 stack entries when merging.
   Both formal `push_and_merge` definitions are total and stop merging at
   height 63. On the verifier's inputs the outcome is the same: a proof that
   would break a §3.5 precondition does not fold to a single entry of the
   signed height, so it is rejected. Verus proves this
   (`lemma_feed_single_ok`).

Earlier versions of this document listed five further findings. All were
resolved in the code and are in the git history.

## 6. Keeping this document true

`verify.sh` runs three checks on the documents in this directory.

- `extract_transcription.py --check`: `TRANSCRIPTION.md` matches the
  sources, every Verus `spec fn` used by a listed definition is listed, and
  every definition in Part 1 of `VerusSpec.lean` is listed.
- `check_correspondence.py`: every code block in this file that follows an
  `<!-- excerpt: path -->` line occurs verbatim in that file. A line with
  only `// …` marks a gap.
- `extract_contracts.py --check`: `CONTRACTS.md` matches the sources.

`lake build` checks the theorems of section 2.

When `spec_verify_proof` or a definition it uses changes:

1. Make the same change in `VerusSpec.lean` Part 1.
2. Run `lake build`. If an agreement theorem fails, the two verifiers no
   longer agree, or the proof needs repair.
3. Run `python3 verification/extract_transcription.py` and re-read the
   changed pair in `TRANSCRIPTION.md`.

Nothing forces step 1. A change to the Verus source alone shows up as a
changed pair in `TRANSCRIPTION.md`, and `verify.sh` fails until the file is
regenerated. Re-reading the pair is then the check.
