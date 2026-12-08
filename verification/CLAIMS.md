# Claim map: what you must read to believe each claim

This page is the entry point for auditing Twin Peaks without reading proofs
or executable code. For each claim about the **Rust crate** it gives the
chain of evidence, marks every link as machine-checked or human-checked, and
lists what a human has to read. Details are in
[`VERIFICATION.md`](../VERIFICATION.md) and
[`CORRESPONDENCE.md`](CORRESPONDENCE.md).

## The shape of the argument

There are two provers. One human-checked step joins them: reading the Lean
copy of the Verus verifier specification against its source.

```text
 Lean:   Spec.lean laws  ──proved──▶  twinPeaksScheme  ──uses──▶  verifyProofDetail
                                                                        │
                          Lean-proved equal to a transcription of spec_verify_proof;
                          the transcription is the human-checked join
                                                                        │
 Verus:  Rust verify_proof  ──proved equal to──▶  spec_verify_proof  ◀──┘
         Rust slice / redact / reunite / writer / tracker
                      ──proved: output accepted by──▶  spec_verify_proof
```

Two facts keep the audit small:

1. **The join is the verifier only.** Every Lean security law that the
   Rust crate relies on is a statement about *any proof the verifier accepts*
   (A, B and C2 below), so it transfers through the one equation
   `verifyProofDetail` = `spec_verify_proof`. No comparison of the Lean and
   Rust slicers, writers or trackers is needed for security.
2. **Correctness does not go through Lean at all.** That slicing, redaction,
   reunification, compaction and tracking produce proofs the verifier accepts
   is proved by Verus directly on the Rust code (D). The Lean laws that say
   the same about the Lean model are a check of the design, not part of any
   chain to the Rust crate.

Link types used below: **[Lean]** and **[Verus]** are machine-checked;
**[human]** is a definition-by-definition comparison a reader performs;
**[assumed]** is a hypothesis nobody proves; **[test]** is covered only by
`cargo test`.

## A. Unforgeability

> If `verify_proof` returns `Ok` under a domain, the revealed commits are
> leaves, at their stated positions, of a tree that the author really signed
> in that domain.

| # | Link | Kind | Where |
| --- | --- | --- | --- |
| 1 | `verify_proof` returns `Ok` exactly when `spec_verify_proof` accepts, with the same root | [Verus] | `ensures` of `verify_proof`, `src/verify.rs` |
| 2a | The Lean transcription of `spec_verify_proof` says what the Verus source says | [human] | [`TRANSCRIPTION.md`](TRANSCRIPTION.md): the 31 definitions in pairs, generated from `src/` and `lean/TwinPeaks/Impl/VerusSpec.lean` Part 1 |
| 2b | The transcription and `verifyProofDetail` are the same function on corresponding inputs, with the same root and the same revealed leaves; every proof `verifyProofDetail` accepts corresponds to a Verus value | [Lean] | `spec_verify_proof_eq`, `revealed_eq_spec_revealed_pairs`, `verifyProofDetail_fits`, `verifyProofDetail_resolve`, in `Impl/VerusSpecProofs.lean` |
| 3 | A proof `verifyProofDetail` accepts reveals only leaves of an honestly signed tree | [Lean] | `verifyProof_sound`, `Impl/Proof.lean`; restated at commit level as `Spec.unforgeable` |
| 4 | Hashes are injective and domain-separated; signatures cannot be forged | [assumed] | `CollisionResistant`, `EufCma`, `SignedTree`, `Impl/Proof.lean` |
| 5 | BLAKE3 and Ed25519 are deterministic functions of their inputs | [assumed] | five contracts in `src/trusted/`, pinned by `trusted.json` |
| 6 | The crate's hashes use the byte layouts and keys of `design/spec.md` §2.2 | [Verus] for layouts, [test] for key constants and real BLAKE3 | `src/domain.rs`; `tests/vectors.rs` |

Read: the statement of `verifyProof_sound` (about 20 lines), the three
assumption definitions in link 4 (about 40 lines), and link 2a. Link 2a is a
transliteration check. The Lean copy keeps the names, argument order and
branch structure of the Verus source, and `TRANSCRIPTION.md` starts with the
fixed notation table. Then read the six theorem statements under "Results"
in `VerusSpecProofs.lean` and the three definitions of Part 2 of
`VerusSpec.lean` (`toCryptoOps`, `toLean`, `ofLean`), which say what
"corresponding inputs" means. `CORRESPONDENCE.md` §2 summarises both.

Open points:

- Link 2a covers 31 definitions. A script checks that none is missing.
  Three notation changes are not purely syntactic and are stated in
  `TRANSCRIPTION.md`: an out-of-range index and a negative difference cast
  to `nat` are unspecified in Verus and are given fixed values in Lean, and
  the hash functions are parameters. The theorems hold whatever the default
  value is.
- `EufCma` says every valid signature under the author's key is over the
  root of an honest padded tree (`padTreeHash`). For a key used by the Rust
  `Writer`, that needs the writer's signed root (Verus `spec_hist_root`, a
  fold) to be Lean's `padTreeHash` (top-down). `CORRESPONDENCE.md` §5
  lists this pair as not compared. It also needs the key to sign nothing
  else.
- `CollisionResistant` is injectivity, which no real hash satisfies. Read
  the result as: a forgery yields a hash collision or a signature forgery.
  There is no probability bound.

## B. Redaction confidentiality

> A proof in `Revealed` mode that verifies contains no seed from which the
> salt of a hidden commit can be derived.

| # | Link | Kind | Where |
| --- | --- | --- | --- |
| 1 | `redact_proof` output is in `Revealed` mode, has no pad, and is accepted with the input's root | [Verus] | `ensures` of `redact_proof`, `src/slice.rs` |
| 2 | Verifier join, as A.2a and A.2b | [human] and [Lean] | as A |
| 3 | For any accepted `revealed`-mode proof, no excluded commit's salt is derivable from the proof's seeds | [Lean] | `twinPeaks_redaction_confidential`; law `Spec.redaction_confidential` |
| 4 | As A.4, plus: honest writers derive every salt and the pad from one root seed; the pad is not a seed-tree descendant | [assumed] | `SymbolicSeeds` (`honestSeed`, `padSeparated`), `Impl/Refinement.lean` |
| 5 | Seeds are symbolic terms; "derive" means applying the two seed-tree functions | modelling choice | `SymSeed`, `GgmDerivable` |

Read: `Spec.redaction_confidential` (10 lines), `SymbolicSeeds` (20 lines),
and three fields of `twinPeaksScheme`: `isRedacted`, `exposedSecrets`,
`CanDerive`.

Open points:

- This is symbolic, not computational. It says which secrets are unreachable
  by derivation, not that the hidden hashes are indistinguishable from
  random.
- `honestSeed` is a hypothesis about signers. Verus proves the Rust writer
  salts its leaves from its root seed (`PreparedStep::prepared_by`,
  `spec_root_seeds`), but nothing written compares that with the Lean
  expression in `honestSeed`.
- `exposedSecrets p` is `p.seeds`; the pad is not included. A `Revealed`
  proof can carry a pad (a tracker fallback with `unwritten > 0`). This is
  harmless for the law as stated, because such a proof's hidden hashes cover
  written leaves only, but that argument is not written down anywhere.
- It concerns the redacted proof only. A party that kept the unredacted
  proof keeps the secrets.

## C. Count hiding

> A redacted proof does not reveal how many commits its session held, beyond
> the power-of-two bucket.

This is two laws with different chains.

**C1. Shape.** Two sessions in the same bucket, redacted to the same kept
positions, give proofs with the same layout.

| # | Link | Kind | Where |
| --- | --- | --- | --- |
| 1 | A session's compacted proof has the minimal height for its commit count, so two sessions in the same bucket give proofs of the same height | [Verus] | `ensures` of `Writer::full_proof`, `Tracker::full_proof` and `PeakProof::full_tree` |
| 2 | Two accepted proofs of the same height, passed through `redact_proof` with the same positions kept, give outputs with the same layout: first-run kind, run lengths, seed mode, `unwritten`, pad presence, seed count and hash count | [Verus] | `redact_two_same_shape`, `lemma_redact_shape_determined`, `src/verus_proofs/compose.rs` |

Read: the `requires` and `ensures` of `redact_two_same_shape` (about 25
lines) and the definition of `spec_proof_shape` above it.

This chain is Verus only, on the Rust code. The Lean law
`Spec.redaction_hides_count_shape`
(`twinPeaks_redaction_hides_count_shape`) says the same about the Lean
slicer and belongs with the design results in E. The Verus statement is the
more general one: the two inputs need not be compacted proofs, only accepted
ones of equal height.

Open points:

- "Layout" is the tuple `spec_proof_shape`. That these fields are everything
  about a proof except its hash, seed, entry, key and signature values is
  for the reader to check against the proof record (twelve fields).
- Equal layout is not indistinguishability. The values still differ; C2 is
  the claim about them.

**C2. Opacity.** Every hidden hash in an accepted redacted proof covers at
least one position whose salt (or the pad) cannot be derived from the proof.

Same chain as B, with `twinPeaks_redaction_hides_count_opaque` at link 3 and
the field `hiddenSpans` added to the reading list. Same open points as B.

## D. The Rust operations are correct

> The code does not panic or overflow; the verifier computes the
> specification; sliced, redacted, reunited, fallback and compacted proofs
> verify with the same root and reveal exactly the kept commits; a tracker
> that follows its writer always advances.

| # | Link | Kind | Where |
| --- | --- | --- | --- |
| 1 | Each public function meets its contract | [Verus] | [`CONTRACTS.md`](CONTRACTS.md), generated from `src/`; summarised in `VERIFICATION.md` §2 |
| 2 | Chains of operations compose (writer → verify → tracker, full proof → slice → verify, slice → reunite) | [Verus] | `src/verus_proofs/compose.rs` |
| 3 | `spec_verify_proof` says what `design/spec.md` §5 says | [human] | `src/spec.rs` against §5 |
| 4 | Trusted library contracts, as A.5 | [assumed] | `src/trusted/` |
| 5 | Code outside `verus!` blocks (closure forms, `step`, `map_entries`, `Drop`, `Clone`) | [test] | list in `VERIFICATION.md`, "What is not checked by Verus" |

Read: the contracts of the public functions you care about in
[`CONTRACTS.md`](CONTRACTS.md), and `src/spec.rs`. No Lean and no correspondence is needed for this claim.

Open point: all of D is relative to `spec_verify_proof`. "Verifies" means
"that function accepts". What acceptance is worth is claim A.

## E. Results about the design only

These are proved in Lean about the Lean model and have no stated chain to
the Rust crate. They show that the design is coherent; they are not needed
for A to D.

- The correctness laws of `SatisfiesAuthSpec` (`sign_complete`,
  `in_order_compacts`, `ingest_nonblocking`, `compact_single`,
  `slice_complete`, `boundary_split_reunites`, and the others). Their Rust
  counterparts are in D. `CORRESPONDENCE.md` §4 says how the two sets of
  statements relate.
- `ForkAuthenticated` and `ForkRedactionSafe`: forking a whole commit graph.
  They follow from the laws generically.
- `ForkCutsChainCleanly`: a fact about commit graphs, independent of the
  scheme.

## What to run

```sh
cd lean && lake build              # every [Lean] link
bash verification/verify.sh        # every [Verus] link, the trust audit, and
                                   # that TRANSCRIPTION.md, CONTRACTS.md and
                                   # CORRESPONDENCE.md match the sources
cargo test                         # every [test] link
```

## Reading order for a full audit

1. `lean/TwinPeaks/Spec.lean`: what is claimed (proof-free, 530 lines).
2. The assumptions: `CollisionResistant`, `EufCma`, `SignedTree`,
   `SymbolicSeeds`.
3. `twinPeaksScheme` in `Impl/Refinement.lean`: how each `Scheme` field is
   filled. Only the field values matter; skip the embedded proof terms.
4. [`TRANSCRIPTION.md`](TRANSCRIPTION.md): the verifier specification
   Verus proves the code against, and its transcription into Lean, in
   pairs. This is the join a human checks.
5. The "Results" section of `lean/TwinPeaks/Impl/VerusSpecProofs.lean`: the
   theorems that the transcription is the Lean verifier of
   `Impl/Verifier.lean`.
6. [`CONTRACTS.md`](CONTRACTS.md): the contracts of `verify_proof`,
   `redact_proof`, `slice_proof` and whichever writer and tracker methods
   you use.
