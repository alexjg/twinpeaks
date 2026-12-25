# Lean 4 model of Twin Peaks signatures

A standalone Lean 4 formalization of
[Twin Peaks Signatures](../design/spec.md) with no dependencies beyond Lean's
core library. It is organized so that one short file without proofs,
`TwinPeaks/Spec.lean`, states what is guaranteed; Lean checks the proofs
behind it. What the model proves and assumes, and its limits, are summarised
in [`VERIFICATION.md`](../VERIFICATION.md).

## Reading guide

Read [`design/overview.md`](../design/overview.md) first. It states the ten
promises in plain language. This guide then takes you through
[`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean), which states the same promises
formally, and on to the one definition that connects the specification to the
construction.

### Step 1. Enough Lean to read the specification

`Spec.lean` contains no proofs, so only a little notation is needed.

| You see | Read it as |
| --- | --- |
| `structure X where` followed by fields | A record. When the structure ends in `: Prop`, each field is a statement and the record is all of them together. |
| `f : A → B → C` | `f` takes an `A` and a `B` and gives a `C`. |
| `∀ x y, P → Q → R` | For all `x` and `y`: if `P` and `Q` then `R`. Everything before the last arrow is a hypothesis. |
| `∃ x ∈ xs, P` | Some member `x` of the list `xs` satisfies `P`. |
| `Option A`, `some a`, `none` | A result that may be absent. `none` is how failure is written. |
| `xs ++ ys`, `xs.filter keep`, `xs.take k`, `xs.drop k` | List append; the members satisfying `keep`, in order; the first `k`; all but the first `k`. |
| `xs.Sublist ys` | `xs` is `ys` with some members deleted. Order is kept. |
| `S.verify`, `S.Proof` | The `verify` operation and the `Proof` type of the scheme `S`. |
| `Proof : Type` as a field | The scheme chooses this type. The specification knows nothing about what is inside it. |
| `{domain author}` in braces | Arguments Lean fills in by itself. Ignore them. |
| `let (a, b) := e` | Name the two parts of the pair `e`. |

### Step 2. Read `Spec.lean` against the overview

The file has four sections. The table gives, for each term of the overview,
the Lean name to look for.

**Section 1, commit graphs.** This is the last paragraph of "Forking a whole
history" in the overview.

| Overview | `Spec.lean` |
| --- | --- |
| commit graph, ancestor | `CommitGraph`, its field `anc` |
| a fork | `IsFork inFork`: keeping `y` keeps every ancestor of `y` |
| a session is a chain | `CausalChain` |
| a fork keeps a prefix; two forks differ by one stretch | `ForkCutsChainCleanly`, two parts joined by `∧` |

**Section 2, the operations.** This is "The cast". `Scheme` is a record with
one field per operation.

| Overview | `Spec.lean` |
| --- | --- |
| author, signing key | type parameters `Author`, `SigningKey`; `authorOfKey` |
| proof; verifying it | `Proof`, `verify` |
| compact, redacted, splittable | `isCompact`, `isRedacted`, `isSplittable` |
| writer, its seed, signing one commit | `Writer`, `SessionSeed`, `newWriter`, `sign` |
| tracker, folding in a proof, one proof for everything | `Tracker`, `newTracker`, `ingest`, `compact` |
| slicing (the flag chooses redacting or not), joining | `slice`, `reunite` |
| a commit's secret; what a proof contains; "can be derived" | `Secret`, `exposedSecrets`, `CanDerive` |
| layout; what each hidden hash covers | `Shape`, `shape`, `hiddenSpans` |
| batch | `SignedBatch`, defined just before `Scheme` |

Four definitions after `Scheme` are used by the laws:

- `Authenticates domain proof author commits` means `verify` returns exactly
  that author and that list.
- `AuthenticatesAll` is the same for a list of proofs whose commit lists are
  joined end to end.
- `streamSession` signs a list of commits one by one and feeds each proof to
  a tracker. It gives `none` if the tracker ever declines to fold one in.
- `forkProofs` redacts every proof in a list and drops the empty ones.

**Section 3, the promises.** `SatisfiesAuthSpec` holds promises 1 to 8 and
`SatisfiesSecrecySpec` holds 9 and 10. The comment above each group of
fields carries the promise's number. Points that are easy to miss:

| Promise | Field | Notice |
| --- | --- | --- |
| all | `signedLog` | Both structures take a list of batches as a parameter. It stands for everything honest authors signed. The laws are relative to it; nothing in this file builds it. |
| 1 | `unforgeable` | `Sublist`, not equality: a proof may show part of a batch. `batch.domain = domain` is what stops a proof being replayed in another application. |
| 2 | `sign_complete` | The hypothesis `length + 1 ≤ 2 ^ 63` is the session size limit. |
| 3 | `in_order_compacts` | Stated through `streamSession`: it returns a tracker, and that tracker holds exactly the commits. |
| 3 | `ingest_nonblocking` | The hypothesis is that the proof authenticates exactly one commit `[c]` for the tracker's own domain and author. The two cases of the `match` are "folded in" and "handed back". |
| 4 | `compact_single` | `compact` returns a list of proofs. The last line says the list has one member when the tracker is not empty. |
| 5 | `slice_complete` | The hypothesis `redact = true ∨ isSplittable proof` is "redacting works on any proof, non-redacting only on splittable ones". |
| 7 | `boundary_split_reunites` | The two pieces are cut by `inLeft` and by its negation. |
| 8 | `redaction_hides_count_shape` | `len ≤ 2 ^ k` with `2 ^ k < 2 * len` is "same bucket". The line with `getD i false` is "the same positions are kept"; positions past the end count as not kept. |
| 9 | `redaction_confidential` | `∃ batch ∈ signedLog`: the law names one signed batch and speaks about its entries. `c ∉ revealed` is "the proof leaves `c` out". |
| 10 | `redaction_hides_count_opaque` | For each hidden span there is a position `i` inside it, and one of two cases holds: `i` is a commit whose secret is out of reach, or `i` is past the last commit and the padding secret is out of reach. |

`SatisfiesSpec` at the end of the section is the two structures together.

**Section 4, forking.** `AuthenticatesGraph` says a set of proofs
authenticates a history: every proof verifies, every commit of the history
is covered under its own author, and no proof shows a commit outside the
history. `ForkAuthenticated` and `ForkRedactionSafe` are the two results of
"Forking a whole history".

### Step 3. How the construction fills in the specification

Everything in `Spec.lean` is about an arbitrary `Scheme`. The Twin Peaks
construction enters at one definition, `twinPeaksScheme` in
[`TwinPeaks/Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean), which
gives a value for every field of `Scheme`. This table is that definition.
It is the only place where the vocabulary of the specification (commits,
proofs, secrets) meets the vocabulary of the construction (trees, runs,
seeds), which is what
[`verification/TRANSCRIPTION.md`](../verification/TRANSCRIPTION.md) is
written in.

| `Scheme` field | Value in `twinPeaksScheme` | In words |
| --- | --- | --- |
| `Proof` | `PeakProof` | The proof record, defined in `Impl/Verifier.lean`. |
| `verify domain p` | `verifyProofDetail ops domain p id`, keeping `p.author` and the revealed entries | The stateless verifier, defined in `Impl/Verifier.lean`. This is the function the correspondence compares with the Rust specification. |
| `isCompact p` | `p.hashes.isEmpty` | The proof carries no hashes. |
| `isRedacted p` | `p.seedMode == .revealed` | The proof carries a seed for each revealed block and nothing more general. |
| `isSplittable p` | `p.seedMode == .prefix`, or `.looseStep` with a span of one leaf | The proof still carries the seeds for the whole prefix. |
| `SessionSeed`, `Secret` | `Seed` | One type serves as session seed, leaf salt and pad. |
| `Writer`, `newWriter seed` | `WriterState`, with no commits and `seed` | |
| `sign` | `writerSignStep` with no adopted commits | One signing step. |
| `Tracker domain author` | `ValidTracker ops domain author` | A tracker state together with a proof that its compacted form verifies. This is why the definition of `ingest` contains a long proof term; skip it. |
| `ingest` | `ingestProof` | |
| `compact` | `compactTracker` | |
| `slice p keep redact` | `sliceByCommit`, which calls `sliceProof` | The slicer, with `keep` translated from commits to positions. |
| `reunite` | `reuniteSlices` | |
| `exposedSecrets p` | `p.seeds` | The seeds the proof carries. |
| `CanDerive` | `GgmDerivable ops` | In the known list, or reached from it by the two seed-tree functions. |
| `Shape`, `shape` | `ProofShape`, `p.shape` | Height, unwritten count, whether there is a pad, the runs, the seed mode, and the numbers of seeds and hashes. |
| `hiddenSpans p` | start and size of each block in `p.hiddenBlocks` | The blocks that the hidden runs break into. |
| `signedLog` | `signedTrees.map signedTreeToBatch` | Each honestly signed tree, read as a batch: its written leaves as `(commit, salt)` pairs and its pad as the padding secret. |

The theorems that the construction satisfies the specification are in the
same file:

- `twinPeaks_satisfies_auth`: promises 1 to 8, for any seed type, assuming
  `LawfulCrypto` and `SoundCrypto`.
- `twinPeaks_satisfies_secrecy`: promises 9 and 10, for symbolic seeds,
  assuming `SoundCrypto` and `SymbolicSeeds`.
- `twinPeaks_satisfies_spec`: both.
- `twinPeaks_forkAuthenticated`, `twinPeaks_forkRedactionSafe`,
  `forkCutsChainCleanly_holds`: section 4 and section 1.

What each assumption means is in
[`VERIFICATION.md`](../VERIFICATION.md), "What is assumed". How each promise
reaches the Rust crate is in
[`verification/CLAIMS.md`](../verification/CLAIMS.md).

### Step 4. Optional: the examples

[`TwinPeaks/Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean) runs the
scheme on small sessions as compile-time `#guard` tests: sessions of five
and eight commits, slicing and joining, forking, count hiding, two writers
adopting each other's commits, and a sparse proof of height 62.

## Differences from the Rust API

`Spec.Scheme` states the scheme at the level of commits, not leaf positions,
so its operations do not line up one-to-one with the crate's functions:

| `Spec.Scheme` | Rust crate | Difference |
| --- | --- | --- |
| `sign` | `Writer::step` (`FrontierWriter::step` underneath) | The spec-level `sign` adds one commit. Like `Writer`, the model's writer state keeps its commits. Adoption of other writers' commits in the same step is modelled only in `Impl/Protocol.lean` (`appendWriterStep`, `ValidSequence`). |
| `slice proof keep redact` | `slice_proof` (`redact = false`), `redact_proof` (`redact = true`) | The spec has one function with a `redact` flag; the crate has two, each with a `_with` closure form. The spec's `keep` is a predicate on commits; the crate's receives each revealed leaf's index and its entry. `Scheme.isSplittable` is `spec_carries_prefix_seeds` (a `Prefix` proof, or a `LooseStep` proof of span 1): on any other proof `slice … false` returns `none` where `slice_proof` returns `MissingPrefixSeeds`, and `slice_complete` promises success with `redact = false` only on splittable proofs. |
| `reunite p₁ p₂` | `reunite_proof` | The spec reunites two slices; the crate takes one slice plus the full list of entries. |
| `compact tracker` | `Tracker::full_proof` | The model's tracker (`TrackerState`) keeps its leaves, as `Tracker` does. The spec returns a list of proofs (empty for an empty tracker, otherwise one); the crate returns `Err(EmptySequence)` for an empty tracker. `FrontierTracker::full_proof` builds the same proof with the entries taken from the caller. `Writer::full_proof` builds it from the writer's side and has no counterpart in `Spec.Scheme`. |
| `ingest` | `verify_proof` then `Tracker::admit_step` | The spec's `ingest` takes any proof; in the crate, `admit_step` takes the `Verified` token that only `verify_proof` produces, so verification is a separate first call whose failure the caller handles. `admit_step` returns `Err` for a token of another domain, author or sequence, or for a proof that is not a loose step. |
| `Peak` (in `Impl/Verifier.lean`, not part of `Spec.Scheme`) | `block::Block` (crate-private) | Same aligned dyadic interval, the specification's block `(h, p)`; the Lean model keeps the name `Peak`. |

Nothing checks the table above mechanically; see
[`VERIFICATION.md`](../VERIFICATION.md). The verifier is the exception:
`Impl/VerusSpecProofs.lean` proves that the Lean verifier equals a Lean copy
of the Verus specification `spec_verify_proof`.
[`verification/CORRESPONDENCE.md`](../verification/CORRESPONDENCE.md) states
those theorems, and
[`verification/TRANSCRIPTION.md`](../verification/TRANSCRIPTION.md) shows
the copy next to its Verus source.

## Building and checking

With `elan` (uses `lean-toolchain` `v4.35.0`):

```sh
cd lean && lake build
```

With Nix:

```sh
nix shell nixpkgs#lean4 -c lake --dir lean build
```

The model uses only Lean 4's core library and contains no `sorry` and no
custom axioms.

## Module index

| Module | Role |
| --- | --- |
| [`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean) | The commit-graph problem and specification, without proofs (`CommitGraph`, `Scheme`, `SatisfiesAuthSpec`, `SatisfiesSecrecySpec`, `SatisfiesSpec`, `AuthenticatesGraph`, `ForkAuthenticated`, `ForkRedactionSafe`) |
| [`Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean) | The dependent tracker wrapper `ValidTracker`, `twinPeaksScheme` (any seed type; `CanDerive` is `GgmDerivable ops`, which is `DerivableFrom` for symbolic seeds), opacity of redacted proofs (`redacted_hidden_blocks_blinded`: the pad and excised salts are underivable, and every hidden hash has an underivable input), and the end-to-end proofs of `ForkCutsChainCleanly`, `SatisfiesAuthSpec` and `ForkAuthenticated` (any seed type), and `SatisfiesSecrecySpec`, `SatisfiesSpec` and `ForkRedactionSafe` (symbolic seeds) |
| [`Impl/Verifier.lean`](TwinPeaks/Impl/Verifier.lean) | The verifier as definitions only: `verifyProofDetail` and everything it depends on (`Peak`, `cover`, `peaks`, `treeHeight`, `stepBlock`, `deriveSubseed`, `streamBlockSalts`, `pushAndMerge`, `feedBlocks`, `CryptoOps`, `SeedMode`, `PeakProof`, `parseRuns`, `headerChecksOk`, `unwrittenBlocks`). No imports and no theorems. This is the file `verification/CORRESPONDENCE.md` compares with `src/spec.rs`; the theorems about these definitions are in the four files below. |
| [`Impl/VerusSpec.lean`](TwinPeaks/Impl/VerusSpec.lean) | Part 1: the Verus verifier specification `spec_verify_proof` (`src/spec.rs`) and everything it depends on, transcribed into Lean line by line, with machine integers and explicit casts. Part 2: the representation map (`toCryptoOps`, `toLean`, `ofLean`). No theorems. |
| [`Impl/VerusSpecProofs.lean`](TwinPeaks/Impl/VerusSpecProofs.lean) | Proofs that the transcription and the Lean verifier agree: `spec_verify_proof_eq` (same acceptance, same root), `revealed_eq_spec_revealed_pairs`, `verifyProofDetail_fits`, `toLean_ofLean`, `verifyProofDetail_resolve`. Read only the "Results" section. |
| [`Impl/Blocks.lean`](TwinPeaks/Impl/Blocks.lean) | Dyadic intervals (`Peak`), greedy minimal aligned covers (`cover`, `peaks`), `treeHeight`, `stepBlock`, `peaks_length_le_log2`, `peaks_pow2_length` |
| [`Impl/GGM.lean`](TwinPeaks/Impl/GGM.lean) | GGM binary seed tree (`deriveSubseed`, `streamBlockSalts`, `deriveSubseed_trans`) and symbolic PRF confidentiality (`SymSeed`, `redacted_salt_not_derivable`) |
| [`Impl/Merkle.lean`](TwinPeaks/Impl/Merkle.lean) | `DyadicTree`, the single-pass `pushAndMerge` stack machine, its `<= height + 1` stack bound, `tilingEval_sound_against_tree`, `tilingEval_of_subtrees` |
| [`Impl/Proof.lean`](TwinPeaks/Impl/Proof.lean) | Binary Merkle tree with blinded padding (`padTreeHash`, `feedBlocks_honest_root`, `SeedMode`), `PeakProof` (with `pad`), domain-separated stateless `verifyProofDetail`, `verifyProof_sound` under EUF-CMA and collision resistance (and its block form `verifyProof_sound_blocks`: every hidden hash is the honest `padTreeHash` of its subtree), `fullTree_verifies`, `looseTree_verifies`, `convertLooseToFallback_verifies` |
| [`Impl/CountHiding.lean`](TwinPeaks/Impl/CountHiding.lean) | Count hiding under redaction: `ProofShape`, hidden blocks (`hiddenRunBlocks`), shape independence of redacted full-tree proofs (`sliceProof_redact_fullTree_shape_eq`), hidden blocks never meeting revealed seed covers (`parseRuns_hidden_not_in_cover`), secret inputs of a padded subtree hash (`padTreeInputs`) |
| [`Impl/Slicing.lean`](TwinPeaks/Impl/Slicing.lean) | Run-interval `sliceProof` in `O(\|entries\| + \|hashes\| + height)` (merging unwritten padding into the hidden suffix and dropping the pad when `redact = true`), totality of the nested seed and hash covers, `sliceProof_verifies` |
| [`Impl/Protocol.lean`](TwinPeaks/Impl/Protocol.lean) | Multi-writer adoption sequences (`ValidSequence`, `s2_anc_closed_prefix`, `s2_fragment_own_leaves_convex`), incremental `WriterState` (`writerSignStep_verifies`), receiver `TrackerState` (`tryAdvanceFrontier`, `ingestProof`, `compactTracker`, `reuniteSlices`) |
| [`Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean) | Compile-time `#guard` tests of `Spec.Scheme` (`streamSession`, `compact`, `slice` + `reunite`, `forkProofs`) for a non-power-of-two (`n = 5`) and a power-of-two (`n = 8`) session, count hiding (`n = 5` and `n = 8` redact to the same shape; a hidden span made only of padding is keyed by the pad), two-tab adoption, fallback, and slicing of a sparse height-62 proof |
| [`Impl/CrossFork.lean`](TwinPeaks/Impl/CrossFork.lean) | Cross-fork secrecy (see [`design/cross-fork-secrecy.md`](../design/cross-fork-secrecy.md)): `crossFork_salt_not_derivable` (the seeds of *all* fork witnesses for branch `A`, redacted or kept verbatim, across sessions, derive no salt outside `A`), `crossFork_secrecy` (a holder of those witnesses who can guess every digest cannot test any guess about branch `B`, as symbolic static equivalence), `crossFork_relabelled_world` / `crossFork_worlds_indistinguishable` (the relabelled frame is exactly what honest writers produce when `B` holds relabelled contents, so the two worlds look the same), the kernel-checked examples `crossFork_nonvacuous` (every seed mode) and `prefix_seed_unauthenticated` (why verbatim seeds must be assumed honest), and `CountLeak.forks_padding` (a kernel-checked counterexample showing redacted forks leak the pre-fork leaf count; TODO(count-hiding)) |
