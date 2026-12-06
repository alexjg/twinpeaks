# Lean 4 model of Twin Peaks signatures

A standalone Lean 4 formalization of
[Twin Peaks Signatures](../design/spec.md) with no dependencies beyond Lean's
core library. It is organized so that one short file without proofs,
`TwinPeaks/Spec.lean`, states what is guaranteed; Lean checks the proofs
behind it. What the model proves and assumes, and its limits, are summarised
in [`VERIFICATION.md`](../VERIFICATION.md).

## Reading guide

1. Start with [`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean). It contains no
   proofs and uses commit-graph vocabulary only; it needs basic Lean 4 and
   familiarity with causal commit graphs (DAGs).
   - §1 Commit graphs and forks (`CommitGraph`, `IsFork`, `CausalChain`,
     `ForkCutsChainCleanly`): forks as downward-closed subgraphs, and why forks
     cut causal chains into single prefixes (`take k`) and storage fragments into
     single slices (`(drop start).take len`).
   - §2 Scheme interface (`Scheme`, `Authenticates`, `AuthenticatesAll`,
     `streamSession`, `forkProofs`): incremental writer sessions, stateless
     verification (`verify : Domain → Proof → Option (Author × List Commit)`),
     receiver ingestion and compaction, keyless slicing and redaction by a
     commit predicate (`slice`), keyless `reunite` of split storage fragments,
     and the count-hiding projections `shape` and `hiddenSpans` (with an
     optional per-batch `padding` secret on `SignedBatch`). Internal
     representation invariants are carried in dependent types under `Impl/`
     rather than in `Spec.lean`.
   - §3 Security and correctness laws, in two parts. `SatisfiesAuthSpec`
     (authenticity and correctness): unforgeability and domain separation,
     incremental signing, in-order streaming and non-blocking out-of-order
     ingestion, keyless single-proof compaction (`compact_single`: one proof for
     any non-empty tracked session), keyless subset slicing, irreversibility of
     redaction, reunification of boundary splits, and the shape half of count
     hiding (`redaction_hides_count_shape`: redacting two sessions whose commit
     counts share a power-of-two bucket `(2^k / 2, 2^k]` to the same kept
     positions yields proofs of identical `shape`). No law in this part mentions
     `CanDerive`. `SatisfiesSecrecySpec` (secrecy): confidentiality of the
     blinding secrets of excised commits (`redaction_confidential`) and the
     opacity half of count hiding (`redaction_hides_count_opaque`: every
     undisclosed digest of a redacted proof covers a position blinded by an
     underivable secret, an excised commit's secret or the batch's `padding`
     secret). These are symbolic guarantees, not indistinguishability proofs:
     the count influences only values that depend on secrets the holder cannot
     derive. `SatisfiesSpec` extends both.
   - §4 End-to-end commit-graph forking (`AuthenticatesGraph`,
     `ForkAuthenticated`, `ForkRedactionSafe`): forking an authenticated commit
     graph with `forkProofs`, without a key, authenticates `history.filter
     inFork` and makes every surviving proof ineligible for reunification
     (`ForkAuthenticated`); `ForkRedactionSafe` adds that the fork exposes no
     blinding secret of a discarded commit.

2. Check the refinement in
   [`TwinPeaks/Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean). It
   defines `twinPeaksScheme ops : Spec.Scheme` for any seed type and proves:
   - `forkCutsChainCleanly_holds : G.ForkCutsChainCleanly`
   - `twinPeaks_satisfies_auth : Spec.SatisfiesAuthSpec (twinPeaksScheme ops) ...`
     for **any** seed type, under `LawfulCrypto ops` and `SoundCrypto ops
     signedTrees` (`CollisionResistant ops`, `EufCma ops signedTrees`). Each
     law is also its own theorem with only the hypotheses its proof uses:
     `twinPeaks_unforgeable` needs `CollisionResistant` and `EufCma`;
     `twinPeaks_sign_complete` and `twinPeaks_in_order_compacts` need
     `LawfulCrypto`; the other laws need no cryptographic assumption.
   - `twinPeaks_satisfies_secrecy : Spec.SatisfiesSecrecySpec (twinPeaksScheme ops) ...`
     for **symbolic** seeds (`Seed := SymSeed SeqId`, `ops.ggmLeft = SymSeed.left`,
     `ops.ggmRight = SymSeed.right`), under `SoundCrypto` and `SymbolicSeeds`
     (`honestSeed`, `padSeparated`).
   - `twinPeaks_satisfies_spec : Spec.SatisfiesSpec (twinPeaksScheme ops) ...`:
     both, for symbolic seeds.
   - `twinPeaks_forkAuthenticated` (any seed type, no cryptographic
     assumption) and `twinPeaks_forkRedactionSafe` (symbolic seeds), from the
     generic `satisfiesAuthSpec_implies_forkAuthenticated` and
     `satisfiesSpec_implies_forkRedactionSafe`.

3. Optionally, read the concrete examples in
   [`TwinPeaks/Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean): compile-time
   `#guard` tests that exercise `Spec.Scheme` end to end, multi-tab adoption at
   the protocol level, and slicing of a sparse height-62 proof.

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
| `Peak` (in `Impl/Blocks.lean`, not part of `Spec.Scheme`) | `block::Block` (crate-private) | Same aligned dyadic interval, the specification's block `(h, p)`; the Lean model keeps the name `Peak`. |

Nothing checks this correspondence mechanically; see
[`VERIFICATION.md`](../VERIFICATION.md).
[`verification/CORRESPONDENCE.md`](../verification/CORRESPONDENCE.md)
compares the Lean verifier definitions (`verifyProof` and what it depends on)
with the Verus specification `spec_verify_proof`, side by side, and lists
where they differ.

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
| [`Impl/Blocks.lean`](TwinPeaks/Impl/Blocks.lean) | Dyadic intervals (`Peak`), greedy minimal aligned covers (`cover`, `peaks`), `treeHeight`, `stepBlock`, `peaks_length_le_log2`, `peaks_pow2_length` |
| [`Impl/GGM.lean`](TwinPeaks/Impl/GGM.lean) | GGM binary seed tree (`deriveSubseed`, `streamBlockSalts`, `deriveSubseed_trans`) and symbolic PRF confidentiality (`SymSeed`, `redacted_salt_not_derivable`) |
| [`Impl/Merkle.lean`](TwinPeaks/Impl/Merkle.lean) | `DyadicTree`, the single-pass `pushAndMerge` stack machine, its `<= height + 1` stack bound, `tilingEval_sound_against_tree`, `tilingEval_of_subtrees` |
| [`Impl/Proof.lean`](TwinPeaks/Impl/Proof.lean) | Binary Merkle tree with blinded padding (`padTreeHash`, `feedBlocks_honest_root`, `SeedMode`), `PeakProof` (with `pad`), domain-separated stateless `verifyProofDetail`, `verifyProof_sound` under EUF-CMA and collision resistance (and its block form `verifyProof_sound_blocks`: every hidden hash is the honest `padTreeHash` of its subtree), `fullTree_verifies`, `looseTree_verifies`, `convertLooseToFallback_verifies` |
| [`Impl/CountHiding.lean`](TwinPeaks/Impl/CountHiding.lean) | Count hiding under redaction: `ProofShape`, hidden blocks (`hiddenRunBlocks`), shape independence of redacted full-tree proofs (`sliceProof_redact_fullTree_shape_eq`), hidden blocks never meeting revealed seed covers (`parseRuns_hidden_not_in_cover`), secret inputs of a padded subtree hash (`padTreeInputs`) |
| [`Impl/Slicing.lean`](TwinPeaks/Impl/Slicing.lean) | Run-interval `sliceProof` in `O(\|entries\| + \|hashes\| + height)` (merging unwritten padding into the hidden suffix and dropping the pad when `redact = true`), totality of the nested seed and hash covers, `sliceProof_verifies` |
| [`Impl/Protocol.lean`](TwinPeaks/Impl/Protocol.lean) | Multi-writer adoption sequences (`ValidSequence`, `s2_anc_closed_prefix`, `s2_fragment_own_leaves_convex`), incremental `WriterState` (`writerSignStep_verifies`), receiver `TrackerState` (`tryAdvanceFrontier`, `ingestProof`, `compactTracker`, `reuniteSlices`) |
| [`Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean) | Compile-time `#guard` tests of `Spec.Scheme` (`streamSession`, `compact`, `slice` + `reunite`, `forkProofs`) for a non-power-of-two (`n = 5`) and a power-of-two (`n = 8`) session, count hiding (`n = 5` and `n = 8` redact to the same shape; a hidden span made only of padding is keyed by the pad), two-tab adoption, fallback, and slicing of a sparse height-62 proof |
