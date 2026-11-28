# Lean 4 Model of Twin Peaks Signatures

Standalone, zero-dependency Lean 4 formalization of
[Twin Peaks Signatures](../design/spec.md), organized so you only need to read
**one short, proof-free file** (`TwinPeaks/Spec.lean`) to understand what is
being guaranteed, while Lean checks all proofs behind the scenes.

## Reading Guide

1. **Start with [`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean)** *(proof-free, pure commit-graph vocabulary).*
   - **§1 Commit Graphs & Forks** (`CommitGraph`, `IsFork`, `CausalChain`,
     `ForkCutsChainCleanly`): forks as downward-closed subgraphs, which cut
     causal chains into prefixes and storage fragments into contiguous slices.
   - **§2 Scheme Interface** (`Scheme`, `Authenticates`, `AuthenticatesAll`,
     `streamFrom`, `forkProofs`): one log per author and domain, written by
     successive writer sessions (`resume tracker seed`); stateless
     verification; receiver ingestion and compaction; keyless slicing and
     redaction; keyless reunification of storage slices.
   - **§3 Security & Correctness Laws** (`SecretsUnique`, `SatisfiesSpec`):
     unforgeability and domain separation, incremental signing, sessions that
     never split the log, compaction to a **single** proof, keyless slicing,
     redaction irreversibility, and — when no blinding secret blinds two
     commits — confidentiality of every excluded commit in every signed batch,
     on every branch of every author's log.
   - **§4 End-to-End Commit-Graph Forking** (`AuthenticatesGraph`,
     `ForkRedactionSafe`): forking with `forkProofs` authenticates exactly the
     forked history, locks every surviving proof against reunification, and
     leaks no discarded commit's blinding secret even to a recipient holding
     **all** the forked proofs at once.

2. **Check the Refinement Bridge in [`TwinPeaks/Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean).**
   Instantiates `twinPeaksScheme : Spec.Scheme` and proves:
   - `forkCutsChainCleanly_holds : G.ForkCutsChainCleanly`
   - `twinPeaks_satisfies_spec : Spec.SatisfiesSpec (twinPeaksScheme ops) ...`
   - `satisfiesSpec_implies_forkRedactionSafe` & `twinPeaks_forkRedactionSafe`

   The assumptions are lawful signatures, collision-resistant hashes plus
   EUF-CMA (`SoundCrypto`), a symbolic GGM tree, and `HonestSalts`: honest
   writers salt each position from the fresh root of the session that signed it.

3. *(Optional)* **Inspect Concrete Examples in [`TwinPeaks/Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean)**:
   compile-time `#guard` checks of two sessions extending one log, compaction
   to one proof, a redacted fork, reunited storage slices, and the left fold.

## Building & Verifying

With `elan` (uses `lean-toolchain` `v4.35.0`):

```sh
cd lean && lake build
```

With Nix:

```sh
nix shell nixpkgs#lean4 -c lake --dir lean build
```

The model uses only Lean 4's core standard library (no external dependencies)
and contains **zero `sorry`s and zero custom axioms**.

## Module Index

| Module | Role |
| --- | --- |
| [`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean) | Proof-free commit-graph problem & specification (`CommitGraph`, `Scheme`, `SecretsUnique`, `SatisfiesSpec`, `AuthenticatesGraph`, `ForkRedactionSafe`) |
| [`Impl/Blocks.lean`](TwinPeaks/Impl/Blocks.lean) | Dyadic intervals (`Peak`), greedy minimal aligned covers (`cover`, `peaks`), `peaks_length_le_log2`, `peaks_pow2_length` |
| [`Impl/GGM.lean`](TwinPeaks/Impl/GGM.lean) | GGM binary seed tree (`deriveSubseed`, `streamBlockSalts`, `deriveSubseed_trans`) and symbolic PRF confidentiality (`SymSeed`, `redacted_salt_not_derivable`) |
| [`Impl/Merkle.lean`](TwinPeaks/Impl/Merkle.lean) | `DyadicTree`, single-pass `pushAndMerge` stack machine, `tilingEval_sound_against_tree`, `tilingEval_of_subtrees` |
| [`Impl/Proof.lean`](TwinPeaks/Impl/Proof.lean) | `PeakOpening` (explicit runs), bagging with a left fold (`bagFrom`, `bagFrom_suffix`), `LogProof`, stateless `verifyLogDetail`, collision-resistant + EUF-CMA `verifyLog_sound`, leaf-by-leaf completeness `verifyLog_unit` |
| [`Impl/Slicing.lean`](TwinPeaks/Impl/Slicing.lean) | `O(|entries| + |hashes|)` keyless `sliceLog` that keeps every block and so the root; leading empty peaks fold into `left` (`sliceLog_verifies`, `sliceLog_none`) |
| [`Impl/Revealed.lean`](TwinPeaks/Impl/Revealed.lean) | Crypto-free facts about verified proofs: ordered positions (`verifyLog_ordered`), seeds derive only revealed salts (`verifyLog_seeds`), compact proofs reveal every leaf (`verifyLog_compact`) |
| [`Impl/Confidential.lean`](TwinPeaks/Impl/Confidential.lean) | Session salts (`leafSalt`, `HonestSalts`) and cross-fork confidentiality `verifyLog_confidential` |
| [`Impl/Reunite.lean`](TwinPeaks/Impl/Reunite.lean) | Keyless `reuniteLog` of storage slices and `reuniteLog_split` |
| [`Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean) | Writer (`LogWriter`, `writerSign`), tracker (`LogTracker`, `trackerIngest`), `twinPeaksScheme`, and end-to-end proofs of `ForkCutsChainCleanly`, `SatisfiesSpec`, and `ForkRedactionSafe` |
| [`Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean) | Compile-time `#guard` checks through `Spec.Scheme` |
