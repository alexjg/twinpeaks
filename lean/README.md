# Lean 4 Model of Twin Peaks Signatures

Standalone, zero-dependency Lean 4 formalization of
[Twin Peaks Signatures](../design/spec.md), organized so you only need to read
**one short, proof-free file** (`TwinPeaks/Spec.lean`) to understand what is
being guaranteed, while Lean checks all proofs behind the scenes.

## Reading Guide

1. **Start with [`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean)** *(proof-free, pure commit-graph vocabulary).*
   Requires only basic Lean 4 and familiarity with causal commit graphs (DAGs):
   - **§1 Commit Graphs & Forks** (`CommitGraph`, `IsFork`, `CausalChain`,
     `ForkCutsChainCleanly`) — forks as downward-closed subgraphs, and why forks
     cut causal chains into single prefixes (`take k`) and storage fragments into
     single slices (`(drop start).take len`).
   - **§2 Scheme Interface** (`Scheme`, `Authenticates`, `AuthenticatesAll`,
     `streamSession`, `forkProofs`) — incremental writer sessions, stateless
     verification (`verify : Domain → Proof → Option (Author × List Commit)`),
     receiver ingestion & compaction, keyless commit-predicate `slice` /
     redaction, and keyless `reunite` of split storage fragments. Internal
     representation invariants are carried inside dependent types in `Impl/`
     rather than cluttering `Spec.lean`.
   - **§3 Security & Correctness Laws** (`SatisfiesSpec`) — unforgeability &
     domain separation, incremental signing, in-order streaming & non-blocking
     out-of-order ingestion, keyless `O(log N)` compaction (and `1` proof at
     `N = 2^h`), keyless subset slicing, redaction irreversibility &
     blinding-secret confidentiality, and boundary-split reunification.
   - **§4 End-to-End Commit-Graph Forking** (`AuthenticatesGraph`,
     `ForkRedactionSafe`) — keylessly forking an authenticated commit graph
     with `forkProofs` authenticates `history.filter inFork`, locks every
     surviving proof against reunification, and leaks zero blinding secrets for
     discarded commits.

2. **Check the Refinement Bridge in [`TwinPeaks/Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean).**
   Instantiates `twinPeaksScheme : Spec.Scheme` and proves:
   - `forkCutsChainCleanly_holds : G.ForkCutsChainCleanly`
   - `twinPeaks_satisfies_spec : Spec.SatisfiesSpec (twinPeaksScheme ops) ...`
   - `satisfiesSpec_implies_forkRedactionSafe` & `twinPeaks_forkRedactionSafe`

3. *(Optional)* **Inspect Concrete Examples in [`TwinPeaks/Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean)**
   for compile-time `#guard` tests exercising both `Spec.Scheme` end-to-end and
   low-level multi-tab adoption and height-62 sparse slicing.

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
| [`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean) | Proof-free commit-graph problem & specification (`CommitGraph`, `Scheme`, `SatisfiesSpec`, `AuthenticatesGraph`, `ForkRedactionSafe`) |
| [`Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean) | Dependent refinement wrappers (`ValidWriter`, `ValidTracker`), `twinPeaksScheme`, and end-to-end proofs of `ForkCutsChainCleanly`, `SatisfiesSpec`, and `ForkRedactionSafe` |
| [`Impl/Blocks.lean`](TwinPeaks/Impl/Blocks.lean) | Dyadic intervals (`Peak`), greedy minimal aligned covers (`cover`, `peaks`), `peaks_length_le_log2`, `peaks_pow2_length` |
| [`Impl/GGM.lean`](TwinPeaks/Impl/GGM.lean) | GGM binary seed tree (`deriveSubseed`, `streamBlockSalts`, `deriveSubseed_trans`) and symbolic PRF confidentiality (`SymSeed`, `redacted_salt_not_derivable`) |
| [`Impl/Merkle.lean`](TwinPeaks/Impl/Merkle.lean) | `DyadicTree`, single-pass `pushAndMerge` stack machine, `<= height + 1` stack bound, `tilingEval_sound_against_tree`, `tilingEval_of_subtrees` |
| [`Impl/Proof.lean`](TwinPeaks/Impl/Proof.lean) | `PeakProof`, domain-separated stateless `verifyProofDetail`, EUF-CMA + collision-resistant `verifyProof_sound`, `mkFullPeakProof_verifies_of_sig` |
| [`Impl/Slicing.lean`](TwinPeaks/Impl/Slicing.lean) | `O(|entries| + |hashes| + height)` run-interval `sliceProof`, nested seed/hash cover totality, `sliceProof_verifies` |
| [`Impl/Protocol.lean`](TwinPeaks/Impl/Protocol.lean) | Multi-writer adoption sequences (`ValidSequence`, `s2_anc_closed_prefix`, `s2_fragment_own_leaves_convex`), incremental `WriterState`, and multi-leaf `admitStepModel_sound` |
| [`Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean) | Compile-time `#guard` tests of `Spec.Scheme` (`streamSession`, `compact`, `slice` + `reunite`, `forkProofs`), two-tab adoption, fallback, and height-62 sparse slicing |
