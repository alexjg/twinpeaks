# Lean 4 Model of Twin Peaks Signatures

Standalone, zero-dependency Lean 4 formalization of the
[Twin Peaks Signatures specification](../design/spec.md), split into two
distinct layers:

1. **Specification ([`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean)) — Start Here.**
   Pure, proof-free specification (~360 lines) with **zero tactics, zero proofs,
   and zero Merkle-tree or GGM internals**. A reader familiar with basic Lean 4
   and the problem of authenticating commits on a causal DAG can read this file
   standalone to understand:
   - the commit-DAG and author-sequence invariants (`CausalOrder`,
     `AncestorClosed`, `ValidSequence`, `CausalSpec`),
   - the opaque abstract interface any equivalent scheme provides
     (`AuthScheme`), and
   - the 7 required security and correctness properties (`SatisfiesSpec`):
     unforgeability & domain separation, incremental signing completeness,
     keyless subsetting/fork-redaction completeness, redaction locking,
     redaction confidentiality (zero leakage of excluded secrets), keyless
     boundary-slice reunification, and non-blocking receiver fallback safety.

2. **Implementation & Proofs ([`TwinPeaks/Impl/`](TwinPeaks/Impl/)).**
   The concrete Twin Peaks construction (dyadic Merkle peaks + GGM salt trees +
   run-interval slicing + incremental writer/tracker protocol) and the
   refinement proof ([`TwinPeaks/Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean))
   instantiating `TwinPeaks.Spec.AuthScheme` and discharging both
   `TwinPeaks.Spec.CausalSpec` and `TwinPeaks.Spec.SatisfiesSpec`.

## Building

With Nix:

```sh
nix shell nixpkgs#lean4 -c lake --dir lean build
```

With `elan` (uses `lean-toolchain` `v4.35.0`):

```sh
cd lean && lake build
```

The entire model uses only Lean 4's standard core library (no external package
downloads), compiles in a few seconds, and contains **zero `sorry`s and zero
custom axioms**.

## Module and theorem index

### Layer 1 — Proof-Free Abstract Specification

| Module | Contents |
| --- | --- |
| [`TwinPeaks/Spec.lean`](TwinPeaks/Spec.lean) | `CausalOrder`, `AncestorClosed`, `SequenceEntry`, `ValidSequence`, `CausalSpec`, `AdmissionOutcome`, `HonestBatch`, `AuthScheme`, `SatisfiesSpec` (all 7 properties; zero proofs, zero Merkle/GGM internals) |

### Layer 2 — Concrete Twin Peaks Construction & Refinement Proofs

| Module | Spec sections | Key definitions & proved theorems |
| --- | --- | --- |
| [`Impl/Refinement.lean`](TwinPeaks/Impl/Refinement.lean) | All | `twinPeaksScheme : Spec.AuthScheme`, `twinPeaks_causalSpec : Spec.CausalSpec`, `twinPeaks_satisfies_spec : Spec.SatisfiesSpec` (end-to-end refinement discharging all 7 spec properties) |
| [`Impl/Blocks.lean`](TwinPeaks/Impl/Blocks.lean) | §1, §3.2 | `Peak`, `cover`, `peaks`, `cover_validTiling`, `cover_aligned_block`, `validTiling_split_pow2`, `cover_block_maximal`, `cover_nested_subblock`, `peaks_decreasing`, `validTiling_decreasing_unique` |
| [`Impl/GGM.lean`](TwinPeaks/Impl/GGM.lean) | §3.2, §5, §9.2 | `deriveSubseed`, `streamBlockSalts`, `deriveSubseed_trans`, `SymSeed`, `redacted_salt_not_derivable` (symbolic redaction confidentiality) |
| [`Impl/Merkle.lean`](TwinPeaks/Impl/Merkle.lean) | §3.3, §5, §8.1, §10 | `DyadicTree`, `EvalTree`, `pushAndMerge`, `pushAndMerge_preserves_strict` (`<= height + 1` stack bound), `feedBlocks_decomp_nil`, `tilingEval_sound_against_tree`, `slicing_records_maximal_subblock`, `tilingEval_of_subtrees` |
| [`Impl/Proof.lean`](TwinPeaks/Impl/Proof.lean) | §2, §4.1–4.2, §5, §8.2, §9.1 | `PeakProof`, domain-separated `verifyProof` / `verifyProofDetail`, `verifyProof_sound`, `fullPeakProof_verifies`, `reunitePeak_verifies` |
| [`Impl/Slicing.lean`](TwinPeaks/Impl/Slicing.lean) | §8.1 | `O(|entries| + |hashes| + height)` run-interval `sliceProof`, `coalesceSegments_spec`, `sliceProof_redact_wideSeeds_false`, `step3_lookup_always_succeeds`, `deriveSeedFromCover_always_succeeds`, `sliceProof_verifies` |
| [`Impl/Protocol.lean`](TwinPeaks/Impl/Protocol.lean) | §3.1, §6.1–6.2, §7.1–7.2, §8.3 | `s2_anc_closed_prefix`, `s2_fragment_own_leaves_convex`, `appendWriterStep_preserves_valid`, `writerPushLeaf_verifies`, `convertLooseToFallback_verifies`, `admitStepModel_sound` |
| [`Impl/Examples.lean`](TwinPeaks/Impl/Examples.lean) | §8.1, §11 | Compile-time `#guard` checks of incremental two-tab adoption, cross-domain rejection, peak `(3, 0)` collapse, branch-`B` fork, nested fork, prefix fork, boundary slice, §7.2 gap fallback, and height-62 sparse proof run-interval slicing |
