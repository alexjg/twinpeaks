# Lean 4 Model of Twin Peaks Signatures

Standalone, zero-dependency Lean 4 formalization of the
[Twin Peaks Signatures specification](../design/spec.md).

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

| Module | Spec sections | Key definitions & proved theorems |
| --- | --- | --- |
| [`Blocks.lean`](TwinPeaks/Blocks.lean) | §1, §3.2 | `Peak`, `cover`, `peaks`, `cover_validTiling`, `cover_aligned_block`, `validTiling_split_pow2`, `cover_block_maximal`, `cover_nested_subblock`, `peaks_decreasing`, `validTiling_decreasing_unique` |
| [`GGM.lean`](TwinPeaks/GGM.lean) | §3.2, §5, §9.2 | `deriveSubseed`, `streamBlockSalts`, `deriveSubseed_trans` (wide-seed vs. sliced-seed equivalence), `SymSeed`, `redacted_salt_not_derivable` (symbolic redaction confidentiality) |
| [`Merkle.lean`](TwinPeaks/Merkle.lean) | §3.3, §5, §8.1, §10 | `DyadicTree`, `EvalTree`, `pushAndMerge`, `pushAndMerge_preserves_strict` (`<= height + 1` stack bound), `feedBlocks_decomp_nil`, `tilingEval_sound_against_tree`, `slicing_records_maximal_subblock`, `tilingEval_of_subtrees` |
| [`Proof.lean`](TwinPeaks/Proof.lean) | §2, §4.1–4.2, §5, §8.2, §9.1 | `PeakProof`, domain-separated `verifyProof` / `verifyProofDetail`, `verifyProof_sound` (EUF-CMA + collision-resistant + cross-domain unforgeability), `fullPeakProof_verifies`, `reunitePeak_verifies` (keyless boundary-slice reunification) |
| [`Slicing.lean`](TwinPeaks/Slicing.lean) | §8.1 | `O(|entries| + |hashes| + height)` run-interval `sliceProof`, `coalesceSegments_spec`, `sliceProof_redact_wideSeeds_false`, `step3_lookup_always_succeeds`, `deriveSeedFromCover_always_succeeds`, `sliceProof_verifies` (end-to-end slicing completeness) |
| [`Protocol.lean`](TwinPeaks/Protocol.lean) | §3.1, §6.1–6.2, §7.1–7.2, §8.3 | `ValidSequence` (`S1`–`S3`), `s2_anc_closed_prefix`, `s2_fragment_own_leaves_convex`, `appendWriterStep_preserves_valid`, `writerPushLeaf_verifies` (incremental writer completeness), `convertLooseToFallback_verifies`, `admitStepModel_sound` (non-blocking fallback safety + `.advanced` `SeqHistoryInv` preservation) |
| [`Examples.lean`](TwinPeaks/Examples.lean) | §8.1, §11 | Compile-time `#guard` checks of incremental two-tab adoption, cross-domain rejection, peak `(3, 0)` collapse, branch-`B` fork, nested fork, prefix fork, boundary slice, §7.2 gap fallback, and height-62 sparse proof run-interval slicing |
