# What is verified, and how to check it

Twin Peaks has three layers of assurance. They cover different things, and
none of them covers everything.

| Layer | What it is about | Tool |
| --- | --- | --- |
| **Lean model** | The *design*: does the scheme, as a mathematical object, have the security and correctness properties claimed? | Lean 4 |
| **Verus proofs** | The *Rust code*: is it free of panics and overflow, and does the verifier compute exactly what the specification says? | Verus |
| **Tests** | End-to-end behaviour of the compiled crate, including the parts neither prover reaches. | `cargo test` |

The two provers are **not mechanically linked**. The Lean model is a separate
re-statement of the protocol in [`design/spec.md`](design/spec.md); nothing
proves that the Rust code implements the Lean model. The link between them is
that both are written against the same specification, and a human has to
check that correspondence.

## 1. The Lean model

**Read this file:** [`lean/TwinPeaks/Spec.lean`](lean/TwinPeaks/Spec.lean). It
contains no proofs and no tree internals, only the statement of what a scheme
must do (`SatisfiesSpec`). Everything else under `lean/` exists to prove that
the Twin Peaks construction meets it.

### What is proved

The headline theorems are in
[`lean/TwinPeaks/Impl/Refinement.lean`](lean/TwinPeaks/Impl/Refinement.lean):

| Theorem | Statement |
| --- | --- |
| `twinPeaks_satisfies_spec` | The construction satisfies every law of `SatisfiesSpec` (below). |
| `twinPeaks_forkRedactionSafe` | Forking an authenticated commit graph with no signing key authenticates exactly the kept commits and exposes no blinding secret of a discarded commit. |
| `forkCutsChainCleanly_holds` | In any commit graph, a fork cuts a causal chain at a single prefix, and the difference of two forks cuts it at one contiguous slice. |

The laws of `SatisfiesSpec`:

| Law | Meaning |
| --- | --- |
| `unforgeable` | A proof that verifies under a domain authenticates a non-empty sublist of something that author really signed in that domain. |
| `sign_complete` | Signing a commit appends it to the session and yields a proof that verifies for it. |
| `in_order_compacts`, `ingest_nonblocking` | In-order proofs always fold into a tracker; any other verified single-commit proof yields a standalone redacted proof instead of blocking. |
| `compact_single` | A tracker with any non-zero number of commits exports one zero-hash proof for all of them. |
| `slice_empty`, `slice_complete` | Slicing returns a verifying proof for exactly the kept commits, or nothing if none are kept. |
| `slice_redact_marks_redacted`, `redaction_preserved`, `redacted_cannot_reunite` | Redaction is permanent. |
| `redaction_confidential` | The blinding secret of an excluded commit cannot be derived from a redacted proof's exposed secrets. |
| `boundary_split_reunites` | Two non-redacting slices of a compact proof reunite into a compact proof for all the commits. |
| `redaction_hides_count` | Two sessions whose lengths need the same tree height, redacted to the same kept positions, give proofs of identical shape (height, runs, seed and hash counts). And every hidden hash of a redacted proof covers at least one position whose secret cannot be derived from the proof: an excised commit's salt, or the pad. |

### What is assumed

The proofs use no `sorry` and no axioms of their own. Cryptographic security
enters as explicit hypotheses on the theorems:

- **`CollisionResistant`** treats each hash as *injective* and the leaf, node
  and padding hashes as never colliding with each other. This is the usual
  idealisation of collision resistance and domain separation; real hash
  functions are not injective.
- **`EufCma`** says a signature that verifies was produced for a tree in the
  log of honestly signed trees.
- **`LawfulCrypto`** says honest signatures verify.
- **`honestSeed`** says honest writers derive every leaf salt from one root
  seed through the GGM tree, and the pad from the same root seed.
- **`padSeparated`** says the pad is not a GGM seed or a descendant of one. It
  stands for the pad being derived under its own key (`K_PAD`).

### Limits

- **Secrecy is symbolic.** Seeds are terms (`SymSeed`), and "cannot be
  derived" means not reachable by the derivation rules. There are no
  probabilities, so nothing here is an indistinguishability or
  computational-security proof. In particular `redaction_hides_count` shows
  that the leaf count influences only values built from secrets the holder
  cannot derive; it does not show that those values are indistinguishable.
- **Count hiding covers honest sessions.** The shape half of
  `redaction_hides_count` is about proofs compacted from a tracker, which use
  the minimal tree height.
- **Erasure is modelled, not enforced.** `redaction_confidential` is about what
  a redacted proof contains. It says nothing about a party that kept an
  unredacted copy.
- **It is a model.** Byte layouts, the concrete BLAKE3 keys, and Ed25519
  strictness rules are abstracted away.

### How to check it

```sh
cd lean && lake build          # toolchain pinned in lean/lean-toolchain (v4.35.0)
# or: nix shell nixpkgs#lean4 -c lake --dir lean build
```

Success is a build with no errors. To confirm for yourself that nothing is
assumed silently:

```sh
grep -rn 'sorry\|^axiom' lean/TwinPeaks       # expect only prose mentions
```

and add `#print axioms TwinPeaks.Impl.twinPeaks_satisfies_spec` at the end of
`Refinement.lean`; Lean then lists every axiom the proof depends on. The
expected answer is Lean's three standard ones: `propext`, `Classical.choice`
and `Quot.sound`.

## 2. The Verus proofs

Verus checks the same `src/` files that Cargo compiles
([`verification/main.rs`](verification/main.rs) mounts them). Code inside a
`verus! { ... }` block is verified; `requires` clauses are preconditions and
`ensures` clauses are what is proved.

### What is proved

**For all code inside `verus!` blocks:** no arithmetic overflow, no
out-of-bounds indexing, no panics, and every loop terminates, *provided the
function's preconditions hold*.

**Functional properties:**

| Code | Proved |
| --- | --- |
| `verify_proof` | If it returns `Ok(vp)`, the mathematical specification `spec_verify_proof` in [`src/spec.rs`](src/spec.rs) also accepts the proof and yields the same root. `spec.rs` is the formal transcription of §5 of the specification. |
| `reunite_peak` | If it returns `Ok`, the result is a zero-hash `Prefix` proof over the supplied entries that `spec_verify_proof` accepts. |
| `convert_loose_to_fallback` | The output is exactly the input with the step seed replaced by the derived leaf salt. |
| `domain` hash functions | Each hashes exactly the byte layout given in §2.2. |
| `block`, `ggm`, `merkle` | Covers, seed derivation, salt streaming and the Merkle stack each compute their specification function. |

**Structural properties only:**

| Code | Proved | Not proved |
| --- | --- | --- |
| `slice_proof` | Output keeps author, sequence, height and signature; has the right seed mode, `unwritten` and pad for `redact`; has at least one entry; its runs are positive and sum to the leaf count. | That the output verifies, or that it contains no seed for an excised leaf. |
| `Writer` | State invariant is preserved; a failed `complete_step` leaves the writer unchanged. | That the emitted proof verifies. |
| `SequenceTracker` | State invariant is preserved; a fallback leaves the tracker unchanged; a snapshot's pad is present exactly when it has padding. | That a snapshot yields a verifying proof, or that the tracked root is the root of the tracked digests. |

### What is not checked by Verus

- **Preconditions at the public boundary.** Verus checks callers that are
  themselves verified. Ordinary Rust callers are not checked: a function
  documented with "Preconditions" may panic or return a meaningless value if
  they are violated.
- **Code outside `verus!` blocks:** `ProofVerifier` (a separately written,
  resumable copy of the verifier), `verify_proof_with`, `slice_proof_with`,
  `Writer::step`, `select_greedy_cover`, `Domain::from_context`,
  `RootSeed::random`, and the `Drop`, `Debug`, `Display` and `From` impls.
- **That `verify_proof` accepts every proof the specification accepts.** Only
  the direction above is proved.
- **Any cryptographic security property.** In Verus the hash is an
  uninterpreted function; unforgeability and hiding are the Lean model's job.

### What is trusted

Three files under [`src/trusted/`](src/trusted/) wrap the external
libraries. Their contracts are assumed, not proved:

| Contract | Assumption |
| --- | --- |
| `BLAKE3-KEYED-1` | `blake3::keyed_hash` is a deterministic function of key and message. |
| `ED25519-TYPE-1`, `ED25519-KEY-1`, `ED25519-VERIFY-1` | `ed25519-dalek` key parsing and `verify_strict` are deterministic functions of their input bytes. |
| `ZEROIZE-1` | `zeroize` sets the buffer to zero. |

These files are pinned by SHA-256 in
[`verification/trusted.json`](verification/trusted.json).
[`verification/check_trusted.py`](verification/check_trusted.py) fails if any
of them changes, or if any other file under `src/` or `verification/` uses a
Verus escape hatch (`assume`, `admit`, `external_body`, `axiom`, and similar).
Verus, its SMT solver and the Rust compiler are trusted as usual.

The verification build links exact versions of the three libraries, pinned in
[`verification/deps/Cargo.toml`](verification/deps/Cargo.toml). These pins are
separate from the crate's own `Cargo.lock`.

### How to check it

Requirements: Verus `0.2026.11.02.8bf68ee` (on `PATH`, or set `VERUS_BIN`), a
`rustup` toolchain `1.99.1`, and `python3`.

```sh
bash verification/verify.sh
```

The script runs the trust audit, then Verus twice: once over the dependency-free
core (`types`, `block`) with `--no-cheating`, and once over the whole crate.
The second run cannot use `--no-cheating` because of the three trusted files;
the audit script stands in for it. Expected output ends with:

```text
twinpeaks trust audit OK (5 contracts pinned)
verification results:: 69 verified, 0 errors
verification results:: 265 verified, 0 errors
```

The counts change as code changes; what matters is `0 errors` on both lines.

To see what a given function guarantees, read its `ensures` clause in the
source. Rustdoc does not show these clauses.

## 3. Tests

```sh
cargo test
cargo check --no-default-features
```

The tests are the only assurance for the following:

- `ProofVerifier` agreeing with `verify_proof`.
- Sliced, redacted, reunited and writer-emitted proofs actually verifying in
  the Rust implementation (`tests/protocol.rs` and the doctests).
- The fixed BLAKE3 key constants matching their `derive_key` definitions
  (`precomputed_domain_keys_match_blake3_derive_key`).
- A redacted fork containing no recognisable padding hash
  (`redacted_fork_hides_padding_and_leaf_count`).

There are no known-answer test vectors yet, so nothing pins the byte-level
output across implementations.

## 4. Summary: which claim rests on what

| Claim | Lean model | Verus | Tests |
| --- | :---: | :---: | :---: |
| A verifying proof was really signed by its author (unforgeability) | proved, under the assumptions above | — | tamper tests |
| The Rust verifier accepts only what the specification accepts | — | proved | yes |
| The Rust code does not panic or overflow | — | proved, inside `verus!` and given preconditions | — |
| Slicing yields a proof that verifies | proved for the model | structure only | yes |
| A redacted proof exposes no secret of a discarded commit | proved, symbolically | — | — |
| A redacted proof hides the pre-fork leaf count | proved, symbolically, for honest sessions | — | one regression test |
| Trackers compact any prefix to one proof | proved for the model | invariants only | yes |
| Budgeted verification matches one-shot verification | — | — | yes |
