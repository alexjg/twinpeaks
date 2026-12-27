# What is verified, and how to check it

Twin Peaks has three layers of assurance. They cover different things, and
none of them covers everything.

| Layer        | What it is about                                                                                                       | Tool         |
|--------------|------------------------------------------------------------------------------------------------------------------------|--------------|
| Lean model   | The *design*: does the scheme, as a mathematical object, have the security and correctness properties claimed?         | Lean 4       |
| Verus proofs | The *Rust code*: is it free of panics and overflow, and does the verifier compute exactly what the specification says? | Verus        |
| Tests        | End-to-end behaviour of the compiled crate, including the parts neither prover reaches.                                | `cargo test` |

The two provers meet at the verifier. Verus proves the Rust `verify_proof`
against the specification `spec_verify_proof`. Lean proves the security
theorems about its own verifier, `verifyProofDetail`. Lean also proves that
`verifyProofDetail` equals a copy of `spec_verify_proof` written in Lean.
What a human checks is that the copy is faithful:
[`verification/TRANSCRIPTION.md`](verification/TRANSCRIPTION.md) shows each
Verus definition above its Lean copy, and a script keeps it current and
complete. [`verification/CORRESPONDENCE.md`](verification/CORRESPONDENCE.md)
states the theorems and what they leave out.

The other operations (slicing, redaction, writer, tracker) are not linked
between the provers. Verus proves them correct on the Rust code directly.
[`verification/CLAIMS.md`](verification/CLAIMS.md) gives the chain of
evidence for each claim.

## 1. The Lean model

Start with [`lean/TwinPeaks/Spec.lean`](lean/TwinPeaks/Spec.lean). It
contains no proofs and no tree internals, only the statement of what a scheme
must do (`SatisfiesSpec`, in two parts: `SatisfiesAuthSpec` for authenticity
and correctness, `SatisfiesSecrecySpec` for secrecy). Everything else under
`lean/` exists to prove that the Twin Peaks construction meets it.

### What is proved

The headline theorems are in
[`lean/TwinPeaks/Impl/Refinement.lean`](lean/TwinPeaks/Impl/Refinement.lean).
The construction `twinPeaksScheme ops` is defined for an arbitrary
`ops : CryptoOps ...`, with any seed type.

| Theorem                       | Statement                                                                                                                                                       | Holds for                                                                              |
|-------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------|
| `twinPeaks_satisfies_auth`    | The construction satisfies every law of `SatisfiesAuthSpec` (below).                                                                                            | any seed type, under `LawfulCrypto` and `SoundCrypto` (`CollisionResistant`, `EufCma`) |
| `twinPeaks_forkAuthenticated` | Forking an authenticated commit graph with no signing key authenticates exactly the kept commits, and every surviving proof is redacted and cannot be reunited. | any seed type, no cryptographic assumption                                             |
| `twinPeaks_satisfies_secrecy` | The construction satisfies every law of `SatisfiesSecrecySpec` (below).                                                                                         | symbolic seeds, under `SoundCrypto` and `SymbolicSeeds`                                |
| `twinPeaks_satisfies_spec`    | Both of the above together: every law of `SatisfiesSpec`.                                                                                                       | symbolic seeds, under all the assumptions below                                        |
| `twinPeaks_forkRedactionSafe` | `twinPeaks_forkAuthenticated`, and the fork exposes no blinding secret of a discarded commit.                                                                   | symbolic seeds, under all the assumptions below                                        |
| `forkCutsChainCleanly_holds`  | In any commit graph, a fork cuts a causal chain at a single prefix, and the difference of two forks cuts it at one contiguous slice.                            | any commit graph                                                                       |

The laws of `SatisfiesAuthSpec` are proved for any seed type, and each is also
a separate theorem (`twinPeaks_unforgeable`, `twinPeaks_sign_complete`, ...)
with only the hypotheses its proof uses:

| Law                                                                             | Meaning                                                                                                                                                                                                                                                                                           | Assumptions used               |
|---------------------------------------------------------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|--------------------------------|
| `unforgeable`                                                                   | A proof that verifies under a domain authenticates a non-empty sublist of something that author really signed in that domain.                                                                                                                                                                     | `CollisionResistant`, `EufCma` |
| `sign_complete`                                                                 | Signing a commit appends it to the session and yields a proof that verifies for it.                                                                                                                                                                                                               | `LawfulCrypto`                 |
| `in_order_compacts`                                                             | In-order proofs always fold into a tracker.                                                                                                                                                                                                                                                       | `LawfulCrypto`                 |
| `ingest_nonblocking`                                                            | Any verified single-commit proof that does not fold yields a standalone redacted proof instead of blocking.                                                                                                                                                                                       | none                           |
| `compact_single`                                                                | A tracker with any non-zero number of commits exports one zero-hash, non-redacted, splittable proof for all of them.                                                                                                                                                                              | none                           |
| `slice_empty`, `slice_complete`                                                 | Slicing returns a verifying proof for exactly the kept commits, or nothing if none are kept. Without redaction this is promised only for a splittable proof (`isSplittable`: one that carries prefix seeds, as `slice_proof` requires); on any other proof a non-redacting slice returns nothing. | none                           |
| `slice_redact_marks_redacted`, `redaction_preserved`, `redacted_cannot_reunite` | Redaction is permanent.                                                                                                                                                                                                                                                                           | none                           |
| `boundary_split_reunites`                                                       | Two non-redacting slices of a compact proof reunite into a compact proof for all the commits.                                                                                                                                                                                                     | none                           |
| `redaction_hides_count_shape`                                                   | Two sessions whose lengths need the same tree height, redacted to the same kept positions, give proofs of identical shape (height, runs, seed and hash counts).                                                                                                                                   | none                           |
| `newWriter_empty`, `newTracker_empty`                                           | Fresh writers and trackers are empty.                                                                                                                                                                                                                                                             | none                           |

"None" means the law holds for every `ops`: it carries verification from
given proofs (or a tracker's verified state) to the results, and says nothing
about who signed what.

The laws of `SatisfiesSecrecySpec` are proved for symbolic seeds only:

| Law                            | Meaning                                                                                                                                                 |
|--------------------------------|---------------------------------------------------------------------------------------------------------------------------------------------------------|
| `redaction_confidential`       | The blinding secret of an excluded commit cannot be derived from a redacted proof's exposed secrets.                                                    |
| `redaction_hides_count_opaque` | Every hidden hash of a redacted proof covers at least one position whose secret cannot be derived from the proof: an excised commit's salt, or the pad. |
| `canDerive_mem`                | Exposed secrets are derivable (so the derivation relation is not vacuous).                                                                              |

`redaction_hides_count_shape` and `redaction_hides_count_opaque` together
are count hiding as one law; `SatisfiesSpec.redaction_hides_count` states that
conjunction and derives it from the two fields.

#### Cross-fork secrecy

Redaction confidentiality is about one proof. Cross-fork secrecy is about all
the proofs a fork hands out: a peer that holds every witness for the kept
branch `A`, from any number of sequences, cannot test a guess about the
contents of the other branch `B`. A witness is either redacted, or an
unredacted proof all of whose leaves are in `A`. This is not a law of
`SatisfiesSpec`. The theorems are in
[`lean/TwinPeaks/Impl/CrossFork.lean`](lean/TwinPeaks/Impl/CrossFork.lean):

| Theorem                                                            | Statement                                                                                                                                                             | Holds for                                                                                             |
|--------------------------------------------------------------------|-----------------------------------------------------------------------------------------------------------------------------------------------------------------------|-------------------------------------------------------------------------------------------------------|
| `crossFork_salt_not_derivable`                                     | The seeds and pads of all the witnesses together derive no salt of a leaf outside `A`.                                                                                | symbolic seeds, any other primitives, under `SoundCrypto` and the assumptions on honest writers below |
| `crossFork_secrecy`                                                | Every equality test the peer can compute from the witnesses has the same outcome when the contents of every leaf outside `A` are relabelled by an injective function. | symbolic seeds, hashes and signatures (`msgOps`), under the assumptions on honest writers below       |
| `crossFork_relabelled_world`, `crossFork_worlds_indistinguishable` | The relabelled view is what the same witnesses look like in a world where `B` holds the relabelled contents, and the two worlds pass the same equality tests.         | as `crossFork_secrecy`                                                                                |
| `CrossForkExample.crossFork_nonvacuous`                            | A concrete fork with a witness of each seed mode and a hidden `B` leaf satisfies the hypotheses.                                                                      | the example                                                                                           |

[`design/cross-fork-secrecy.md`](design/cross-fork-secrecy.md) builds on these
theorems to bound the advantage of a computational adversary in the
random-oracle model. That argument is written by hand. No prover checks it.

### What is assumed

The proofs use no `sorry` and no axioms of their own. Cryptographic security
enters as explicit hypotheses on the theorems:

- `CollisionResistant` treats each hash as *injective* (the leaf hash
  within one sequence ID) and the leaf, node and padding hashes as never
  colliding with each other. This is the usual idealisation of collision
  resistance and domain separation; real hash functions are not injective.
  Injectivity of the signing-message hash in the tree height is assumed only
  for heights `< 256`, the range of the message's one-octet height field
  (`sign_inj`).
- `EufCma` says a signature that verifies was produced for a tree in the
  log of honestly signed trees. Each `SignedTree` in the log has height
  `< 256` (`height_lt_256`). This is a well-formedness condition of the
  message encoding, not an assumption about honest writers: the signed
  message has one octet for the height, so no signed message has a larger
  one. A tree signed with height 64..255 is still covered; the verifier
  rejects heights `≥ 64`, and `sign_inj` separates that message from every
  message the verifier computes.
- `LawfulCrypto` says honest signatures verify.

`SoundCrypto` bundles `CollisionResistant` and `EufCma`. The secrecy laws use,
in addition, `SymbolicSeeds`:

- `honestSeed` says honest writers derive every leaf salt from one root
  seed through the GGM tree of the signed tree's sequence ID, and the pad from
  the same root seed.
- `padSeparated` says the pad is not a GGM seed or a descendant of one. It
  stands for the pad being derived under its own key (`K_PAD`).

The cross-fork secrecy theorems do not use `SymbolicSeeds`. They state their
assumptions on honest writers directly:

- Every salt of a tree is derived from the root seed of its sequence
  (`hhonest`), and so is its pad (`hpad`).
  `crossFork_salt_not_derivable` assumes only that no pad derives a salt
  (`hpadSep`).
- Trees of the same sequence agree on the commit at each index
  (`hconsistent`), because a sequence is append-only.
- Tree heights are at most 64 (`hheight`), so every leaf has its own salt. The
  verifier rejects heights `≥ 64`.
- An unredacted witness carries the seeds its writer derived
  (`VerbatimInside.seeds_honest`). Verification does not check this for a seed
  whose block reveals no leaf: `CrossForkExample.prefix_seed_unauthenticated`
  is a proof that verifies and carries a salt of `B`.
- A pad that a witness still carries is the pad of an honestly signed tree.

For `crossFork_secrecy` and the two-world theorems, `CollisionResistant` and
`EufCma` are not assumptions: they are proved for `msgOps`, where hashes are
free constructors and a signature verifies only if an honest writer made it.

How to read the authenticity results: no real hash function is injective, so
`CollisionResistant` holds of no concrete instance, including the one built
from the Rust crate's BLAKE3 functions. What the proofs establish is that,
for any instance, a proof that verifies but was not honestly signed yields
either two distinct inputs with the same hash (a collision) or a signature
that `EufCma` excludes (a forgery). There is no probability bound: nothing
here says how hard finding either is. The authenticity hypotheses ask for
no injectivity beyond the range of the real encodings: `sign_inj` is bounded
by the one-octet height field, and no hypothesis states injectivity of the
other primitives in their height, position or count arguments. (The symbolic
seed model used for secrecy treats derived seeds as free terms, which
distinguish all natural heights and positions; see section 5 of
[`verification/CORRESPONDENCE.md`](verification/CORRESPONDENCE.md)).

### Limits

- Secrecy is symbolic. Seeds are terms (`SymSeed`), and "cannot be
  derived" means not reachable by the derivation rules. There are no
  probabilities, so nothing here is a computational-security proof. The
  cross-fork theorems do prove two worlds indistinguishable, but only for the
  equality tests of the symbolic model. The two count-hiding laws show
  that the leaf count influences only values built from secrets the holder
  cannot derive; they do not show that those values are indistinguishable.
  The authenticity and correctness laws do not depend on this model: they
  hold for any seed type.
- Count hiding covers honest sessions. `redaction_hides_count_shape` is
  about proofs compacted from a tracker, which use the minimal tree height.
- Cross-fork secrecy covers contents, not shape. Both worlds have the same leaf
  counts, positions and heights, so these theorems do not extend count hiding
  to several proofs.
- Erasure is modelled, not enforced. `redaction_confidential` is about what
  a redacted proof contains. It says nothing about a party that kept an
  unredacted copy. The cross-fork theorems likewise cover only the witnesses
  the fork hands out.
- It is a model. Byte layouts, the concrete BLAKE3 keys, and Ed25519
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

and add `#print axioms TwinPeaks.Impl.twinPeaks_satisfies_spec` (or
`twinPeaks_satisfies_auth`, `twinPeaks_satisfies_secrecy`,
`twinPeaks_forkAuthenticated`, `twinPeaks_forkRedactionSafe`) at the end of
`Refinement.lean`, or
`#print axioms TwinPeaks.Impl.crossFork_worlds_indistinguishable` at the end of
`CrossFork.lean`; Lean then lists every axiom the proof depends on. The
expected answer is Lean's three standard ones: `propext`, `Classical.choice`
and `Quot.sound`.

## 2. The Verus proofs

Verus checks the same `src/` files that Cargo compiles
([`verification/main.rs`](verification/main.rs) mounts them). Code inside a
`verus! { ... }` block is verified; `requires` clauses are preconditions and
`ensures` clauses are what is proved.

### What is proved

For all code inside `verus!` blocks, Verus proves: no arithmetic overflow, no
out-of-bounds indexing, no panics, and every loop terminates, *provided the
function's preconditions hold*. No public function or method has a
precondition (see "Preconditions at the public boundary" below), so for the
public API this holds unconditionally.

The crate has two layers (the crate documentation describes them). The
high-level `Writer` and `Tracker` keep the leaf log, so their `full_proof()`
takes no entries, and the theorem that its result verifies has no hypothesis
on the caller (for `Writer`, beyond never completing a step prepared by
another writer with the same sequence ID, which needs a reused root seed). The
low-level `FrontierWriter` and `FrontierTracker` keep no digests: their
`full_proof(entries)` checks only the entry count, and the same theorem holds
only when the caller's entries resolve to the written or tracked digests in
order. The step, admission and advance theorems are stated on the low-level
types; the high-level methods call those methods and add to the log.
Verification,
slicing, redaction and reunification are shared by both layers.

The exact statement proved about each public function is its contract: its
signature with its `requires` and `ensures` clauses.
[`verification/CONTRACTS.md`](verification/CONTRACTS.md) lists every contract
with the function bodies removed. It is generated from the source, and
`verification/verify.sh` fails if it is out of date, so it cannot drift from
what Verus checks. The table below is only a guide to it: one or two
sentences per function, saying what the contract establishes. Where the two
differ, the contract is right.

"The specification accepts a proof" means `spec_verify_proof`
([`src/spec.rs`](src/spec.rs)) returns `Some(root)` for it. `spec.rs` is the
formal transcription of §5 of the specification.

| Code | What its contract establishes |
| --- | --- |
| `verify_proof` | It returns `Ok` exactly when every entry resolves and the specification accepts the proof. The token's root is the root the specification computes. |
| `Verified` | Only `verify_proof` can build a token, so every token holds a proof the specification accepts under the token's domain, with the token's root. |
| `slice_proof`, `redact_proof` | If the specification accepts the input, it accepts the output with the same root. The output reveals exactly the input's revealed leaves that `keep` accepted, at the same positions with the same entries. On an accepted input the call succeeds exactly when `keep` accepts at least one revealed leaf (and, for `slice_proof`, the input carries prefix seeds); each error is returned for exactly one cause. For `redact_proof`, every seed in the output is derived for a block whose leaves are all revealed. |
| `reunite_proof` | It returns `Ok` exactly when the source is a `Prefix` proof, there is one entry per leaf, the entries resolve, and the specification accepts the full-tree proof assembled from them. |
| `PeakProof::full_tree` | It returns `Ok` exactly when the counts of entries, seeds and pad fit the leaf count; the result has the minimal height. |
| `PeakProof::convert_loose_to_fallback` | It returns `None` exactly when the proof is not a loose proof. Otherwise the specification accepts the fallback whenever it accepts the input, with the same root. |
| `Writer`, `FrontierWriter`: `prepare_step`, `complete_step` | The message to sign is the specification's signing message for the new root. `complete_step` succeeds whenever the step is current and the key and signature are valid, and on any error leaves the writer unchanged. For a step prepared on this writer, the specification accepts the emitted loose proof, and the step satisfies exactly what a tracker's `admit_step` needs in order to advance. |
| `Writer::full_proof`, `FrontierWriter::full_proof` | The specification accepts the result with the writer's root. For `FrontierWriter` this needs the caller's entries to be the written digests in order; `Writer` keeps them itself. |
| `Tracker`, `FrontierTracker`: `admit_step`, `advance_from_proof` | A tracker advances only over digests that are leaves of the signed tree at their positions. An error or a fallback leaves it unchanged. It advances whenever the step is contiguous, its seeds agree with the stored ones, and the specification accepts the extension. Each fallback reason (`Gap`, `Stale`, `Mismatch`) is returned exactly when its condition holds, and the specification accepts the fallback proof with the loose proof's root. |
| `Tracker::full_proof`, `FrontierTracker::full_proof` | The specification accepts the result with the tracked root, over the tracked digests. |
| `Tracker::resume`, `Tracker::resume_with_leaves` | They succeed on every full-tree proof that `verify_proof` accepted with `IdentityResolver`, and the resumed tracker holds that proof's leaves, length and root. |
| Checked compositions (`src/verus_proofs/compose.rs`, verification build only) | Verified functions that call several public functions in sequence, so that Verus checks the contracts fit together. `step_then_admit`: a tracker that follows its writer advances on the writer's next step and still follows it afterwards. `catch_up`: a tracker that is behind advances from the writer's full proof. `full_proof_then_slice`: a writer's full proof, sliced or redacted, passes `verify_proof` with the writer's root. `full_proof_slice_reunite`: a slice of it reunites into the same full proof. `verify_admit_fallback`: a tracker's fallback passes `verify_proof`. `redact_two_same_shape`: two accepted proofs of the same height, redacted to the same positions, have the same layout. |
| `Domain` and the hash functions in `domain` (crate-private) | Each hashes exactly the byte layout given in §2.2. |
| `block`, `ggm`, `merkle` (crate-private) | Covers, seed derivation, salt streaming and the Merkle stack each compute their specification function. |

`FrontierWriter`, `PreparedStep`, `FrontierTracker` and `Verified` each carry
a Verus type invariant over their private fields, checked wherever a value is
built or changed. That is how a contract can speak about, for example, "the
tracked root" of any tracker a caller can hold.

Three hypotheses appear in these contracts that a reader should know about:

- **A step is completed on the writer that prepared it.** The step theorems
  assume this (`same_origin`). Verus treats the hash that makes the sequence
  ID as uninterpreted, so it cannot exclude a second writer with the same
  ID, which would need a reused root seed or a hash collision.
- **The low-level types take their entries from the caller.**
  `FrontierWriter::full_proof` and `FrontierTracker::full_proof` check only
  the number of entries. Their acceptance theorems assume the entries are
  the written or tracked digests in order.
- **A tracker's seeds agree with the proof's.** That a tracker advances is
  proved assuming seed agreement, or that both sets of seeds come from one
  root seed. Verus cannot derive this from acceptance alone, because the
  roots could agree for different seeds through a hash collision.

### What is not checked by Verus

- Preconditions at the public boundary. Verus checks `requires` clauses
  only for callers that are themselves verified; ordinary Rust callers are not
  checked. The public API is therefore built so that it has none: no public
  function or method has a `requires` clause. Invalid input is reported
  through `Result` or `Option` (`PeakProof::full_tree` returns an `Error`,
  `PeakProof::convert_loose_to_fallback` returns `None`), and the state
  invariants of `FrontierWriter`, `PreparedStep`, `FrontierTracker` and `Verified` are
  type invariants of types with private fields rather than preconditions. The
  modules with argument preconditions (`block`, `ggm`, `merkle`, and `domain`
  apart from `Domain`) are crate-private in the Cargo build, so they cannot be
  called from outside. The functions of `tracker::compose`, three of which have
  preconditions, exist only in the verification build.
- Code outside `verus!` blocks. The public functions concerned are listed,
  by the generator, under "Public functions with no contract" in
  [`verification/CONTRACTS.md`](verification/CONTRACTS.md): the closure forms
  and the `step` conveniences. Also outside are the `Drop`, `Debug`,
  `Display` and `From` impls, the derived `Clone` impls that exist only in
  the Cargo build (on `Tracker`, `FrontierTracker` and `TreeSnapshot`), and
  the unit tests (the `#[cfg(test)]` modules and `src/internal_tests.rs`,
  which Verus does not mount).
- For `slice_proof` and `redact_proof`: which structural error a malformed
  input (one that is not `spec_slice_well_formed`) gets. Each conjunct of
  `spec_slice_well_formed` is checked at runtime, so a malformed input is
  rejected, but that `Ok` implies well-formedness is not stated as a theorem;
  completeness and error exactness are proved only for well-formed inputs.
- Any cryptographic security property. In Verus the hash is an
  uninterpreted function; unforgeability and hiding are the Lean model's job.
- Running-time bounds. In particular, that `slice_proof` and `redact_proof`
  run in linear time rests on an argument (blocks are recorded in fold order
  and asked for left to right), not on a proof; a request out of that order
  would still be answered correctly, by a wrap-around search.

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

The script runs the trust audit, checks that `CORRESPONDENCE.md`,
`TRANSCRIPTION.md` and `CONTRACTS.md` match the source,
then runs Verus twice: once over the dependency-free
core (`types`, `block`) with `--no-cheating`, and once over the whole crate.
The second run cannot use `--no-cheating` because of the three trusted files;
the audit script stands in for it. Expected output ends with:

```text
twinpeaks trust audit OK (5 contracts pinned)
twinpeaks correspondence excerpts OK (7 excerpts current)
transcription listing OK: 31 definitions, closure complete
twinpeaks contracts file OK (CONTRACTS.md is current)
verification results:: 85 verified, 0 errors
verification results:: 593 verified, 0 errors
```

The counts change as code changes; what matters is `0 errors` on both lines.

To see what a given function guarantees, read its contract in
[`verification/CONTRACTS.md`](verification/CONTRACTS.md). Rustdoc does not
show these clauses.

## 3. Tests

```sh
cargo test
cargo check --no-default-features
```

There are two kinds of test. The integration tests under `tests/` use only
the public API (plus raw `blake3` and `ed25519-dalek`). The unit tests inside
`src/` (the `#[cfg(test)]` modules and `src/internal_tests.rs`) exercise the
crate-private modules: blocks, covers and `peaks(n)`, GGM derivation, salt streaming, the
Merkle stack, a height-62 sparse proof, the binding of seeds and leaf hashes
to the sequence ID, and the crate's hash functions against raw BLAKE3 over the
byte layouts of §2.2.

The tests are the only assurance for the following:

- The fixed BLAKE3 key constants matching their `derive_key` definitions
  (`precomputed_domain_keys_match_blake3_derive_key`, a unit test).
- The crate's hash and GGM functions computing the byte layouts of §2.2 with
  the real BLAKE3 (`hash_functions_match_raw_blake3_layouts`,
  `derive_subseed_matches_raw_blake3_derivation` and
  `pad_and_unwritten_hashes_match_message_layouts`, unit tests); Verus treats
  the hash as uninterpreted.
- A redacted fork containing no recognisable padding hash
  (`redacted_fork_hides_padding_and_leaf_count`).
- `slice_proof`, `redact_proof` and their closure forms failing with
  `UnresolvedEntry` when the resolver cannot resolve a revealed entry of a
  malformed input, and the closure forms on any input
  (`unresolved_entries_are_rejected`). For a well-formed input (and, for
  `slice_proof`, one that carries prefix seeds) Verus proves that
  `slice_proof` and `redact_proof` return exactly this error then; for
  `verify_proof` and `reunite_proof` it proves that such a proof is never
  accepted.

`tests/vectors.rs` also pins the byte-level output: it rebuilds one fixed
sequence and compares every key, hash, seed and proof field against
[`design/test-vectors.txt`](design/test-vectors.txt) (specification
Appendix A). It computes every key, salt, hash, the pad, the root and the
signing message with raw BLAKE3 from §2.2, independently of the crate's hash
code, and checks that the writer produces the same root and signature. A
change to any hash or to the signed message fails this test until the file
is deliberately regenerated.

## 4. Summary: which claim rests on what

| Claim | Lean model | Verus | Tests |
| --- | :---: | :---: | :---: |
| A verifying proof was really signed by its author (unforgeability) | proved for any seed type, assuming hash injectivity (idealised collision resistance) and signature unforgeability; see "What is assumed" for how to read this | — | tamper tests |
| The Rust verifier accepts only what the specification accepts | — | proved | yes |
| The Rust verifier accepts everything the specification accepts (when the entries resolve) | — | proved | yes |
| `Writer::full_proof()` and `Tracker::full_proof()` pass `verify_proof` with `IdentityResolver` | — | proved: the specification accepts them and the resolved digests are the entries; completeness gives `Ok` (for the writer, under `wf()`, which only completing another writer's step can break) | yes |
| Sliced, redacted, reunited, fallback, writer and tracker-compacted proofs pass `verify_proof` | — | follows by composing the theorems above with verifier completeness (for slices, when the input is accepted; for fallback forms, when the loose proof is accepted, with the same root and digests; for reunited proofs, `reunite_proof` returns `Ok` exactly when the specification accepts the assembled full-tree proof, which on an accepted `Prefix` source with one entry per leaf means exactly when the entries resolve and the signature is valid for the root of the full tree they form; for writer steps, for steps prepared on the writer itself; for `FrontierWriter::full_proof` and `FrontierTracker::full_proof`, when the entries are the written or tracked history; with a resolver that maps the entries to their digests). Machine-checked compositions: the writer's full proof sliced or redacted (`full_proof_then_slice`), a boundary slice of it reunited with the writer's leaves into the same full proof with the writer's root (`full_proof_slice_reunite`), and a tracker's fallback verified with the loose proof's root (`verify_admit_fallback`) | yes |
| The Rust code does not panic or overflow | — | proved, inside `verus!`; the public API has no preconditions | — |
| Slicing yields a proof that verifies | proved for any seed type, no cryptographic assumption | proved: the specification accepts the result with the input's root whenever it accepts the input | yes |
| Slicing succeeds on every accepted input when `keep` keeps a revealed leaf (boundary slicing: of a proof with prefix seeds) | — | proved, from structural well-formedness alone (no domain, key or signature), with the only other errors `MissingPrefixSeeds`, `UnresolvedEntry` and `EmptySlice` exactly characterized; the composition writer → slicer → `verify_proof` is machine-checked (`tracker::compose::full_proof_then_slice`) | yes |
| Slicing reveals exactly the leaves `keep` accepted, at their original indices with their original entries | proved for any seed type, no cryptographic assumption | proved | yes |
| A redacted proof exposes no secret of a discarded commit | proved for symbolic seeds | in part: each of its seeds is derived for a block of kept leaves | — |
| A peer that holds all the proofs a fork hands out cannot test a guess about the contents of the other branch | proved for symbolic seeds, hashes and signatures; the random-oracle bound in `design/cross-fork-secrecy.md` is argued by hand | in part: `redact_proof` returns a `Revealed` proof with no pad that reveals only leaves `keep` accepted, and that the specification accepts if it accepts the input. No Rust function builds a whole fork, so the caller must follow `design/spec.md` §8.3 | — |
| A redacted proof hides the pre-fork leaf count | for honest sessions: equal shape proved for any seed type, no cryptographic assumption; opacity of hidden hashes proved for symbolic seeds | equal shape proved for `redact_proof` itself: two accepted proofs of the same height, redacted to the same kept positions, give outputs with the same first-run kind, run lengths, seed count and hash count (`tracker::compose::redact_two_same_shape`); opacity is not a Verus claim | one regression test |
| Trackers compact any prefix to one proof | proved for any seed type, no cryptographic assumption | proved: `full_proof` is accepted by the specification with the tracked root over the tracked history | yes |
| A tracker that follows its writer admits each of the writer's steps (`admit_step` returns `Advanced`, never a fallback) | — | proved, and the composition writer → `verify_proof` → tracker is machine-checked (`tracker::compose::step_then_admit`), for a tracker whose log is the writer's and whose stored seeds come from the writer's root seed, both kept by the step; in general, exactly when the step is contiguous, its seeds pass the checks and the specification accepts its extension witness | yes |
| A tracker's fallback says why (`Gap { needs_len }`, `Stale`, `Mismatch`) | — | proved: each reason is returned exactly when its condition holds (step ahead of the tracker, with `needs_len` the count at which it is contiguous; step behind it; contiguous but the seeds or the extension witness fail, or more adopted digests than the leaf index) | yes |
| A tracker that is behind catches up from its writer's compacted proof (`advance_from_proof` returns `Ok`) | — | proved, and the composition is machine-checked (`tracker::compose::catch_up`), for a tracker whose stored seeds come from the writer's root seed (kept by admitting that writer's steps and proofs) and whose log is a strict prefix of the writer's; in general, whenever the seeds agree and the specification accepts the proof over history ++ tail | yes |
| `Tracker::resume` succeeds on every full-tree proof that passed `verify_proof` with `IdentityResolver` | — | proved: `Ok` for every `Prefix` proof whose entry count is its span and that the specification accepts over its own entries with the token's root | yes |
| Trackers fold in only proofs that passed `verify_proof`, under the tracker's own domain and sequence | — | by construction (`Verified` token) and proved domain/sequence checks | yes |
| A tracker advances only over digests that are leaves of the signed tree, at their positions | — | proved: the specification accepts a proof revealing exactly the new digests with the signed root | yes |
| A writer signs the specification's root: its step proofs and full proofs are accepted by the specification | — | proved, for steps prepared on the writer itself, given the signature check `complete_step` performs | yes |
