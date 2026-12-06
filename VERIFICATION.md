# What is verified, and how to check it

Twin Peaks has three layers of assurance. They cover different things, and
none of them covers everything.

| Layer | What it is about | Tool |
| --- | --- | --- |
| Lean model | The *design*: does the scheme, as a mathematical object, have the security and correctness properties claimed? | Lean 4 |
| Verus proofs | The *Rust code*: is it free of panics and overflow, and does the verifier compute exactly what the specification says? | Verus |
| Tests | End-to-end behaviour of the compiled crate, including the parts neither prover reaches. | `cargo test` |

The two provers are not mechanically linked. The Lean model is a separate
re-statement of the protocol in [`design/spec.md`](design/spec.md); nothing
proves that the Rust code implements the Lean model. The link between them is
that both are written against the same specification, and a human has to
check that correspondence.
[`verification/CORRESPONDENCE.md`](verification/CORRESPONDENCE.md) sets the
Verus verifier specification (`spec_verify_proof`) and the Lean verifier
(`verifyProof`) side by side, definition by definition, for that review; it is
a reviewed correspondence, not a mechanical link (a script only checks that
its quoted definitions are still current).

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

| Theorem | Statement | Holds for |
| --- | --- | --- |
| `twinPeaks_satisfies_auth` | The construction satisfies every law of `SatisfiesAuthSpec` (below). | any seed type, under `LawfulCrypto` and `SoundCrypto` (`CollisionResistant`, `EufCma`) |
| `twinPeaks_forkAuthenticated` | Forking an authenticated commit graph with no signing key authenticates exactly the kept commits, and every surviving proof is redacted and cannot be reunited. | any seed type, no cryptographic assumption |
| `twinPeaks_satisfies_secrecy` | The construction satisfies every law of `SatisfiesSecrecySpec` (below). | symbolic seeds, under `SoundCrypto` and `SymbolicSeeds` |
| `twinPeaks_satisfies_spec` | Both of the above together: every law of `SatisfiesSpec`. | symbolic seeds, under all the assumptions below |
| `twinPeaks_forkRedactionSafe` | `twinPeaks_forkAuthenticated`, and the fork exposes no blinding secret of a discarded commit. | symbolic seeds, under all the assumptions below |
| `forkCutsChainCleanly_holds` | In any commit graph, a fork cuts a causal chain at a single prefix, and the difference of two forks cuts it at one contiguous slice. | any commit graph |

The laws of `SatisfiesAuthSpec` are proved for any seed type, and each is also
a separate theorem (`twinPeaks_unforgeable`, `twinPeaks_sign_complete`, ...)
with only the hypotheses its proof uses:

| Law | Meaning | Assumptions used |
| --- | --- | --- |
| `unforgeable` | A proof that verifies under a domain authenticates a non-empty sublist of something that author really signed in that domain. | `CollisionResistant`, `EufCma` |
| `sign_complete` | Signing a commit appends it to the session and yields a proof that verifies for it. | `LawfulCrypto` |
| `in_order_compacts` | In-order proofs always fold into a tracker. | `LawfulCrypto` |
| `ingest_nonblocking` | Any verified single-commit proof that does not fold yields a standalone redacted proof instead of blocking. | none |
| `compact_single` | A tracker with any non-zero number of commits exports one zero-hash, non-redacted, splittable proof for all of them. | none |
| `slice_empty`, `slice_complete` | Slicing returns a verifying proof for exactly the kept commits, or nothing if none are kept. Without redaction this is promised only for a splittable proof (`isSplittable`: one that carries prefix seeds, as `slice_proof` requires); on any other proof a non-redacting slice returns nothing. | none |
| `slice_redact_marks_redacted`, `redaction_preserved`, `redacted_cannot_reunite` | Redaction is permanent. | none |
| `boundary_split_reunites` | Two non-redacting slices of a compact proof reunite into a compact proof for all the commits. | none |
| `redaction_hides_count_shape` | Two sessions whose lengths need the same tree height, redacted to the same kept positions, give proofs of identical shape (height, runs, seed and hash counts). | none |
| `newWriter_empty`, `newTracker_empty` | Fresh writers and trackers are empty. | none |

"None" means the law holds for every `ops`: it carries verification from
given proofs (or a tracker's verified state) to the results, and says nothing
about who signed what.

The laws of `SatisfiesSecrecySpec` are proved for symbolic seeds only:

| Law | Meaning |
| --- | --- |
| `redaction_confidential` | The blinding secret of an excluded commit cannot be derived from a redacted proof's exposed secrets. |
| `redaction_hides_count_opaque` | Every hidden hash of a redacted proof covers at least one position whose secret cannot be derived from the proof: an excised commit's salt, or the pad. |
| `canDerive_mem` | Exposed secrets are derivable (so the derivation relation is not vacuous). |

`redaction_hides_count_shape` and `redaction_hides_count_opaque` together
are count hiding as one law; `SatisfiesSpec.redaction_hides_count` states that
conjunction and derives it from the two fields.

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
distinguish all natural heights and positions; see Finding 5 of
[`verification/CORRESPONDENCE.md`](verification/CORRESPONDENCE.md)).

### Limits

- Secrecy is symbolic. Seeds are terms (`SymSeed`), and "cannot be
  derived" means not reachable by the derivation rules. There are no
  probabilities, so nothing here is an indistinguishability or
  computational-security proof. In particular the two count-hiding laws show
  that the leaf count influences only values built from secrets the holder
  cannot derive; they do not show that those values are indistinguishable.
  The authenticity and correctness laws do not depend on this model: they
  hold for any seed type.
- Count hiding covers honest sessions. `redaction_hides_count_shape` is
  about proofs compacted from a tracker, which use the minimal tree height.
- Erasure is modelled, not enforced. `redaction_confidential` is about what
  a redacted proof contains. It says nothing about a party that kept an
  unredacted copy.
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
`Refinement.lean`; Lean then lists every axiom the proof depends on. The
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

Functional properties:

| Code | Proved |
| --- | --- |
| `verify_proof` | If it returns `Ok(token)`, every entry of the proof resolves under the resolver (`resolved_digests` is `Some`), and the mathematical specification `spec_verify_proof` in [`src/spec.rs`](src/spec.rs) accepts the proof with those digests and yields the token's root; that acceptance includes the proof's height being the minimal `tree_height` of its span, whatever its seed mode. The token holds that same proof and domain, and its summary echoes the proof's header. A proof with an entry the resolver cannot resolve is therefore never accepted (`spec_verify_resolved` states this acceptance over the resolver's result). Conversely (completeness), if every entry resolves and `spec_verify_proof` accepts the proof with those digests, `verify_proof` returns `Ok`: so `verify_proof` returns `Ok` exactly when the entries resolve and the specification accepts, with the specification's root. The proof shows that every early error is unreachable then: the header checks are exactly §5 steps 1–4 (key decoding is exactly `valid_public_key`, by the trusted `ED25519-KEY-1` contract); the count checks are §5's "consume every seed, hash and digest"; covering seeds are found because the covering blocks are sorted; Merkle pushes never fail because the stack stays strictly decreasing and spans `[0, pos)` (every pushed block is aligned at the span, within `2^63`); `finish` succeeds because the specification's fold is one frame at the height; and the signature check returns exactly `valid_signature` (`ED25519-VERIFY-1`). `spec.rs` is the formal transcription of §5 of the specification. |
| `Verified` | The token's fields are private and only `verify_proof` constructs one, so its type invariant (summary matches the proof, tree bounds hold, the height is the minimal `tree_height` of the span, and `spec_verify_proof` accepts the proof under the token's domain with the token's root for some resolution of the entries) holds for every token. |
| `FrontierWriter`, `PreparedStep`, `FrontierTracker` state | Each carries a Verus type invariant (`#[verifier::type_invariant]`) over its private fields, checked whenever one is built or its state is replaced, so it holds for every value code outside the crate can obtain. For `FrontierWriter` it says the frontier blocks are `spec_peaks(len())` and, when the writer tracks its history, the stored roots are the node hashes of those blocks over the tree of the digests written so far; for `PreparedStep`, the same for its next frontier, and that its tree geometry fits its leaf count; for `FrontierTracker`, that its stored frontier blocks are `peaks(len())` and its height is minimal, as described below. |
| `FrontierTracker::admit_step`, `FrontierTracker::advance_from_proof` | When either advances the tracker from `n = len()` to `m` leaves, the new digests (`adopted` then `own_digest`, or `tail_digests`) are leaves of the signed tree at `[n, m)`: the specification `spec_verify_proof` accepts, under the token's domain and with the token's root, the proof `spec_extension_proof` (in [`src/verus_proofs/frontier_tracker.rs`](src/verus_proofs/frontier_tracker.rs)), which has the token's author, sequence ID, height, `unwritten`, pad and signature, hides `[0, n)` as the blocks of `peaks(n)` with the tracker's stored roots as their hashes, and reveals `[n, m)` in `Revealed` mode. Its revealed `(leaf index, digest)` pairs are exactly the new digests at `n, n + 1, ..., m - 1`, so the signed root is bound to each of them at its own position, and its seeds are derived (`spec_seeds_derived`) from the seeds the tracker stores afterwards for the blocks of `peaks(m)`, so each new leaf's salt is the GGM derivation from the stored seed of the frontier block containing it. `advance_from_proof` stores exactly the proof's seeds. The proof shows that every block of the new frontier is a Merkle node (`spec_node_hash`) of that proof's positioned blocks (`spec_ext_fold`), so the root the tracker folds and checks is the root the specification computes. |
| `FrontierWriter::prepare_step`, `FrontierWriter::complete_step`, `FrontierWriter::full_proof` | `prepare_step`'s message is the specification's signing message `spec_hash_sign(domain, root, seq_id, height)` for the step's root at the minimal height, and the prepared step satisfies `PreparedStep::prepared_by(writer)`: its root is the root of the specification's fold of the stored frontier, the leaves of `adopted` and `own` salted from the root seed, and the padding. `complete_step` returns `StalePreparedStep` exactly when the writer's count, sequence ID or domain differs from the prepared step's (so a step prepared by another writer is rejected and the writer is unchanged). When `complete_step` gets a step prepared on a writer with this writer's root seed and frontier (`PreparedStep::same_origin`; together with the checked sequence ID and domain this makes the prepared step `prepared_by` this writer) and returns `Ok(o)`, the signature is valid for that message (the strict check succeeded) and `spec_step_accepted` holds (in [`src/frontier_writer.rs`](src/frontier_writer.rs)): `spec_verify_proof` accepts the emitted loose proof `o.own_proof`, with its own digest as its entry, with root `o.own_root`; it accepts the extension witness `spec_extension_accepted(domain, o.own_proof, o.own_root, old len(), old stored roots, o.adopted ++ [own], seeds of peaks(new len()) derived from the root seed)`, the statement `FrontierTracker::admit_step` proves on admission; and `o.extra_seeds ++ [step seed]` are those seeds from the first block of `peaks(new len())` that ends after the old count, the order in which `admit_step` consumes them. The writer's ghost history grows by `o.adopted ++ [own]`, and a writer that tracks its history keeps doing so, with `o.own_root` as the specification root of the tree over its whole history and the new signature valid for it. `full_proof` returns, for a writer that tracks its history and whose latest signature is valid for its tree root, a proof `spec_verify_proof` accepts with that root when the entries resolve to the written digests in order. Seeds: `root_seed_spec()` names the root seed (verification only); `complete_step` never changes it or the sequence ID, on `Ok` for a step prepared on the writer itself `o.extra_seeds ++ [o.own_proof.seeds[0]]` are `spec_root_seeds(seq_id, root seed, new len())` from index `spec_ext_split(old len(), new len())` on, and `full_proof`'s seeds satisfy `spec_prefix_seeds_from(p, root_seed_spec())`. These are the hypotheses under which a `FrontierTracker` keeps `seeds_from(root seed)` and so catches up from the writer's compacted proof (below). A new writer tracks its history, and only completing a step prepared on a writer with the same sequence ID and domain but another root seed or history (which needs a `hash_seq` collision or a reused root seed) could stop it from doing so. `complete_step` also ensures, on every `Ok(o)` (whatever the step's origin), that `o.own_proof` is in loose form (`spec_is_loose_form`) for the writer's author and sequence ID, with span the new `len()`, which is the old `len()` plus `o.adopted.len() + 1`; it never changes the domain or the author; and conversely it returns `Ok` whenever the prepared step has the writer's count, sequence ID and domain, the author key is valid (`valid_public_key`) and the signature is valid for the step's message (`valid_signature`), exactly what the strict check tests (`ED25519-KEY-1`, `ED25519-VERIFY-1`). Two lemmas state, for callers, what the writer's ghost state means: `lemma_roots_hist` (a writer that tracks its history stores as its frontier roots `spec_hist_roots(seq_id, root seed, history)`, the node hashes of the blocks of `peaks(len())` over the full tree of its history) and `lemma_prefix_seeds` (`prefix_seeds_spec()` is `spec_root_seeds(seq_id, root seed, len())`). `step` is `prepare_step` then `complete_step` on the same writer (outside Verus, since it takes a closure). |
| `Writer`, `Tracker` | Each wraps a `FrontierWriter` or `FrontierTracker` with the digests of every leaf (`leaves()`), and `wf()` says the log is the inner history (for the writer also that it tracks its history and that its latest signature is valid for its tree root). `new` (and `Tracker::resume`, `Tracker::resume_with_leaves`) establish `wf()`, and every method keeps it, except `Writer::complete_step` with a step prepared on another writer sharing the sequence ID and domain (a reused root seed or a `hash_seq` collision); its `ensures` states this hypothesis. The log grows exactly when the inner value advances: by `adopted ++ [own]` on a completed step, by `adopted ++ [e]` on an admitted step, where `e` is the loose proof's single entry (`Tracker::admit_step` takes the commit's digest from the proof, and an advance implies the proof has exactly one entry), by `tail_digests` on an advance, and is unchanged on every error and fallback; error exactness passes through from the inner methods. `full_proof()` takes no entries; on `Ok(p)`, `p.entries == leaves()`, `resolved_digests(p.entries, IdentityResolver) == Some(p.entries)`, and under `wf()` `spec_verify_proof(domain, abstract_peak_proof(p, p.entries)) == Some(root)` (the tracked root, or the writer's tree root over its history), and its only error is `EmptySequence`. With verifier completeness, `verify_proof(domain, p, IdentityResolver)` therefore returns `Ok`. `Tracker::resume_with_leaves(prefix, leaves)` advances a new tracker from empty over the whole log, so it succeeds only if every digest rebuilds the verified root; on `Ok(t)`, `t.wf()`, `t.leaves() == leaves`, its length is the proof's span, and its domain, author, sequence ID and root are the token's. `NotPrefixProof` is returned exactly for a non-`Prefix` proof, and `WrongSequence` never. `Tracker::resume(full)` does the same with the proof's own entries as the log, so on `Ok(t)`, `t.leaves() == full.entries`; with the `full_proof()` theorem, `t.full_proof()` is then accepted with the token's root. A proof whose entries are fewer than its span (a boundary slice) cannot return `Ok`, since on `Ok` the length equals both; the error it returns, `CannotAdvance`, is checked by tests, not proved. Conversely, `resume` succeeds on every verified full-tree proof: if the proof is a `Prefix` proof, its entry count equals its span (`spec_leaf_span(height, unwritten)`), and the specification accepts it with its own entries as the digests and the token's root (`spec_verify_proof(domain, abstract_peak_proof(proof, proof.entries)) == Some(root)`, which `verify_proof` guarantees for a token verified with `IdentityResolver`), then `resume` returns `Ok`. Likewise `resume_with_leaves(prefix, leaves)` returns `Ok` when the proof is a `Prefix` proof, `leaves` has the proof's span, and the specification accepts the proof with `leaves` as its digests and the token's root. `Tracker::advance_from_proof` carries `FrontierTracker::advance_from_proof`'s completeness clause, with the log in place of the history (under `old.wf()`): for a token of the tracker's domain, author and sequence, a `Prefix` proof, a non-stale span `s`, `s - len()` tail digests, seeds that agree (or come from one root seed `kr` with the stored ones), and a specification that accepts the proof over `leaves() ++ tail_digests` (or the extension witness), it returns `Ok`; on `Ok` the seeds agreed. Seed provenance carries over too: `Tracker::new` gives `seeds_from(kr)` for every `kr`, `admit_step` and `advance_from_proof` keep it as `FrontierTracker`'s do, and `resume` and `resume_with_leaves` establish it for every `kr` the proof's seeds come from. `Writer::complete_step` and `Writer::full_proof` pass on the writer-side seed facts. So a `Tracker` that has admitted steps only of one `Writer` (and caught up only from that writer's proofs), whose log is a prefix of the writer's log, returns `Ok` from `advance_from_proof` on the writer's verified `full_proof()` with the rest of the writer's log as the tail, whenever it is behind (`tests/protocol.rs` exercises this on a pseudo-random schedule). The digest hypothesis cannot be dropped: a `Verified<Digest>` token obtained with another resolver (`verify_proof_with`) vouches for the digests the entries resolve to, while `resume` hashes the entries themselves. `Writer::complete_step` also passes on `spec_step_accepted` (for a step prepared on the writer itself), the loose-form, author, sequence, span and length facts above, domain and author preservation, and `Ok` for a valid signature. `Tracker::admit_step` carries `FrontierTracker::admit_step`'s completeness clause with the log in place of the history and the proof's single entry in place of `own_digest` (under `old.wf()`), and on `Advanced` its exact characterization (`spec_step_seeds_ok`, the new seeds, `spec_extension_accepted`). It also states the fallback reasons as equivalences, which Verus derives from `FrontierTracker::admit_step`'s contract (below): with `n = len()`, `s` the proof's span, `needs = s - adopted.len() - 1` (an integer), `m = n + adopted.len() + 1`, `fs` as in the completeness clause and "shaped" meaning the token is for the tracker's domain, author and sequence ID and the proof is in loose form, the result is `Ok(Fallback { reason: Gap { .. }, .. })` exactly when shaped and `needs > n` (and then `needs_len == needs`), `Ok(Fallback { reason: Stale, .. })` exactly when shaped and `0 <= needs < n`, and `Ok(Fallback { reason: Mismatch, .. })` exactly when shaped and either `needs < 0` or `needs == n` and not both `spec_step_seeds_ok(seq_id, n, stored seeds, m, extra_seeds, p.seeds[0])` and `spec_extension_accepted(domain, p, root, n, stored roots, adopted ++ [p.entries[0]], fs)`. On `Fallback { proof: fb, .. }`, `Tracker::admit_step` also states the fallback's shape and its acceptance over the token's digests, domain and root, as `FrontierTracker::admit_step` does. `Tracker::admit_step` and `Tracker::advance_from_proof` keep the domain, author and sequence ID. `Writer::lemma_wf`, `Tracker::lemma_wf` and `FrontierTracker::lemma_accepts` unfold `wf()` and `accepts_spec` for callers. The theorems carry `wf()` as a hypothesis rather than a type invariant because Verus rejects a mutable call on a field of a type with a type invariant unless the call is `no_unwind`, which the inner methods (down to the trusted hash wrappers) are not. |
| `tracker::compose::step_then_admit`, `tracker::compose::catch_up`, `tracker::compose::full_proof_then_slice`, `tracker::compose::full_proof_slice_reunite`, `tracker::compose::verify_admit_fallback`, `tracker::compose::frontier_admit_step_reasons` (verification only, in [`src/verus_proofs/compose.rs`](src/verus_proofs/compose.rs); absent from the Cargo build) | `frontier_admit_step_reasons(tracker, step, own_digest, adopted, extra_seeds)` only calls `FrontierTracker::admit_step` and has no precondition; it ensures the fallback reasons as equivalences, as `Tracker::admit_step` does, with `own_digest` in place of the proof's entry: with `n = len()`, `needs`, `m` and `fs` as in the `FrontierTracker` row below and "shaped" meaning the token is for the tracker's domain, author and sequence ID and the proof is in loose form, the result is `Ok(Fallback { reason: Gap { .. }, .. })` exactly when shaped and `needs > n`, `Ok(Fallback { reason: Stale, .. })` exactly when shaped and `0 <= needs < n`, and `Ok(Fallback { reason: Mismatch, .. })` exactly when shaped and either `needs < 0` or `needs == n` and not both `spec_step_seeds_ok(seq_id, n, stored seeds, m, extra_seeds, p.seeds[0])` and `spec_extension_accepted(domain, p, root, n, stored roots, adopted ++ [own_digest], fs)`. Verus derives these from `admit_step`'s contract alone (error exactness, the `Advanced` facts and each reason's one-way condition), so `admit_step` itself carries no extra proof obligation. `full_proof_then_slice(writer, keep, redact)` requires `writer.wf()` and a leaf index `i < writer.leaves().len()` with `keep.spec_keep(i, leaves[i])`; it runs `Writer::full_proof`, then `redact_proof` (if `redact`) or `slice_proof` with `IdentityResolver`, then `verify_proof` with the writer's domain, and ensures the result is `Ok` with the writer's tree root (so every step returned `Ok`). `full_proof_slice_reunite(writer, keep)` has the same preconditions; it runs `Writer::full_proof`, `slice_proof` with `IdentityResolver`, `reunite_proof` with the writer's leaves, and `verify_proof` on the reunited proof, and ensures the result is `Ok`, the reunited proof equals the full proof field for field, and the root is the writer's tree root (the Lean `boundary_split_reunites` with one slice plus all entries in place of two slices). `verify_admit_fallback(tracker, domain, loose, resolver, adopted, extra_seeds)` has no precondition; it runs `verify_proof(domain, loose, resolver)`, `Tracker::admit_step` and, on a fallback, `verify_proof(domain, fallback, resolver)`, and ensures that a root is returned exactly for a fallback, that it is the root `spec_verify_resolved` gives the loose proof, and that when the specification accepts the loose proof the only possible errors are `WrongSequence` and `NotLooseStep` (so `verify_proof` on the fallback never fails). `step_then_admit` and `catch_up` are verified functions that chain the writer's, the verifier's and the tracker's contracts, so the composition is checked by Verus rather than left to the reader. `spec_follows(t, w)` says that the `Tracker` `t` follows the `Writer` `w`: both satisfy `wf()`, `t` is for `w`'s domain, author and sequence ID, `t.len() == w.len()`, `t.leaves() == w.leaves()`, and `t`'s stored seeds derive from `w`'s root seed (`seeds_from(w.root_seed_spec())`). `step_then_admit(writer, tracker, prepared, signature)` requires `spec_follows(tracker, writer)`, a `prepared` step with `same_origin(writer)` and the writer's count, sequence ID and domain, a valid author key and a signature valid for `prepared.message()`; it runs `Writer::complete_step`, `verify_proof(domain, own_proof, IdentityResolver)` and `Tracker::admit_step(verified, adopted, extra_seeds)`, and ensures that the result is `Ok(StepOutcome::Advanced { .. })` (so `complete_step` and `verify_proof` returned `Ok` too), that `spec_follows` holds again afterwards, and that the writer's log grew by `adopted ++ [own]`. The statement is inductive: from `Writer::new` and `Tracker::new` for the same domain, author and sequence ID (where `spec_follows` holds), a tracker that admits every step of its writer in order always advances. `catch_up(writer, tracker, tail)` requires `writer.wf()`, `tracker.wf()`, a tracker for the writer's domain, author and sequence ID with `tracker.leaves() ++ tail == writer.leaves()`, a non-empty `tail` and `seeds_from(writer's root seed)`; it runs `Writer::full_proof`, `verify_proof` and `Tracker::advance_from_proof(verified, tail)`, and ensures the result is `Ok` and `spec_follows` holds afterwards. |
| `reunite_proof` | If it returns `Ok`, the result is the full-tree proof `spec_reunited(source, digests)` over the supplied entries (the source's header, pad, prefix seeds and signature, one revealed run over the span, `Prefix`, no hashes), every entry resolves, and `spec_verify_proof` accepts it with the resolved digests and the summary's root. Exact characterization: it returns `Ok` if and only if the source is `Prefix`, there is one entry per leaf of the span, the entries resolve, and `spec_verify_proof` accepts `spec_reunited(source, digests)`. Its own error exits are exact in order: `NotPrefixProof` for a non-`Prefix` source, then `InvalidGeometry` for invalid tree bounds, then `InvalidReunificationLength` for a wrong entry count. Every `Prefix` source that `spec_verify_proof` accepts under some domain over some digests is `spec_reunite_ready` (valid key, tree bounds, minimal height, pad exactly when padded, `popcount(span)` seeds); for such a source with the right entry count the only remaining condition is the signature: if the entries resolve to `digests`, it returns `Ok` exactly when the signature is valid for `spec_reunited_root(source, digests)` (the root of the tracked tree over `digests` with the source's prefix seeds and pad, `lemma_tracked_full_verdict`), and the summary's root is then that root; if they do not resolve, it returns `Err`. Which error `verify_proof` reports in the two failing cases (unresolved entry, invalid signature) is not proved. |
| `PeakProof::full_tree` | Returns `Ok` exactly when `1 <= n <= MAX_LEAVES`, there are `n` entries, `popcount(n)` seeds, and a pad exactly when the tree has padding; each other case maps to one documented error. The `Ok` proof has the minimal height for `n`, one revealed run of `n`, no hashes, and the given seeds, pad, entries and signature. |
| `convert_loose_to_fallback` | Returns `None` exactly when the proof is not in loose form; otherwise the output is exactly the input with the step seed replaced by the derived leaf salt, and for every domain and digests, if `spec_verify_proof` accepts the input over those digests it accepts the output over the same digests with the same root (`lemma_fallback_accepted`: the loose parse and the fallback parse feed the same blocks to the fold). |
| `domain` hash functions | Each hashes exactly the byte layout given in §2.2. |
| `block`, `ggm`, `merkle` (crate-private) | Covers, seed derivation, salt streaming and the Merkle stack each compute their specification function. Pushing an aligned block onto a strictly decreasing Merkle stack never fails, and a stack spanning `2^H` leaves is the single root at height `H`; the same holds for the recording `TrackedMerkleStack` (whose `push_and_merge` fails only when the untracked one would, and whose `finish` fails only when the stack is not one frame at the height). Folding a tiling of `[0, 2^H)` into a `TrackedMerkleStack` records every aligned block that is a union of the tiling's blocks (`lemma_records_all`). Whenever the total fold `spec_feed_blocks` ends as exactly one frame, every push along it satisfied `spec_push_and_merge_ok`, so aborting on a failed §3.5 `require` and folding totally then demanding one frame accept the same block sequences with the same root (`lemma_feed_single_ok`, a stated theorem with no caller). |
| `slice_proof`, `redact_proof` | If it returns `Ok(p)` and the specification accepts the input `proof`, with its entries resolved by the given resolver, under some domain (`spec_verify_resolved(domain, proof, resolved_digests(proof.entries, resolver)) is Some`), then it accepts `p`, resolved by the same resolver, under that domain with the same root. The slicers take no domain and check no signature, so this is stated for every domain at once; the root does not depend on the domain. Acceptance includes every header rule of §5, among them the minimal height (for `redact_proof` the span becomes `2^height`). The proof ties every block the slicer records while replaying `proof` to its Merkle node hash over the input's positioned blocks (`spec_node_hash` in [`src/verus_proofs/merkle.rs`](src/verus_proofs/merkle.rs)), shows that every block `p` feeds is such a node (kept leaves keep their digest and, through the GGM derivation, their salt) and that they tile the tree, so `p` folds to the same root. Also, structurally: `p` keeps author, sequence, height and signature; `slice_proof` returns a `Prefix` proof with the input's `unwritten`, pad and seeds, `redact_proof` a `Revealed` proof with `unwritten = 0` and no pad; `p` has at least one entry, its runs are positive and sum to the leaf count, and its entry count is its revealed total, as is the input's. Its revealed `(leaf index, entry)` pairs (`spec_proof_revealed_pairs` in [`src/spec.rs`](src/spec.rs)) are exactly the input's, filtered by `keep.spec_keep`, in order: no leaf that was hidden in the input or that `keep` rejected is revealed, and every kept revealed leaf stays revealed at the same index with the same entry. For `redact_proof`, `p` has one seed per block of `spec_revealed_blocks` (the covers of its revealed runs, in the order §5 consumes seeds), and each is `spec_derive_from_cover` of that block from `spec_seed_sources` of the input (its covering seeds under `Prefix` or `LooseStep`, its per-block seeds under `Revealed`); every leaf of each such block is revealed in `p`, so no output seed belongs to a block that contains an excised, already hidden or unwritten leaf. Completeness: `spec_slice_well_formed(proof)` (in [`src/slice.rs`](src/slice.rs)) states the structure the slicers need: valid tree bounds, a pad exactly when `unwritten > 0`, at least one run, positive runs summing to the leaf span, one entry per revealed leaf, one hash per block of the covers of the hidden runs, and the seeds the seed mode needs (`popcount(span)` for `Prefix`; one per block of the covers of the revealed runs for `Revealed`; one for `LooseStep`, whose step block must contain every revealed block). It does not mention the domain, the author key, the signature or the minimal height. `lemma_accepted_well_formed` (in [`src/verus_proofs/slice.rs`](src/verus_proofs/slice.rs)) shows that acceptance under any domain implies it and `entries_resolve(proof.entries, resolver)`. For a well-formed `proof` (for `slice_proof`, one that also carries prefix seeds, `spec_carries_prefix_seeds`: a `Prefix` proof, or a `LooseStep` proof of span 1), the result is exactly characterized: it is `Ok` if and only if every entry resolves and `keep.spec_keep` accepts at least one revealed pair (`spec_proof_revealed_pairs(proof).filter(spec_keep_pair(keep))` is non-empty), and otherwise the error is `UnresolvedEntry` if some entry does not resolve and `EmptySlice` if not. Both slicers also state the requested form directly: if the specification accepts `proof` under some domain and `keep` accepts at least one revealed pair (and, for `slice_proof`, `proof` carries prefix seeds), the result is `Ok`. For `slice_proof`, an input with valid tree bounds and pad that does not carry prefix seeds gets exactly `MissingPrefixSeeds`; this is the only difference between the two: `redact_proof` succeeds in every seed mode. On every `Ok`, the input's entries resolve. The proof shows every other error exit unreachable on a well-formed input: the header and count checks are the conjuncts of `spec_slice_well_formed` (the walk carries an opaque readiness predicate, `spec_walk_ready`, run by run); covering seeds are found because the seed sources are sorted and every revealed block lies in one; Merkle pushes never fail because the recording stack stays strictly decreasing and spans `[0, pos)`, so the replay of the padding never fails and `finish` finds one frame at the height (these exits are unreachable whatever the input, once the earlier checks pass); every block of the covers of the output's hidden runs is found among the recorded blocks, because it is a union of the input's positioned blocks (its neighbouring leaves are kept, so revealed in the input, and no block of the input's fold crosses them) and the fold records every such block; and every block of the covers of the output's revealed runs lies inside a block of the covers of an input revealed run, so its seed derives from the input's seed sources. |

Structural properties only:

| Code | Proved | Not proved |
| --- | --- | --- |
| `FrontierWriter` | Type invariant: the stored frontier tiles `[0, len())` left to right with aligned blocks of strictly decreasing height, and it is exactly `spec_peaks(len())`. `prepare_step` returns `SequenceFull` exactly when `len() + adopted.len() + 1 > MAX_LEAVES` and no other error; otherwise it returns a prepared step for `len() + adopted.len() + 1` leaves. Extending the frontier, folding it with the padding into one root, and finding the step seed are proved never to fail. `complete_step` returns `StalePreparedStep` exactly when the writer's count, sequence ID or domain differs from the one the step was prepared against; a failed `complete_step` leaves the writer unchanged, and a successful one records its signature. It returns `Ok` whenever the step matches and the author key and signature are valid. `full_proof` returns `EmptySequence` exactly when no step has completed, `InvalidEntries` exactly when the entry count differs from `len()`, and otherwise `Ok`: the `full_tree` proof (minimal height, one revealed run of `len()`, `Prefix`, no hashes) with the writer's author and sequence ID, the given entries, the latest step's signature, the seeds of `peaks(len())` derived from the root seed, and the root seed's pad for `len()`. | That a prepared step with this writer's count, sequence ID and domain comes from this writer: Verus treats `hash_seq` as uninterpreted, so a writer sharing the sequence ID (a reused root seed, or a hash collision) is not excluded, and the step theorems keep the hypothesis `same_origin` (same root seed and frontier). That `FrontierWriter::full_proof` rejects entries that are not the written history: it checks only their count (`Writer::full_proof` takes none). The `step` convenience wrapper is not verified. |
| `FrontierTracker` | It accepts proofs only as a `Verified` token produced by the verified `verify_proof`. `admit_step` and `advance_from_proof` return `WrongSequence` exactly when the token's domain, author or sequence ID differs from the tracker's; otherwise `admit_step` returns `NotLooseStep` exactly when the proof is not in loose form (and no other error), and `advance_from_proof` returns `NotPrefixProof` exactly when it is not a `Prefix` proof; when it advances, the new count is the proof's span and the proof's height is the minimal `tree_height` of that span (taken from the `Verified` invariant, so no runtime check is needed). Type invariant: the stored frontier blocks are exactly the blocks of `spec_peaks(len())`, in order (one stored root and seed per block); when the tracker is non-empty, its stored height is the minimal `tree_height(len())` and its pad is present exactly when that tree has padding. `admit_step` keeps the stored blocks that end at or before the first new block and appends the new blocks of `peaks(len() + adopted.len() + 1)`; the lemma `spec_peaks_extension` (in `src/verus_proofs/block.rs`) shows this is `peaks` of the new count block for block, so no runtime check of the candidate frontier is needed, and `advance_from_proof` reuses stored block `i` for block `i` of the target `peaks` without comparing their positions. An `Err` or a fallback leaves the tracker unchanged; an advance sets the count and stores the token's root; a snapshot has the minimal height for its length, `popcount` seeds, a pad exactly when it has padding, and carries the stored seeds, pad and signature. `full_proof` is `snapshot` followed by `full_tree`: it returns `EmptySequence` exactly when the count is zero, `InvalidEntries` exactly when the entry count differs from it, and no other error; an `Ok` proof has the `full_tree` shape for the count with the tracker's author, sequence ID, stored seeds, pad and signature and the given entries. History: the tracker keeps a ghost history (`history_spec()`) of the digests it took in, in leaf order: the adopted and own digests of every admitted step and the tail digests of every advance (`admit_step` and `advance_from_proof` extend it by exactly those; `new()` starts it empty). Its type invariant says that the stored roots are the node hashes of the blocks of `peaks(len())` over the tree of that history, salted from the stored seeds (each leaf's salt is the derivation from the stored seed of the frontier block containing it) and padded with the stored pad, that the stored root is that tree's root, and that the stored signature is a valid signature by the author over it. This holds through every advance without condition: old leaves keep their salts because the tracker checks that the seeds of merged blocks derive from the new block's seed. `full_proof(entries)` on `Ok(p)` satisfies `spec_verify_proof(domain, abstract_peak_proof(p, history)) == Some(tracked root)`, so with verifier completeness `verify_proof` accepts the compacted proof when its entries resolve to the history in order; a snapshot passed to `full_tree` is the same proof. Completeness of `advance_from_proof`, at any count `n = len()`: write `p` for the token's proof, `s` for its span (`spec_leaf_span(height, unwritten)`) and `root` for the token's root. If the token is for the tracker's domain, author and sequence ID, `p` is a `Prefix` proof, `n < s`, `tail_digests` has `s - n` digests, the proof's seeds agree with the stored ones, and the specification accepts `p` over the tracked history followed by the tail (`spec_verify_proof(domain, abstract_peak_proof(p, history ++ tail_digests)) == Some(root)`, a full-tree proof over those digests) or, more weakly, accepts the extension witness (`spec_extension_accepted(domain, p, root, n, stored roots, tail_digests, p.seeds)`), then `advance_from_proof` returns `Ok`. Seed agreement is `spec_seeds_agree(seq_id, n, stored seeds, s, p.seeds)` (in [`src/verus_proofs/frontier_tracker.rs`](src/verus_proofs/frontier_tracker.rs)): a block of `peaks(s)` that ends by `n` is block `j` of `peaks(n)` too and the proof's seed for it is the stored one, and for every other block of `peaks(s)` the stored seed of each block of `peaks(n)` inside it is the GGM derivation from the proof's seed for it (`spec_inside_seeds_ok`); it holds vacuously for `n == 0`. It may instead be given as `exists kr. seeds_from(kr) && spec_prefix_seeds_from(p, kr)`: the stored seeds and the proof's seeds are both those a writer with root seed `kr` derives (`spec_root_seeds`), and `lemma_root_seeds_agree` shows such seeds agree (by transitivity of GGM derivation, `spec_derive_subseed_trans`). On `Ok`, `advance_from_proof` also ensures `spec_seeds_agree` and `spec_extension_accepted` with the stored seeds, so with the weaker hypothesis this is an exact characterization: past the domain, author, sequence and seed-mode checks, a non-stale advance with the right number of tail digests succeeds if and only if the seeds agree and the specification accepts the extension witness. The earlier statement for an empty tracker (the specification accepts `p` over `tail_digests`) is kept as its own clause. The proof shows each failure branch unreachable under these hypotheses: the tree-bounds and seed-count checks never fail for a `Verified` token; the stored seed of a block inside the tracked prefix is the proof's; `fold_stored_inside` finds the stored blocks inside a straddling block to be a suffix of `peaks(n)` tiling it from its start (`spec_straddle_geom`, `spec_inside_suffix`), so every subset, seed and push check passes and the stack spans `[start, max(start, n))`; `prefix_block_root` then streams the new leaves onto an aligned, strictly decreasing stack that finishes at the block's height; the candidate frontier is `peaks(s)`, so `fold_frontier_root` folds it; and the folded root is the root of the extension fold (`lemma_ext_root`), which is `root` under either acceptance hypothesis (`lemma_ext_accepted_root`; for the history form `lemma_full_digests_root` with `lemma_tracker_hist_step`). Seeds from one writer: `seeds_from(kr)` holds for every `kr` on a new tracker; `advance_from_proof` ensures `seeds_from(kr)` afterwards for every `kr` with `spec_prefix_seeds_from(p, kr)`, and `admit_step` ensures it after advancing when it held before and `extra_seeds ++ [step seed]` are the root-derived seeds of `peaks(new len())` from the first block that ends after the old count (`lemma_step_seeds_from`). Completeness of `admit_step`, at any count `n = len()`: write `p` for the token's proof, `root` for the token's root, `m = n + adopted.len() + 1`, `ds = adopted ++ [own_digest]`, and `fs = spec_step_seeds(n, m, stored seeds, extra_seeds, p.seeds[0])` for the seeds the step gives the blocks of `peaks(m)` (the stored seeds of the first `spec_ext_split(n, m)` blocks, then `extra_seeds`, then the step seed). If the token is for the tracker's domain, author and sequence ID, `p` is in loose form, its span `spec_leaf_span(height, unwritten)` is `m` (the step is contiguous), the seeds pass the tracker's checks (`spec_step_seeds_ok(seq_id, n, stored seeds, m, extra_seeds, p.seeds[0])`: `extra_seeds` has one seed for each new block of `peaks(m)` but the last, and `spec_seeds_agree(seq_id, n, stored seeds, m, fs)`), or instead `exists kr. seeds_from(kr) && extra_seeds ++ [p.seeds[0]] == spec_root_seeds(seq_id, kr, m).skip(spec_ext_split(n, m))` (the writer's seed equation), and the specification accepts the extension witness `spec_extension_accepted(domain, p, root, n, stored roots, ds, fs)`, or instead `exists kr. seeds_from(kr) && spec_extension_accepted(domain, p, root, n, spec_hist_roots(seq_id, kr, history), ds, fs)` (the same witness over the roots of the full tree of the tracked history salted from `kr`, which `lemma_roots_from` shows are the stored roots when `seeds_from(kr)`), then `admit_step` returns `Ok(StepOutcome::Advanced { .. })`. On `Advanced` it also ensures `spec_step_seeds_ok` and that the stored seeds become `fs`, and it already ensured `spec_extension_accepted` with them, so with the first form of each hypothesis this is an exact characterization: past the domain, author, sequence and loose-form checks, a contiguous step advances if and only if its seeds pass the checks and the specification accepts its extension witness. The proof shows each fallback unreachable under these hypotheses: the contiguity and seed-count checks pass; for each new block `step_block_root` (which has its own completeness clause) folds the stored blocks inside it and streams its leaves, because the seeds agree and the block meets the stored frontier as `lemma_straddle_geom` describes; the candidate frontier is `peaks(m)`, so `fold_frontier_root` folds it; and the folded root is the root of the extension fold, which is `root` (`lemma_step_ready`, by `lemma_root_seeds_step` and `lemma_ext_accepted_root`). The second forms are what a writer provides: `FrontierWriter::complete_step` gives the seed equation for its root seed and `spec_step_accepted`, whose extension witness uses the writer's stored roots and its seeds of `peaks(m)`; `FrontierWriter::lemma_roots_hist` shows those roots are `spec_hist_roots(seq_id, root seed, history)`, and `lemma_prefix_seeds` with `lemma_root_seeds_step` that those seeds are `fs`. So a tracker whose history is the writer's and whose stored seeds derive from the writer's root seed advances on the writer's next step; `tracker::compose::step_then_admit` (above) checks this chain. Fallback reasons: write `s` for the proof's span and `needs = s - adopted.len() - 1` (an integer, negative when `adopted` is longer than the step's leaf index), the tracker length at which the step is contiguous. On `Advanced`, `new_len == s`, so `needs == n`. On `Fallback { reason, .. }`: `Gap { needs_len }` ensures `needs_len == needs` and `needs > n`; `Stale` ensures `0 <= needs < n`; `Mismatch` ensures `needs < 0`, or `needs == n` and not both `spec_step_seeds_ok(seq_id, n, stored seeds, m, extra_seeds, p.seeds[0])` and `spec_extension_accepted(domain, p, root, n, stored roots, ds, fs)` (the first forms of the completeness hypotheses). The runtime reason comes from the contiguity comparison `admit_step` already makes (`Gap` or `Stale` when `k - adopted.len()` differs from the count, `Mismatch` when `k < adopted.len()` and for every later fallback). These conditions are pairwise exclusive, and with the `Advanced` facts, the error exactness and the completeness clause they cover every outcome, so each reason is returned exactly when its condition holds. Verus checks these equivalences from this contract alone in `tracker::compose::frontier_admit_step_reasons` (above), and `Tracker::admit_step` states them too. So after `Gap { needs_len }`, a tracker whose count is `needs_len` meets the contiguity hypothesis of the completeness clause (`s == needs_len + adopted.len() + 1`) for the same arguments. On every `Fallback { proof: fb, .. }` the tracker is unchanged, `fb` is `Revealed` with the step's author, sequence ID, entries and signature, and for all digests over which `spec_verify_proof` accepts the token's proof under the token's domain with the token's root, it accepts `fb` over the same digests with the same domain and root (forwarded from `convert_loose_to_fallback` through the private `fallback` helper); since the `Verified` invariant gives such digests, with verifier completeness `verify_proof` returns `Ok` on `fb` with the resolver that verified the step. | That `FrontierTracker::full_proof` rejects entries that are not the tracked history: like `full_tree` it checks only their count (`Tracker::full_proof` takes none). Completeness of `admit_step` takes the seed condition and the acceptance of the extension witness over the stored roots (or the history roots for a root seed the stored seeds derive from) as hypotheses. That the token's loose proof is accepted is not enough on its own: its hidden hashes and the stored roots, or its root and the tracker's rebuilt root, agree for different histories or seeds only through a hash collision, which Verus does not rule out. A step that is not contiguous falls back by design. After `Gap { needs_len }`, Verus proves only that the same call is contiguous once the count is `needs_len`; whether it then advances depends on the seed and acceptance hypotheses at that point, as for any step. Completeness of `advance_from_proof` needs seed agreement as a hypothesis (directly, or as seeds from one root seed); it is not derived from the acceptance hypothesis, which would need a collision-resistance assumption (the stored roots and the proof's root agree for different seeds only through a hash collision, which Verus does not rule out). Nothing is proved for a tracker whose seeds came from proofs of another root seed. |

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
- Code outside `verus!` blocks: `verify_proof_with`, `slice_proof_with`,
  `redact_proof_with` (and their private closure adapters), `FrontierWriter::step`,
  `Writer::step`,
  `PeakProof::map_entries`, `Domain::from_context`, `RootSeed::random`, the
  `Drop`, `Debug`, `Display` and `From` impls, the derived `Clone` impls
  that exist only in the Cargo build (on `Tracker`, `FrontierTracker` and
  `TreeSnapshot`), and the unit tests (the
  `#[cfg(test)]` modules and `src/internal_tests.rs`, which Verus does not
  mount).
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

The script runs the trust audit, then Verus twice: once over the dependency-free
core (`types`, `block`) with `--no-cheating`, and once over the whole crate.
The second run cannot use `--no-cheating` because of the three trusted files;
the audit script stands in for it. Expected output ends with:

```text
twinpeaks trust audit OK (5 contracts pinned)
verification results:: 85 verified, 0 errors
verification results:: 589 verified, 0 errors
```

The counts change as code changes; what matters is `0 errors` on both lines.

To see what a given function guarantees, read its `ensures` clause in the
source. Rustdoc does not show these clauses.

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
| A redacted proof hides the pre-fork leaf count | for honest sessions: equal shape proved for any seed type, no cryptographic assumption; opacity of hidden hashes proved for symbolic seeds | — | one regression test |
| Trackers compact any prefix to one proof | proved for any seed type, no cryptographic assumption | proved: `full_proof` is accepted by the specification with the tracked root over the tracked history | yes |
| A tracker that follows its writer admits each of the writer's steps (`admit_step` returns `Advanced`, never a fallback) | — | proved, and the composition writer → `verify_proof` → tracker is machine-checked (`tracker::compose::step_then_admit`), for a tracker whose log is the writer's and whose stored seeds come from the writer's root seed, both kept by the step; in general, exactly when the step is contiguous, its seeds pass the checks and the specification accepts its extension witness | yes |
| A tracker's fallback says why (`Gap { needs_len }`, `Stale`, `Mismatch`) | — | proved: each reason is returned exactly when its condition holds (step ahead of the tracker, with `needs_len` the count at which it is contiguous; step behind it; contiguous but the seeds or the extension witness fail, or more adopted digests than the leaf index) | yes |
| A tracker that is behind catches up from its writer's compacted proof (`advance_from_proof` returns `Ok`) | — | proved, and the composition is machine-checked (`tracker::compose::catch_up`), for a tracker whose stored seeds come from the writer's root seed (kept by admitting that writer's steps and proofs) and whose log is a strict prefix of the writer's; in general, whenever the seeds agree and the specification accepts the proof over history ++ tail | yes |
| `Tracker::resume` succeeds on every full-tree proof that passed `verify_proof` with `IdentityResolver` | — | proved: `Ok` for every `Prefix` proof whose entry count is its span and that the specification accepts over its own entries with the token's root | yes |
| Trackers fold in only proofs that passed `verify_proof`, under the tracker's own domain and sequence | — | by construction (`Verified` token) and proved domain/sequence checks | yes |
| A tracker advances only over digests that are leaves of the signed tree, at their positions | — | proved: the specification accepts a proof revealing exactly the new digests with the signed root | yes |
| A writer signs the specification's root: its step proofs and full proofs are accepted by the specification | — | proved, for steps prepared on the writer itself, given the signature check `complete_step` performs | yes |
