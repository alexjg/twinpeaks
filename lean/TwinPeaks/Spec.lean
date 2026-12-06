/-
  =============================================================================
  Twin Peaks — Problem & Specification (Proof-Free)
  =============================================================================

  Suppose peers collaborate on a commit graph (DAG) where every commit has an
  author. Naive signature schemes force an unpleasant trade-off:

    • Signing every commit individually forever costs `O(N)` signatures.
    • Signing large bundles of commits costs `O(1)` signatures while history
      stays intact, but breaks as soon as a peer **forks** the graph at an
      earlier head and wants to discard everything after the fork — without
      holding the original authors' private signing keys, and without leaking
      the discarded commits.

  This file specifies *what* a compactable, redactable commit-authentication
  scheme must do, using **only basic Lean 4 and the commit-graph problem**:

    1. **Commit Graphs & Forks** (`CommitGraph`, `IsFork`, `CausalChain`).
    2. **The Scheme Interface** (`Scheme`: signing, stateless verification,
       receiver ingestion & single-proof compaction, keyless slicing/redaction,
       and keyless reunification of split fragments).
    3. **Security & Correctness Laws** (`SatisfiesSpec`), in two parts:
       - `SatisfiesAuthSpec`: authenticity and correctness, including the shape
         half of count hiding under redaction (`redaction_hides_count_shape`: a
         redacted proof's layout does not depend on how many commits its batch
         held within a power-of-two bucket). No law here mentions `CanDerive`.
       - `SatisfiesSecrecySpec`: what a holder of a redacted proof cannot derive
         (`redaction_confidential`, and the opacity half of count hiding,
         `redaction_hides_count_opaque`: every undisclosed digest is bound to a
         secret the holder cannot derive). These are *symbolic* guarantees (no
         probabilities): the count influences only values that depend on
         underivable secrets.
    4. **End-to-End Commit-Graph Forking** (`AuthenticatesGraph`,
       `ForkAuthenticated`, and `ForkRedactionSafe`, which adds secrecy).

  There are **zero proofs** and **zero cryptographic or tree internals** in this
  file. Lean proves in `TwinPeaks/Impl/Refinement.lean` (with zero `sorry`s and
  zero custom axioms) that the Twin Peaks construction satisfies every law here:
  `SatisfiesAuthSpec` for any seed type, assuming only that honest signatures
  verify, that hashing is injective (an idealisation of collision resistance),
  and that signatures cannot be forged; `ForkAuthenticated` for any seed type
  with no such assumption; `SatisfiesSecrecySpec` and `ForkRedactionSafe` in a
  symbolic model of seeds, under further assumptions on how honest writers
  derive their secrets.
-/

namespace TwinPeaks.Spec

/-! ## 1. Commit Graphs and Forks -/

/-- A causal commit graph (DAG):
    - `authorOf c` identifies the author of commit `c`.
    - `anc x y` means `x` is a strict causal ancestor of `y`. -/
structure CommitGraph (Author Commit : Type) where
  authorOf : Commit → Author
  anc      : Commit → Commit → Prop
  irrefl   : ∀ c, ¬ anc c c
  trans    : ∀ a b c, anc a b → anc b c → anc a c

namespace CommitGraph

variable {Author Commit : Type} (G : CommitGraph Author Commit)

/-- A predicate `inFork` defines a valid **fork** (downward-closed subgraph)
    if keeping a commit `y` also keeps every causal ancestor `x` of `y`. -/
def IsFork (inFork : Commit → Bool) : Prop :=
  ∀ x y, inFork y = true → G.anc x y → inFork x = true

/-- A sequence of commits is a **causal chain** when each earlier commit is a
    causal ancestor of every later commit (e.g., sequential edits in one session). -/
def CausalChain (commits : List Commit) : Prop :=
  commits.Pairwise G.anc

/-- Geometric law obeyed by **every** `CommitGraph` (proved in `Impl/Refinement.lean`):
    - Any fork cuts a causal chain cleanly into a single prefix (`take k`).
    - The difference `after \ before` between two forks (a storage fragment) cuts
      any causal chain into a single contiguous slice (`(drop start).take len`). -/
def ForkCutsChainCleanly : Prop :=
  (∀ commits inFork,
    G.CausalChain commits → G.IsFork inFork →
    ∃ k, commits.filter inFork = commits.take k) ∧
  (∀ commits before after,
    G.CausalChain commits → G.IsFork before → G.IsFork after →
    ∃ start len,
      commits.filter (fun c => after c && !before c) = (commits.drop start).take len)

end CommitGraph


/-! ## 2. Authentication Scheme Interface -/

/-- Outcome of a receiver ingesting an incoming single-commit proof:
    - `compacted next`: the commit arrived in order and folded into `next`.
    - `standalone fallback`: the commit arrived out of order (or from another
      session); `fallback` is a standalone redacted proof so sync never blocks. -/
inductive IngestResult (Tracker Proof : Type) where
  | compacted (next : Tracker)
  | standalone (fallback : Proof)

/-- Record of a batch of commits honestly signed by `author` in `domain`.

    Why is each commit paired with a `Secret`? If commits were hashed without
    random per-commit blinding secrets, anyone holding a redacted proof could
    still guess a low-entropy discarded commit and test whether its hash matches.
    Redacting a proof must erase every secret that could derive an excised
    commit's `Secret`.

    Why an optional `padding` secret? A batch may be signed as a structure with
    more positions than commits. If the unused positions were filled with public
    constants, a holder of a redacted proof could recompute the digests covering
    them and learn how many commits the batch held. `padding` is the secret (if
    any) that blinds every position past the last commit. -/
structure SignedBatch (Domain Author Commit Secret : Type) where
  domain  : Domain
  author  : Author
  entries : List (Commit × Secret)
  padding : Option Secret

/-- The ordered list of commits in a `SignedBatch`. -/
def SignedBatch.commits {Domain Author Commit Secret : Type}
    (b : SignedBatch Domain Author Commit Secret) : List Commit :=
  b.entries.map Prod.fst

/-- Operations of a compactable, redactable commit-authentication scheme.
    All internal representations (`Proof`, `Writer`, `Tracker`, `Secret`) are
    opaque here and constrained solely by `SatisfiesSpec` below. -/
structure Scheme (Domain Author SigningKey Commit : Type) where
  /-- Public `Author` identity corresponding to a private `SigningKey`. -/
  authorOfKey : SigningKey → Author

  -- Proofs & Stateless Verification --

  /-- Transferable certificate authenticating one or more `Commit`s by one `Author`. -/
  Proof : Type
  /-- Statelessly verify `proof` in application `domain`.
      Returns `some (author, commits)` if valid, or `none` if invalid. -/
  verify : Domain → Proof → Option (Author × List Commit)
  /-- `true` when `proof` is in constant-overhead compacted form (carrying zero
      auxiliary sibling hashes regardless of how many commits it covers). -/
  isCompact : Proof → Bool
  /-- `true` when `proof` has been redacted (secrets for excluded commits are
      erased and reunification is permanently disabled). -/
  isRedacted : Proof → Bool
  /-- `true` when `proof` still carries the batch seed material that a non-redacting slice
      (`slice … false`) retains, so it can be split into fragments that can later be reunited.
      Slicing with `redact = false` is only defined for such proofs. -/
  isSplittable : Proof → Bool

  -- Incremental Signing (Concurrent Writer Sessions) --

  /-- Fresh random seed for an independent writer session (no cross-tab state). -/
  SessionSeed : Type
  /-- Ephemeral local state of one writer session. -/
  Writer : Type
  /-- Start a fresh writer session from `seed`. -/
  newWriter : SessionSeed → Writer
  /-- Commits signed so far in this writer session, in order. -/
  writerCommits : Writer → List Commit
  /-- Incrementally sign one new commit, returning the updated `Writer` and a `Proof`. -/
  sign : Domain → SigningKey → Writer → Commit → Writer × Proof

  -- Receiver Ingestion & Compaction --

  /-- Receiver state for `(domain, author)` that folds sequential proofs from a
      writer session into one compact proof. -/
  Tracker : Domain → Author → Type
  /-- Start an empty receiver tracker for `author` in `domain`. -/
  newTracker : (domain : Domain) → (author : Author) → Tracker domain author
  /-- Commits folded into `tracker` so far, in order. -/
  trackedCommits : {domain : Domain} → {author : Author} → Tracker domain author → List Commit
  /-- Ingest a verified single-commit proof without blocking. -/
  ingest : {domain : Domain} → {author : Author} →
    Tracker domain author → Proof → IngestResult (Tracker domain author) Proof
  /-- Emit compacted proofs covering all `trackedCommits` (requires no private key). -/
  compact : {domain : Domain} → {author : Author} → Tracker domain author → List Proof

  -- Keyless Slicing, Fork Redaction, and Fragment Reunification --

  /-- Without any `SigningKey`, restrict `proof` to commits satisfying `keep`:
      - `redact = true` (forking / pruning history): erases secrets for excluded
        commits and permanently marks the resulting proof redacted.
      - `redact = false` (splitting across storage fragments): retains the batch
        seed so split fragments can later be reunited into one compact proof;
        only defined when `isSplittable proof`. -/
  slice : Proof → (keep : Commit → Bool) → (redact : Bool) → Option Proof
  /-- Without any `SigningKey`, reunite two non-redacted boundary slices of the
      same batch back into a single `isCompact` proof. -/
  reunite : Proof → Proof → Option Proof

  -- Blinding-Secret Model for Redaction Confidentiality --

  /-- Per-commit blinding secret / seed material. -/
  Secret : Type
  /-- All secret material carried inside `proof`. -/
  exposedSecrets : Proof → List Secret
  /-- `CanDerive known target` holds when an adversary given `known` can derive `target`. -/
  CanDerive : List Secret → Secret → Prop

  -- Count-Hiding Model for Redaction --

  /-- Public layout of a proof: everything about it except digest, secret,
      commit and signature values. -/
  Shape : Type
  /-- The layout of `proof`. -/
  shape : Proof → Shape
  /-- For each undisclosed digest that `proof` carries in place of hidden
      commits, the batch positions `[start, start + len)` it commits to
      (positions count commits in batch order, continuing past the last commit
      into unused positions). -/
  hiddenSpans : Proof → List (Nat × Nat)


namespace Scheme

variable {Domain Author SigningKey Commit : Type}
variable (S : Scheme Domain Author SigningKey Commit)

/-- `S.Authenticates domain proof author commits` means `proof` passes stateless
    verification in `domain` and attests that `author` signed `commits`. -/
def Authenticates (domain : Domain) (proof : S.Proof)
    (author : Author) (commits : List Commit) : Prop :=
  S.verify domain proof = some (author, commits)

/-- `S.AuthenticatesAll domain author proofs commits` means every proof in
    `proofs` verifies for `author` in `domain`, and their authenticated commit
    lists concatenate in order to `commits`. -/
inductive AuthenticatesAll (domain : Domain) (author : Author) :
    List S.Proof → List Commit → Prop where
  | nil  : AuthenticatesAll domain author [] []
  | cons : S.Authenticates domain p author cs →
           AuthenticatesAll domain author ps rest →
           AuthenticatesAll domain author (p :: ps) (cs ++ rest)

/-- Sign `commits` one by one in a fresh writer session and feed each emitted
    proof in order into a fresh receiver `Tracker`. -/
def streamSession (domain : Domain) (sk : SigningKey) (seed : S.SessionSeed)
    (commits : List Commit) : Option (S.Tracker domain (S.authorOfKey sk)) :=
  go (S.newWriter seed) (S.newTracker domain (S.authorOfKey sk)) commits
where
  go (w : S.Writer) (t : S.Tracker domain (S.authorOfKey sk)) :
      List Commit → Option (S.Tracker domain (S.authorOfKey sk))
    | [] => some t
    | c :: cs =>
      let (w', proof) := S.sign domain sk w c
      match S.ingest t proof with
      | .compacted t' => go w' t' cs
      | .standalone _ => none

/-- Keylessly fork and redact a list of `proofs` to keep only commits where
    `inFork c = true`, dropping proofs whose commits were all discarded. -/
def forkProofs (proofs : List S.Proof) (inFork : Commit → Bool) : List S.Proof :=
  proofs.filterMap fun p => S.slice p inFork true

end Scheme


/-! ## 3. Security and Correctness Specification

  The laws come in two parts:

  * `SatisfiesAuthSpec` — authenticity and correctness: unforgeability, signing, ingestion,
    compaction, slicing, irreversibility of redaction, reunification, and the shape half of count
    hiding. None of these mentions `CanDerive`, so they do not depend on how secrets are modelled.
    Twin Peaks satisfies them for any seed type (`Impl/Refinement.lean`,
    `twinPeaks_satisfies_auth`).
  * `SatisfiesSecrecySpec` — secrecy: what a holder of a redacted proof cannot derive. These laws
    are only as meaningful as the scheme's `CanDerive`; Twin Peaks satisfies them in a symbolic
    model where seeds are terms and deriving means applying the GGM functions
    (`twinPeaks_satisfies_secrecy`).

  `SatisfiesSpec` is both. -/

/-- Authenticity and correctness laws of a valid `Scheme` relative to `signedLog` (the log of
    batches genuinely signed by honest authors). No law here mentions `CanDerive`. -/
structure SatisfiesAuthSpec {Domain Author SigningKey Commit : Type}
    (S : Scheme Domain Author SigningKey Commit)
    (signedLog : List (SignedBatch Domain Author Commit S.Secret)) : Prop where

  /-- **1. Unforgeability & Domain Separation:**
      Every verified proof in `domain` authenticates a non-empty sublist of a
      batch genuinely signed by `author` in that exact `domain` — ruling out
      forgery, author impersonation, and cross-application replay. -/
  unforgeable :
    ∀ domain proof author commits,
      S.Authenticates domain proof author commits →
      commits ≠ [] ∧
      ∃ batch ∈ signedLog,
        batch.domain = domain ∧
        batch.author = author ∧
        commits.Sublist batch.commits

  /-- **2. Incremental Signing:**
      A fresh writer starts empty, and signing a commit `c` (up to `2^63`
      commits per 64-bit session) appends `c` and emits a proof for `[c]`. -/
  newWriter_empty :
    ∀ seed, S.writerCommits (S.newWriter seed) = []

  sign_complete :
    ∀ domain sk writer c,
      (S.writerCommits writer).length + 1 ≤ 2 ^ 63 →
      let (writer', proof) := S.sign domain sk writer c
      S.writerCommits writer' = S.writerCommits writer ++ [c] ∧
      S.Authenticates domain proof (S.authorOfKey sk) [c]

  /-- **3. Receiver Ingestion (In-Order Streaming & Out-of-Order Safety):**
      - A fresh tracker starts empty.
      - Proofs arriving in order from a writer session always fold into the
        tracker (`streamSession` succeeds).
      - Any verified single-commit proof — even out of order or from another
        session — never blocks: `ingest` either folds `c` into the tracker or
        emits a standalone redacted proof for `[c]`. -/
  newTracker_empty :
    ∀ domain author, S.trackedCommits (S.newTracker domain author) = []

  in_order_compacts :
    ∀ domain sk seed commits,
      commits.length ≤ 2 ^ 63 →
      ∃ tracker,
        S.streamSession domain sk seed commits = some tracker ∧
        S.trackedCommits tracker = commits

  ingest_nonblocking :
    ∀ {domain author} (tracker : S.Tracker domain author) proof c,
      S.Authenticates domain proof author [c] →
      match S.ingest tracker proof with
      | .compacted next =>
          S.trackedCommits next = S.trackedCommits tracker ++ [c]
      | .standalone fallback =>
          S.isRedacted fallback = true ∧
          S.Authenticates domain fallback author [c]

  /-- **4. Keyless Single-Proof Compaction:**
      At any point, `compact tracker` replaces `N` tracked commits with a **single**
      constant-hash (`isCompact`), non-redacted, splittable proof whenever
      `commits` is non-empty (and `[]` when empty), authenticating the exact
      tracked commits in order. -/
  compact_single :
    ∀ {domain author} (tracker : S.Tracker domain author),
      let commits := S.trackedCommits tracker
      let proofs  := S.compact tracker
      S.AuthenticatesAll domain author proofs commits ∧
      (∀ p ∈ proofs, S.isCompact p = true ∧ S.isRedacted p = false ∧ S.isSplittable p = true) ∧
      (commits ≠ [] → proofs.length = 1)

  /-- **5. Keyless Slicing:**
      Without any private key, slicing a valid proof by `keep` returns `none`
      when all of its commits are excluded, and otherwise — when redacting, or
      when the proof is splittable — returns a valid proof for the exact kept
      commits `commits.filter keep`. -/
  slice_empty :
    ∀ domain proof author commits keep redact,
      S.Authenticates domain proof author commits →
      commits.filter keep = [] →
      S.slice proof keep redact = none

  slice_complete :
    ∀ domain proof author commits keep redact,
      S.Authenticates domain proof author commits →
      commits.filter keep ≠ [] →
      (redact = true ∨ S.isSplittable proof = true) →
      ∃ sliced,
        S.slice proof keep redact = some sliced ∧
        S.Authenticates domain sliced author (commits.filter keep)

  /-- **6. Redaction Irreversibility:**
      Slicing with `redact = true` marks the output redacted, re-slicing never
      clears redaction, and redacted proofs can never be reunited. -/
  slice_redact_marks_redacted :
    ∀ proof keep out,
      S.slice proof keep true = some out → S.isRedacted out = true

  redaction_preserved :
    ∀ proof keep redact out,
      S.isRedacted proof = true → S.slice proof keep redact = some out → S.isRedacted out = true

  redacted_cannot_reunite :
    ∀ p₁ p₂,
      S.isRedacted p₁ = true ∨ S.isRedacted p₂ = true → S.reunite p₁ p₂ = none

  /-- **7. Keyless Fragment Splitting & Reunification:**
      If a compact, non-redacted proof is split across storage fragments using
      `redact = false`, any third party holding both halves (without the signing
      key) can reunite them back into a single compact proof for all `commits`. -/
  boundary_split_reunites :
    ∀ domain proof author commits inLeft leftProof rightProof,
      S.Authenticates domain proof author commits →
      S.isCompact proof = true →
      S.isRedacted proof = false →
      S.slice proof inLeft false = some leftProof →
      S.slice proof (fun c => !inLeft c) false = some rightProof →
      ∃ reunited,
        S.reunite leftProof rightProof = some reunited ∧
        S.isCompact reunited = true ∧
        S.isRedacted reunited = false ∧
        S.Authenticates domain reunited author commits

  /-- **8. Count Hiding Under Redaction, Shape Independence:**
      Compact the sessions of two trackers whose commit counts lie in the same
      power-of-two bucket `(2^k / 2, 2^k]` and redact both to the same kept
      positions (the two `keep` masks agree position by position, positions past
      a session's last commit counting as not kept). The redacted proofs have
      the same `shape`; only digest, secret, commit and signature values may
      differ. Together with `SatisfiesSecrecySpec.redaction_hides_count_opaque`
      this is count hiding: a redacted proof reveals nothing about how many
      commits its batch held beyond that bucket, except through values bound to
      secrets the holder cannot derive. -/
  redaction_hides_count_shape :
    ∀ {domain₁ domain₂ : Domain} {author₁ author₂ : Author}
        (tracker₁ : S.Tracker domain₁ author₁) (tracker₂ : S.Tracker domain₂ author₂)
        (keep₁ keep₂ : Commit → Bool) (k : Nat) (p₁ p₂ r₁ r₂ : S.Proof),
      let commits₁ := S.trackedCommits tracker₁
      let commits₂ := S.trackedCommits tracker₂
      commits₁.length ≤ 2 ^ k → 2 ^ k < 2 * commits₁.length →
      commits₂.length ≤ 2 ^ k → 2 ^ k < 2 * commits₂.length →
      (∀ i, (commits₁.map keep₁).getD i false = (commits₂.map keep₂).getD i false) →
      S.compact tracker₁ = [p₁] → S.compact tracker₂ = [p₂] →
      S.slice p₁ keep₁ true = some r₁ → S.slice p₂ keep₂ true = some r₂ →
      S.shape r₁ = S.shape r₂

/-- Secrecy laws of a valid `Scheme` relative to `signedLog`: what the holder of a redacted proof
    cannot derive. "Derive" is the scheme's own `CanDerive`; these laws are symbolic guarantees
    (there are no probabilities): they say which secrets are out of reach of the derivation
    relation, not that values built from them are indistinguishable. -/
structure SatisfiesSecrecySpec {Domain Author SigningKey Commit : Type}
    (S : Scheme Domain Author SigningKey Commit)
    (signedLog : List (SignedBatch Domain Author Commit S.Secret)) : Prop where

  /-- **9. Redaction Confidentiality:**
      - Any exposed secret is derivable (`canDerive_mem`), so `CanDerive` is not
        vacuous.
      - For a redacted proof, the blinding `secret` of every excluded commit
        (`c ∉ revealed`) cannot be derived from `exposedSecrets proof`. -/
  canDerive_mem :
    ∀ known s, s ∈ known → S.CanDerive known s

  redaction_confidential :
    ∀ domain proof author revealed,
      S.Authenticates domain proof author revealed →
      S.isRedacted proof = true →
      ∃ batch ∈ signedLog,
        batch.domain = domain ∧
        batch.author = author ∧
        ∀ c secret, (c, secret) ∈ batch.entries → c ∉ revealed →
          ¬ S.CanDerive (S.exposedSecrets proof) secret

  /-- **10. Count Hiding Under Redaction, Opacity:**
      Every undisclosed digest of a verified redacted proof commits to at least
      one batch position whose blinding secret cannot be derived from
      `exposedSecrets proof`: an excised commit's secret, or, past the last
      commit, the batch's `padding` secret. Together with
      `SatisfiesAuthSpec.redaction_hides_count_shape`, the count influences only
      values that depend on underivable secrets. -/
  redaction_hides_count_opaque :
    ∀ domain proof author revealed,
      S.Authenticates domain proof author revealed →
      S.isRedacted proof = true →
      ∃ batch ∈ signedLog,
        batch.domain = domain ∧
        batch.author = author ∧
        ∀ span ∈ S.hiddenSpans proof, ∃ i, span.1 ≤ i ∧ i < span.1 + span.2 ∧
          ((∃ c secret, batch.entries[i]? = some (c, secret) ∧
              ¬ S.CanDerive (S.exposedSecrets proof) secret) ∨
           (batch.entries.length ≤ i ∧
              ∃ pad, batch.padding = some pad ∧
                ¬ S.CanDerive (S.exposedSecrets proof) pad))

/-- Complete specification of a valid `Scheme` relative to `signedLog`: every authenticity,
    correctness and secrecy law. The two count-hiding fields `redaction_hides_count_shape` and
    `redaction_hides_count_opaque` are, conjoined, the single count-hiding law. -/
structure SatisfiesSpec {Domain Author SigningKey Commit : Type}
    (S : Scheme Domain Author SigningKey Commit)
    (signedLog : List (SignedBatch Domain Author Commit S.Secret)) : Prop
  extends SatisfiesAuthSpec S signedLog, SatisfiesSecrecySpec S signedLog


/-! ## 4. End-to-End Commit-Graph Forking & Redaction -/

/-- `AuthenticatesGraph S G domain proofs history` means `proofs` is a valid
    proof bundle for `history` on commit graph `G`:
    1. Every proof in `proofs` verifies in `domain`.
    2. Every commit `c ∈ history` is authenticated under `G.authorOf c`.
    3. No proof in `proofs` exposes commits outside `history`. -/
structure AuthenticatesGraph {Domain Author SigningKey Commit : Type}
    (S : Scheme Domain Author SigningKey Commit)
    (G : CommitGraph Author Commit)
    (domain : Domain)
    (proofs : List S.Proof)
    (history : List Commit) : Prop where
  all_valid   : ∀ p ∈ proofs, ∃ a cs, S.Authenticates domain p a cs
  covers_all  : ∀ c ∈ history, ∃ p ∈ proofs, ∃ cs,
                  S.Authenticates domain p (G.authorOf c) cs ∧ c ∈ cs
  within_hist : ∀ p ∈ proofs, ∀ a cs,
                  S.Authenticates domain p a cs → ∀ c ∈ cs, c ∈ history

/-- End-to-end authenticity when forking an authenticated commit graph `G` at any
    fork `inFork` (`G.IsFork inFork`). Calling `S.forkProofs proofs inFork` (with
    **no signing keys**):
    1. Authenticates the exact forked subgraph `history.filter inFork`.
    2. Marks every surviving proof redacted and permanently un-reunitable.
    Follows from `SatisfiesAuthSpec` alone. -/
def ForkAuthenticated {Domain Author SigningKey Commit : Type}
    (S : Scheme Domain Author SigningKey Commit) : Prop :=
  ∀ (G : CommitGraph Author Commit) (domain : Domain)
    (proofs : List S.Proof) (history : List Commit) (inFork : Commit → Bool),
    G.IsFork inFork →
    AuthenticatesGraph S G domain proofs history →
    let forked := S.forkProofs proofs inFork
    AuthenticatesGraph S G domain forked (history.filter inFork) ∧
    (∀ p ∈ forked, S.isRedacted p = true) ∧
    (∀ p₁ ∈ forked, ∀ p₂, S.reunite p₁ p₂ = none)

/-- End-to-end guarantee when forking an authenticated commit graph: `ForkAuthenticated`, and
    3. the fork leaks zero blinding secrets for any discarded commit (`inFork c = false`).
    Follows from `SatisfiesSpec`; the third part is a secrecy law. -/
def ForkRedactionSafe {Domain Author SigningKey Commit : Type}
    (S : Scheme Domain Author SigningKey Commit)
    (signedLog : List (SignedBatch Domain Author Commit S.Secret)) : Prop :=
  ForkAuthenticated S ∧
  ∀ (G : CommitGraph Author Commit) (domain : Domain)
    (proofs : List S.Proof) (history : List Commit) (inFork : Commit → Bool),
    G.IsFork inFork →
    AuthenticatesGraph S G domain proofs history →
    ∀ p ∈ S.forkProofs proofs inFork, ∃ batch ∈ signedLog,
      batch.domain = domain ∧
      ∀ c secret, (c, secret) ∈ batch.entries → inFork c = false →
        ¬ S.CanDerive (S.exposedSecrets p) secret

end TwinPeaks.Spec
