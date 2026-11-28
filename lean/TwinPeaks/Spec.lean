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
    2. **The Scheme Interface** (`Scheme`: one log per author and domain,
       written by successive sessions; stateless verification; receiver
       ingestion & compaction to a single proof; keyless slicing/redaction;
       keyless reunification of split fragments).
    3. **Security & Correctness Laws** (`SecretsUnique`, `SatisfiesSpec`).
    4. **End-to-End Commit-Graph Forking** (`AuthenticatesGraph`, `ForkRedactionSafe`).

  There are **zero proofs** and **zero cryptographic or tree internals** in this
  file. Lean proves in `TwinPeaks/Impl/Refinement.lean` (with zero `sorry`s and
  zero custom axioms) that the Twin Peaks construction satisfies every law here.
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
    - `standalone fallback`: the commit arrived out of order (or on another
      branch of the author's log); `fallback` is a standalone redacted proof so
      sync never blocks. -/
inductive IngestResult (Tracker Proof : Type) where
  | compacted (next : Tracker)
  | standalone (fallback : Proof)

/-- Record of a batch of commits honestly signed by `author` in `domain`: the
    commits one signature covers.

    Why is each commit paired with a `Secret`? If commits were hashed without
    random per-commit blinding secrets, anyone holding a redacted proof could
    still guess a low-entropy discarded commit and test whether its hash matches.
    Redacting a proof must erase every secret that could derive an excised
    commit's `Secret`. -/
structure SignedBatch (Domain Author Commit Secret : Type) where
  domain  : Domain
  author  : Author
  entries : List (Commit × Secret)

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

  -- Receiver Ingestion & Compaction --

  /-- Receiver state for `(domain, author)`: the author's log as far as it has
      been folded in. Any holder keeps one, the author's own devices included. -/
  Tracker : Domain → Author → Type
  /-- Start an empty receiver tracker for `author` in `domain`. -/
  newTracker : (domain : Domain) → (author : Author) → Tracker domain author
  /-- Commits folded into `tracker` so far, in order. -/
  trackedCommits : {domain : Domain} → {author : Author} → Tracker domain author → List Commit
  /-- Ingest a verified single-commit proof without blocking. -/
  ingest : {domain : Domain} → {author : Author} →
    Tracker domain author → Proof → IngestResult (Tracker domain author) Proof
  /-- Emit one compact proof covering all `trackedCommits`, or none when there
      are no commits (requires no private key). -/
  compact : {domain : Domain} → {author : Author} → Tracker domain author → List Proof

  -- Incremental Signing (One Log per Author and Domain, Many Sessions) --

  /-- Fresh randomness for one writer session. Sessions take turns extending
      the same log; a session's seed blinds only the commits it signs, so a
      restarted, restored or second writer starts a new session and never
      reuses a blinding secret. The seed is never persisted. -/
  SessionSeed : Type
  /-- Ephemeral local state of one writer session. -/
  Writer : Type
  /-- Start a writer session that continues the log held in `tracker`
      (`newTracker` for a new log). The writer needs no other persisted state. -/
  resume : {domain : Domain} → {author : Author} → Tracker domain author → SessionSeed → Writer
  /-- The log this writer extends: the resumed commits, then those it signed. -/
  writerCommits : Writer → List Commit
  /-- Incrementally sign one new commit, returning the updated `Writer` and a `Proof`. -/
  sign : Domain → SigningKey → Writer → Commit → Writer × Proof

  -- Keyless Slicing, Fork Redaction, and Fragment Reunification --

  /-- Without any `SigningKey`, restrict `proof` to commits satisfying `keep`:
      - `redact = true` (forking / pruning history): erases secrets for excluded
        commits and permanently marks the resulting proof redacted.
      - `redact = false` (splitting across storage fragments): keeps the slice
        reunitable with the proof's other slices into one compact proof. -/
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

/-- Resume the log held in `tracker` in a new session, sign `commits` one by
    one, and feed each emitted proof in order back into `tracker`. -/
def streamFrom (domain : Domain) (sk : SigningKey)
    (tracker : S.Tracker domain (S.authorOfKey sk)) (seed : S.SessionSeed)
    (commits : List Commit) : Option (S.Tracker domain (S.authorOfKey sk)) :=
  go (S.resume tracker seed) tracker commits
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


/-! ## 3. Security and Correctness Specification -/

/-- Every blinding secret blinds at most one commit, across everything honest
    authors signed. This is the assumption behind cross-fork confidentiality:
    if the author's log forks (a second writer, a clone, a restore), a secret
    reused at the same position on both branches would let anyone shown one
    branch test guesses about the other. Fresh session seeds satisfy it;
    secrets derived deterministically from the signing key do not. Only a
    running session cloned mid-flight can break it, and the conflicting
    signatures then expose the clone. -/
def SecretsUnique {Domain Author Commit Secret : Type}
    (signedLog : List (SignedBatch Domain Author Commit Secret)) : Prop :=
  ∀ b₁ ∈ signedLog, ∀ b₂ ∈ signedLog, ∀ c₁ c₂ secret,
    (c₁, secret) ∈ b₁.entries → (c₂, secret) ∈ b₂.entries → c₁ = c₂

/-- Complete specification of a valid `Scheme` relative to `signedLog` (the log
    of batches genuinely signed by honest authors). -/
structure SatisfiesSpec {Domain Author SigningKey Commit : Type}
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
      A resumed writer continues exactly the tracked log, and signing a commit
      `c` (up to `2^64 - 1` commits per log) appends `c` and emits a proof for
      `[c]`. -/
  resume_commits :
    ∀ {domain author} (tracker : S.Tracker domain author) seed,
      S.writerCommits (S.resume tracker seed) = S.trackedCommits tracker

  sign_complete :
    ∀ domain sk writer c,
      (S.writerCommits writer).length + 1 < 2 ^ 64 →
      let (writer', proof) := S.sign domain sk writer c
      S.writerCommits writer' = S.writerCommits writer ++ [c] ∧
      S.Authenticates domain proof (S.authorOfKey sk) [c]

  /-- **3. Receiver Ingestion (In-Order Streaming & Out-of-Order Safety):**
      - A fresh tracker starts empty.
      - A session resumed from a tracker extends that tracker's log: its proofs,
        arriving in order, always fold in (`streamFrom` succeeds). Sessions
        therefore never split the log.
      - Any verified single-commit proof — even out of order or from another
        branch — never blocks: `ingest` either folds `c` into the tracker or
        emits a standalone redacted proof for `[c]`. -/
  newTracker_empty :
    ∀ domain author, S.trackedCommits (S.newTracker domain author) = []

  in_order_compacts :
    ∀ domain sk (tracker : S.Tracker domain (S.authorOfKey sk)) seed commits,
      (S.trackedCommits tracker).length + commits.length < 2 ^ 64 →
      ∃ tracker',
        S.streamFrom domain sk tracker seed commits = some tracker' ∧
        S.trackedCommits tracker' = S.trackedCommits tracker ++ commits

  ingest_nonblocking :
    ∀ {domain author} (tracker : S.Tracker domain author) proof c,
      S.Authenticates domain proof author [c] →
      match S.ingest tracker proof with
      | .compacted next =>
          S.trackedCommits next = S.trackedCommits tracker ++ [c]
      | .standalone fallback =>
          S.isRedacted fallback = true ∧
          S.Authenticates domain fallback author [c]

  /-- **4. Keyless Compaction to One Proof:**
      At any point, `compact tracker` replaces all tracked commits — across
      every session that wrote them — with a **single** constant-overhead
      (`isCompact`) proof authenticating the exact tracked commits in order. -/
  compact_single :
    ∀ {domain author} (tracker : S.Tracker domain author),
      let commits := S.trackedCommits tracker
      let proofs  := S.compact tracker
      S.AuthenticatesAll domain author proofs commits ∧
      (∀ p ∈ proofs, S.isCompact p = true ∧ S.isRedacted p = false) ∧
      (commits = [] → proofs = []) ∧
      (commits ≠ [] → proofs.length = 1)

  /-- **5. Keyless Slicing:**
      Without any private key, slicing a valid proof by `keep` returns `none`
      when all of its commits are excluded, and otherwise returns a valid proof
      for the exact kept commits `commits.filter keep`. -/
  slice_empty :
    ∀ domain proof author commits keep redact,
      S.Authenticates domain proof author commits →
      commits.filter keep = [] →
      S.slice proof keep redact = none

  slice_complete :
    ∀ domain proof author commits keep redact,
      S.Authenticates domain proof author commits →
      commits.filter keep ≠ [] →
      ∃ sliced,
        S.slice proof keep redact = some sliced ∧
        S.Authenticates domain sliced author (commits.filter keep)

  /-- **6. Redaction Irreversibility & Confidentiality:**
      - Slicing with `redact = true` marks the output redacted, re-slicing never
        clears redaction, and redacted proofs can never be reunited.
      - Derivation behaves like a tree of secrets: anything known is derivable
        (`canDerive_mem`), knowing more never derives less (`canDerive_mono`),
        and each derived secret follows from a single known item
        (`canDerive_single`), so combining proofs reveals nothing new.
      - When secrets are unique, a redacted proof reveals no blinding secret of
        any commit it excludes (`c ∉ revealed`) — in any signed batch, on any
        branch of any author's log. -/
  slice_redact_marks_redacted :
    ∀ proof keep out,
      S.slice proof keep true = some out → S.isRedacted out = true

  redaction_preserved :
    ∀ proof keep redact out,
      S.isRedacted proof = true → S.slice proof keep redact = some out → S.isRedacted out = true

  redacted_cannot_reunite :
    ∀ p₁ p₂,
      S.isRedacted p₁ = true ∨ S.isRedacted p₂ = true → S.reunite p₁ p₂ = none

  canDerive_mem :
    ∀ known s, s ∈ known → S.CanDerive known s

  canDerive_mono :
    ∀ known known' s, (∀ k ∈ known, k ∈ known') →
      S.CanDerive known s → S.CanDerive known' s

  canDerive_single :
    ∀ known s, S.CanDerive known s → ∃ k ∈ known, S.CanDerive [k] s

  redaction_confidential :
    SecretsUnique signedLog →
    ∀ domain proof author revealed,
      S.Authenticates domain proof author revealed →
      S.isRedacted proof = true →
      ∀ batch ∈ signedLog, ∀ c secret,
        (c, secret) ∈ batch.entries → c ∉ revealed →
        ¬ S.CanDerive (S.exposedSecrets proof) secret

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

/-- End-to-end guarantee when forking an authenticated commit graph `G` at any
    fork `inFork` (`G.IsFork inFork`), provided blinding secrets are unique:
    Calling `S.forkProofs proofs inFork` (with **no signing keys**):
    1. Authenticates the exact forked subgraph `history.filter inFork`.
    2. Marks every surviving proof redacted and permanently un-reunitable.
    3. Leaks zero blinding secrets for any discarded commit (`inFork c = false`),
       even to a recipient holding **all** the forked proofs at once, and even
       for commits on other branches of an author's log. -/
def ForkRedactionSafe {Domain Author SigningKey Commit : Type}
    (S : Scheme Domain Author SigningKey Commit)
    (signedLog : List (SignedBatch Domain Author Commit S.Secret)) : Prop :=
  SecretsUnique signedLog →
  ∀ (G : CommitGraph Author Commit) (domain : Domain)
    (proofs : List S.Proof) (history : List Commit) (inFork : Commit → Bool),
    G.IsFork inFork →
    AuthenticatesGraph S G domain proofs history →
    let forked := S.forkProofs proofs inFork
    AuthenticatesGraph S G domain forked (history.filter inFork) ∧
    (∀ p ∈ forked, S.isRedacted p = true) ∧
    (∀ p₁ ∈ forked, ∀ p₂, S.reunite p₁ p₂ = none) ∧
    (∀ batch ∈ signedLog, ∀ c secret, (c, secret) ∈ batch.entries →
      inFork c = false → ¬ S.CanDerive (forked.flatMap S.exposedSecrets) secret)

end TwinPeaks.Spec
