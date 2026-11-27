/-
  =============================================================================
  Twin Peaks — Abstract Specification (Proof-Free)
  =============================================================================

  This file specifies *what* a redactable, compactable commit-sequence
  authentication scheme must do, with ZERO proof code and ZERO mention of how
  any particular construction (such as dyadic Merkle trees or GGM salt trees)
  implements it.

  A reader familiar with basic Lean 4 (`structure`, `inductive`, `Prop`) and
  the problem of authenticating commits on a causal DAG can read this file
  standalone to understand:

    1. The commit-DAG & author-sequence model (`CausalOrder`, `ValidSequence`).
    2. The abstract interface any authentication construction provides
       (`AuthScheme`: signing, stateless verification, keyless subsetting /
       redaction, keyless reunification, and non-blocking receiver tracking).
    3. The exact security and correctness properties every valid construction
       must satisfy (`SatisfiesSpec` and `CausalSpec`).

  To see how the concrete Twin Peaks construction implements and proves this
  specification, see `TwinPeaks/Impl/Refinement.lean`.
-/

namespace TwinPeaks.Spec

/-! ## 1. Commit DAGs and Author Sequences -/

/-- A strict, transitive, irreflexive causal ancestor relation on commits. -/
structure CausalOrder {Digest : Type} (anc : Digest → Digest → Prop) : Prop where
  irrefl : ∀ d, ¬ anc d d
  trans  : ∀ a b c, anc a b → anc b c → anc a c

/-- A commit subset `D` is downward-closed (ancestor-closed) if whenever `y ∈ D`
    and `x` is a causal ancestor of `y`, then `x ∈ D`.
    Forking a history at a set of heads always retains an ancestor-closed `D`. -/
def AncestorClosed {Digest : Type} (anc : Digest → Digest → Prop) (D : Digest → Prop) : Prop :=
  ∀ x y, D y → anc x y → D x

/-- Pairwise distinct list elements (`Nodup`, using only Lean 4 core). -/
inductive DistinctList {α : Type} : List α → Prop where
  | nil  : DistinctList []
  | cons : {x : α} → {xs : List α} → x ∉ xs → DistinctList xs → DistinctList (x :: xs)

/-- One entry in an author's logical signing sequence:
    - `isOwn = true`: a commit created directly by this writer session.
    - `isOwn = false`: an earlier same-author commit (e.g., from another device)
      adopted into this sequence before signing the next own commit. -/
structure SequenceEntry (Digest : Type) where
  isOwn  : Bool
  digest : Digest
  deriving DecidableEq, Repr

/-- The three sequence invariants maintained by every honest writer:
    - `s1_auth`: every entry is authored by `author`.
    - `s2_causal`: every own entry is causally strictly after all earlier entries.
    - `s3_nodup`: no commit digest appears twice in the same sequence. -/
structure ValidSequence {Digest PubKey : Type}
    (authorOf : Digest → PubKey)
    (anc : Digest → Digest → Prop)
    (author : PubKey)
    (seq : List (SequenceEntry Digest)) : Prop where
  s1_auth   : ∀ e ∈ seq, authorOf e.digest = author
  s2_causal : ∀ (i j : Nat) (hi : i < seq.length) (hj : j < seq.length),
    i < j → (seq[j]).isOwn = true → anc (seq[i]).digest (seq[j]).digest
  s3_nodup  : DistinctList (seq.map SequenceEntry.digest)

/-- Appending adopted same-author commits followed by one new own commit `c`. -/
def appendSequenceStep {Digest : Type}
    (seq : List (SequenceEntry Digest)) (adopted : List Digest) (c : Digest) :
    List (SequenceEntry Digest) :=
  seq ++ adopted.map (SequenceEntry.mk false) ++ [SequenceEntry.mk true c]

/-- Required causal-geometry properties of valid author sequences (independent
    of any cryptographic construction):
    - `fork_prefix`: for any ancestor-closed fork target `D`, if an own commit
      at position `j` survives in `D`, every earlier entry `i ≤ j` also survives.
    - `fragment_own_convex`: inside any fragment difference `D₂ \ D₁` of two
      ancestor-closed sets, the author's own commits form a convex interval.
    - `append_preserves_valid`: adopting fresh causal-ancestor commits of the
      same author before appending own commit `c` preserves `ValidSequence`. -/
structure CausalSpec : Prop where
  fork_prefix :
    ∀ {Digest PubKey : Type} {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
      {author : PubKey} {seq : List (SequenceEntry Digest)},
      ValidSequence authorOf anc author seq →
      ∀ {D : Digest → Prop}, AncestorClosed anc D →
      ∀ (i j : Nat) (hi : i < seq.length) (hj : j < seq.length),
        i ≤ j → (seq[j]).isOwn = true → D (seq[j]).digest → D (seq[i]).digest

  fragment_own_convex :
    ∀ {Digest PubKey : Type} {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
      {author : PubKey} {seq : List (SequenceEntry Digest)},
      ValidSequence authorOf anc author seq →
      ∀ {D₁ D₂ : Digest → Prop}, AncestorClosed anc D₁ → AncestorClosed anc D₂ →
      ∀ (i k j : Nat) (hi : i < seq.length) (hk : k < seq.length) (hj : j < seq.length),
        i < k → k < j →
        (seq[i]).isOwn = true → (seq[k]).isOwn = true → (seq[j]).isOwn = true →
        (D₂ (seq[i]).digest ∧ ¬ D₁ (seq[i]).digest) →
        (D₂ (seq[j]).digest ∧ ¬ D₁ (seq[j]).digest) →
        (D₂ (seq[k]).digest ∧ ¬ D₁ (seq[k]).digest)

  append_preserves_valid :
    ∀ {Digest PubKey : Type} {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
      (_ : CausalOrder anc) {author : PubKey} {seq : List (SequenceEntry Digest)},
      ValidSequence authorOf anc author seq →
      ∀ (adopted : List Digest) (c : Digest),
        authorOf c = author →
        (∀ e ∈ seq, anc e.digest c) →
        (∀ x ∈ adopted, authorOf x = author) →
        (∀ x ∈ adopted, anc x c) →
        (∀ x ∈ adopted, x ∉ seq.map SequenceEntry.digest) →
        DistinctList adopted →
        c ∉ seq.map SequenceEntry.digest →
        c ∉ adopted →
        ValidSequence authorOf anc author (appendSequenceStep seq adopted c)


/-! ## 2. Abstract Scheme Interface -/

/-- Outcome of admitting a single incoming step into a receiver's per-sequence
    tracker:
    - `advanced next`: the step extended the contiguous sequence cleanly.
    - `fallback state standaloneProof`: a gap, equivocation, or causal mismatch
      occurred; the tracker is left untouched and the commit is admitted via a
      standalone redacted proof so progress is never blocked. -/
inductive AdmissionOutcome (Tracker Proof : Type) where
  | advanced (next : Tracker)
  | fallback (unchanged : Tracker) (standaloneProof : Proof)

/-- Abstract record of an honest batch signed by `author` under `(domain, seqId)`.
    The batch covers contiguous sequence positions `[start, start + size)` and
    commits to `digestAt idx` with per-commit blinding secret `secretAt idx`. -/
structure HonestBatch (Domain Digest PubKey SeqId Secret : Type) where
  domain   : Domain
  author   : PubKey
  seqId    : SeqId
  start    : Nat
  size     : Nat
  digestAt : Nat → Digest
  secretAt : Nat → Secret

/-- An abstract redactable, compactable commit-sequence authentication scheme.

    Everything internal to the cryptographic construction (`Proof`, `Writer`,
    `Tracker`, `Secret`, `AdmitInput`, and secret derivability `CanDerive`) is
    kept opaque here. Any alternative construction with equivalent semantics can
    instantiate this exact interface. -/
structure AuthScheme (Domain Digest PubKey PrivKey SeqId : Type) where
  /-- Opaque proof authenticating a set of commit references of type `R`
      (e.g., `Digest` for standalone items or `Nat`/`Fin` slot indices in a bundle). -/
  Proof : Type → Type

  /-- Ephemeral local writer state for one signing sequence. -/
  Writer : Type
  /-- Number of commits authenticated so far by a writer. -/
  writerCount : Writer → Nat
  /-- Internal structural invariant maintained by `append`. -/
  WriterValid : Writer → Prop

  /-- Receiver-side per-sequence state used to compact consecutive commits. -/
  Tracker : Type
  /-- Number of contiguous commits tracked so far. -/
  trackerCount : Tracker → Nat
  /-- Internal invariant preserved across `.advanced` admissions. -/
  TrackerValid : Domain → PubKey → SeqId → Tracker → Prop
  /-- Scheme-specific side input supplied when admitting a single incoming step
      (e.g., adopted digests and step witnesses). -/
  AdmitInput : Type
  /-- Precondition identifying a step proof eligible for sequence-tracker ingestion. -/
  IsStepProof : {R : Type} → Proof R → Prop

  /-- Opaque per-commit blinding/authentication secret material (used to state
      redaction confidentiality without exposing GGM or tree internals). -/
  Secret : Type
  /-- Abstract adversary derivation relation: `CanDerive known target` means an
      adversary holding the secrets `known` can derive `target`. -/
  CanDerive : List Secret → Secret → Prop

  /-- Claimed author public key of a proof. -/
  proofAuthor : {R : Type} → Proof R → PubKey
  /-- Claimed writer sequence identifier of a proof. -/
  proofSeqId : {R : Type} → Proof R → SeqId
  /-- Claimed sequence interval `(start, size)` covered by a proof's batch. -/
  proofRange : {R : Type} → Proof R → Nat × Nat
  /-- Whether a proof is locked against further third-party reunification
      (must be `true` after redaction or fallback). -/
  isRedacted : {R : Type} → Proof R → Bool
  /-- All secret material carried inside a proof (empty or scoped to revealed
      commits when `isRedacted = true`). -/
  exposedSecrets : {R : Type} → Proof R → List Secret

  /-- **Stateless verification:** given an application `domain`, an untrusted
      proof, and a resolver `resolve : R → Digest`, returns `some revealed`
      listing the authenticated `(sequencePosition, ref)` pairs, or `none` if
      the proof is invalid. -/
  verify : {R : Type} → Domain → Proof R → (R → Digest) → Option (List (Nat × R))

  /-- **Incremental signing:** authenticate one new commit `d` under `(domain, sk, seqId)`,
      returning the updated writer state and a proof covering `d`. -/
  append : Domain → PrivKey → SeqId → Writer → Digest → Writer × Proof Digest

  /-- **Keyless subsetting / redaction:** given a proof, a resolver, a predicate
      `keep` choosing which sequence positions to keep, and `redact : Bool`
      (`true` for cryptographic history forking, `false` for boundary splitting
      across fragments), produce a proof covering only the kept positions —
      **without the author's private key**. -/
  slice : {R : Type} → Proof R → (R → Digest) → (Nat → Bool) → (redact : Bool) → Option (Proof R)

  /-- **Keyless reunification:** given a non-redacted (`isRedacted = false`)
      sliced proof and the complete ordered list of commit digests for its
      signed batch, reconstruct a single compact proof covering all of them —
      **without the author's private key**. -/
  reunite : {R : Type} → Proof R → List Digest → Option (Proof Digest)

  /-- **Non-blocking step admission:** ingest a verified incoming step proof
      at sequence index `k` into the receiver's `Tracker`, either advancing the
      tracker or falling back cleanly to a standalone redacted proof. -/
  admitStep : {R : Type} →
    Domain → PubKey → SeqId → Tracker → Nat → Digest →
    AdmitInput → Proof R → Bool → AdmissionOutcome Tracker (Proof R)

/-- Convenience boolean check: `verify` accepted the proof. -/
def AuthScheme.verifyOk {Domain Digest PubKey PrivKey SeqId R : Type}
    (S : AuthScheme Domain Digest PubKey PrivKey SeqId)
    (domain : Domain) (proof : S.Proof R) (resolve : R → Digest) : Bool :=
  (S.verify domain proof resolve).isSome


/-! ## 3. Required Security & Correctness Properties -/

/-- Complete specification contract for an `AuthScheme` relative to a log of
    honestly signed batches `honestLog`.

    Every property below is stated purely in terms of the abstract interface in
    `AuthScheme` — no Merkle trees, no GGM trees, no dyadic block arithmetic. -/
structure SatisfiesSpec {Domain Digest PubKey PrivKey SeqId : Type}
    (S : AuthScheme Domain Digest PubKey PrivKey SeqId)
    (honestLog : List (HonestBatch Domain Digest PubKey SeqId S.Secret)) : Prop where

  /-- **1. Unforgeability & Domain Separation:**
      If *any* untrusted proof passes `verify` under `domain`, it corresponds to
      a genuinely signed batch `b ∈ honestLog` with the exact same
      `(domain, author, seqId)`, and every revealed `(pos, ref)` resolves to
      `b.digestAt pos` within `[b.start, b.start + b.size)`.
      This rules out forgery, author substitution, cross-application replay,
      and cross-sequence replay. -/
  unforgeable_and_domain_separated :
    ∀ {R : Type} (domain : Domain) (proof : S.Proof R) (resolve : R → Digest)
      (revealed : List (Nat × R)),
      S.verify domain proof resolve = some revealed →
      ∃ b ∈ honestLog,
        b.domain = domain ∧
        b.author = S.proofAuthor proof ∧
        b.seqId = S.proofSeqId proof ∧
        b.start = (S.proofRange proof).1 ∧
        b.size = (S.proofRange proof).2 ∧
        ∀ pos ref, (pos, ref) ∈ revealed →
          b.start ≤ pos ∧ pos < b.start + b.size ∧ resolve ref = b.digestAt pos

  /-- **2. Incremental Signing Completeness:**
      Appending any commit `d` to a valid writer (below the sequence capacity
      bound `2^64`) advances `writerCount` by 1, preserves `WriterValid`, and
      emits a proof that passes stateless verification. -/
  append_complete :
    ∀ (domain : Domain) (sk : PrivKey) (seqId : SeqId) (w : S.Writer) (d : Digest),
      S.writerCount w + 1 < 2 ^ 64 →
      S.WriterValid w →
      let (w', proof) := S.append domain sk seqId w d
      S.writerCount w' = S.writerCount w + 1 ∧
      S.WriterValid w' ∧
      S.verifyOk domain proof id = true

  /-- **3. Keyless Subsetting & Fork Redaction Completeness:**
      For *any* verified proof and *any* predicate `keep` retaining at least one
      revealed position, `slice` ALWAYS succeeds without the author's private key
      and returns a proof that verifies for the exact filtered entries. -/
  slice_complete :
    ∀ {R : Type} (domain : Domain) (proof : S.Proof R) (resolve : R → Digest)
      (revealed : List (Nat × R)) (keep : Nat → Bool) (redact : Bool),
      S.verify domain proof resolve = some revealed →
      (revealed.filter (fun pr => keep pr.1)).isEmpty = false →
      ∃ out,
        S.slice proof resolve keep redact = some out ∧
        S.verify domain out resolve = some (revealed.filter (fun pr => keep pr.1))

  /-- **4. Redaction Locks Proofs:**
      Whenever `slice` runs with `redact = true`, the resulting proof is marked
      redacted (`isRedacted out = true`), permanently disabling future
      reunification. -/
  redact_locks_proof :
    ∀ {R : Type} (proof out : S.Proof R) (resolve : R → Digest) (keep : Nat → Bool),
      S.slice proof resolve keep true = some out →
      S.isRedacted out = true

  /-- **5. Redaction Confidentiality (Zero Leakage of Excluded Secrets):**
      For *any* verified proof with `isRedacted proof = true`, matching honest
      batch `b ∈ honestLog`: for every position `idx ∈ [b.start, b.start + b.size)`
      not among the revealed entries of `proof`, the blinding secret
      `b.secretAt idx` is **un-derivable** from `exposedSecrets proof`.
      Combined with (3) and (4), forking/redacting a proof leaks nothing that
      could reconstruct or test for redacted commits. -/
  redaction_confidential :
    ∀ {R : Type} (domain : Domain) (proof : S.Proof R) (resolve : R → Digest)
      (revealed : List (Nat × R)),
      S.verify domain proof resolve = some revealed →
      S.isRedacted proof = true →
      ∃ b ∈ honestLog,
        b.domain = domain ∧
        b.author = S.proofAuthor proof ∧
        b.seqId = S.proofSeqId proof ∧
        ∀ idx, b.start ≤ idx → idx < b.start + b.size →
          (∀ ref, (idx, ref) ∉ revealed) →
          ¬ S.CanDerive (S.exposedSecrets proof) (b.secretAt idx)

  /-- **6. Keyless Boundary-Slice Reunification:**
      Given any verified non-redacted (`isRedacted = false`) proof whose full
      batch of honest digests has been gathered (e.g., across fragments), a
      third party without any private key can call `reunite` to obtain a single
      compact proof that passes stateless verification. -/
  reunite_complete :
    ∀ {R : Type} (domain : Domain) (proof : S.Proof R) (resolve : R → Digest)
      (revealed : List (Nat × R)) (digests : List Digest),
      S.verify domain proof resolve = some revealed →
      S.isRedacted proof = false →
      digests.length = (S.proofRange proof).2 →
      (∀ b ∈ honestLog,
        b.domain = domain →
        b.author = S.proofAuthor proof →
        b.seqId = S.proofSeqId proof →
        b.start = (S.proofRange proof).1 →
        b.size = (S.proofRange proof).2 →
        ∀ (i : Nat) (hi : i < digests.length), digests[i] = b.digestAt (b.start + i)) →
      ∃ reunited,
        S.reunite proof digests = some reunited ∧
        S.verifyOk domain reunited id = true

  /-- **7. Non-Blocking Receiver Admission & Fallback Safety:**
      Ingesting any verified step proof at sequence index `k` into a valid
      `Tracker` never blocks:
      - on `.advanced next`, the tracker advances cleanly to `k + 1` while
        preserving `TrackerValid`;
      - on `.fallback out fbProof`, the tracker is strictly unchanged and
        `fbProof` is a verified, redacted standalone proof. -/
  admit_nonblocking_and_safe :
    ∀ {R : Type} (domain : Domain) (author : PubKey) (seqId : SeqId)
      (tracker : S.Tracker) (k : Nat) (c : Digest) (input : S.AdmitInput)
      (stepProof : S.Proof R) (causalChecksOk : Bool) (resolve : R → Digest),
      S.TrackerValid domain author seqId tracker →
      S.IsStepProof stepProof →
      S.verifyOk domain stepProof resolve = true →
      match S.admitStep domain author seqId tracker k c input stepProof causalChecksOk with
      | .advanced next =>
          S.trackerCount next = k + 1 ∧ S.TrackerValid domain author seqId next
      | .fallback out fbProof =>
          out = tracker ∧ S.isRedacted fbProof = true ∧ S.verifyOk domain fbProof resolve = true

end TwinPeaks.Spec
