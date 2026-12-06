/-
  Count hiding under redaction (§3.3, §8.1, §9): a symbolic guarantee.

  The model has no probabilities, so this file does not prove indistinguishability. It proves
  the two structural facts that the symbolic count-hiding claim rests on:

  - **Shape independence** (`sliceProof_redact_fullTree_shape_eq`): redacting two full-tree
    proofs of the same height but different leaf counts `n₁, n₂` to the same kept leaf positions
    yields proofs with the same `ProofShape` (height, `unwritten = 0`, no pad, `firstHidden`,
    `runLengths`, `seedMode`, seed count, hash count). Only hash, seed, entry and signature
    values may differ.
  - **Hidden-block geometry** (`parseRuns_hidden_not_in_cover`): every hidden block of a proof
    is disjoint from every revealed seed-cover block, so the GGM seeds a redacted proof exposes
    never cover a hidden position. `Refinement.lean` combines this with `SoundCrypto` and
    `SymbolicSeeds` to show, for symbolic seeds, that every hidden block covers an excised leaf
    whose salt, or a padding position whose pad, is not derivable
    (`redacted_hidden_blocks_blinded`).
-/
import TwinPeaks.Impl.Slicing

namespace TwinPeaks

/-! ### Proof Shape and Hidden Blocks -/

/-- Aligned blocks carried as hidden hashes by the runs starting at `pos`, in proof order: each
    hidden run `(true, c)` contributes `cover pos c`. -/
def hiddenRunBlocks : Nat → List (Bool × Nat) → List Peak
  | _, [] => []
  | pos, (true, c) :: rest => cover pos c ++ hiddenRunBlocks (pos + c) rest
  | pos, (false, c) :: rest => hiddenRunBlocks (pos + c) rest

/-- Aligned blocks whose GGM seeds a `SeedMode.revealed` proof carries: each revealed run
    `(false, c)` contributes `cover pos c`. -/
def revealedRunBlocks : Nat → List (Bool × Nat) → List Peak
  | _, [] => []
  | pos, (true, c) :: rest => revealedRunBlocks (pos + c) rest
  | pos, (false, c) :: rest => cover pos c ++ revealedRunBlocks (pos + c) rest

/-- The hidden blocks of a proof, paired in order with `proof.hashes` by verification. -/
def PeakProof.hiddenBlocks {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : List Peak :=
  hiddenRunBlocks 0 (expandRuns proof.firstHidden proof.runLengths)

/-- Public layout of a `PeakProof`: every field except hash, seed, entry and signature values
    (and the author / sequence identity). -/
structure ProofShape where
  height      : Nat
  unwritten   : Nat
  hasPad      : Bool
  firstHidden : Bool
  runLengths  : List Nat
  seedMode    : SeedMode
  numSeeds    : Nat
  numHashes   : Nat
  deriving DecidableEq, Repr

def PeakProof.shape {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : ProofShape :=
  { height      := proof.height
    unwritten   := proof.unwritten
    hasPad      := proof.pad.isSome
    firstHidden := proof.firstHidden
    runLengths  := proof.runLengths
    seedMode    := proof.seedMode
    numSeeds    := proof.seeds.length
    numHashes   := proof.hashes.length }

/-! ### Output Lengths of `emitOutputRuns` -/

/-- With `redact = true`, `emitOutputRuns` emits one hash per hidden block and one seed per
    revealed block: both counts depend only on the output runs. -/
theorem emitOutputRuns_redact_length {Seed SeqId Hash : Type}
    (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (recorded : List (Peak × Hash)) (coverSeeds : List (Peak × Seed))
    (pos : Nat) (runs : List (Bool × Nat)) (hs : List Hash) (ss : List Seed)
    (h : emitOutputRuns ggmLeft ggmRight sid recorded coverSeeds true pos runs = some (hs, ss)) :
    hs.length = (hiddenRunBlocks pos runs).length ∧
      ss.length = (revealedRunBlocks pos runs).length := by
  induction runs generalizing pos hs ss with
  | nil =>
    simp only [emitOutputRuns, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      simp only [emitOutputRuns] at h
      cases h1 : mapOption (lookupRecorded recorded) (cover pos c) with
      | none => rw [h1] at h; cases h
      | some hs₀ =>
        cases h2 : emitOutputRuns ggmLeft ggmRight sid recorded coverSeeds true (pos + c) tl with
        | none => rw [h1, h2] at h; cases h
        | some tail =>
          rcases tail with ⟨tH, tS⟩
          rw [h1, h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih (pos + c) tH tS h2 with ⟨ihH, ihS⟩
          refine ⟨?_, ?_⟩
          · simp [hiddenRunBlocks, mapOption_length _ _ _ h1, ihH]
          · simp [revealedRunBlocks, ihS]
    | false =>
      simp only [emitOutputRuns] at h
      cases h2 : emitOutputRuns ggmLeft ggmRight sid recorded coverSeeds true (pos + c) tl with
      | none => rw [h2] at h; cases h
      | some tail =>
        rcases tail with ⟨tH, tS⟩
        rw [h2] at h
        simp only [↓reduceIte] at h
        cases h1 : mapOption (deriveFromCover ggmLeft ggmRight sid coverSeeds) (cover pos c) with
        | none => rw [h1] at h; cases h
        | some ss₀ =>
          rw [h1] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases ih (pos + c) tH tS h2 with ⟨ihH, ihS⟩
          refine ⟨?_, ?_⟩
          · simp [hiddenRunBlocks, ihH]
          · simp [revealedRunBlocks, mapOption_length _ _ _ h1, ihS]

/-! ### Run Lists Are Determined by Their Kind Function -/

/-- The first position of a non-empty run list with positive lengths has the first run's kind. -/
theorem segKindAt_expandRuns_start (isHid : Bool) (lens : List Nat) (pos : Nat)
    (hpos : ∀ c ∈ lens, 1 ≤ c) :
    segKindAt pos pos (expandRuns isHid lens) = if lens = [] then none else some isHid := by
  cases lens with
  | nil => rfl
  | cons c rest =>
    have hc : 1 ≤ c := hpos c (List.mem_cons_self ..)
    have hin : pos ≤ pos ∧ pos < pos + c := by omega
    cases isHid <;> simp [expandRuns, segKindAt, hin]

/-- Two alternating run lists with positive lengths that classify every position identically
    are equal: `coalesceSegments` output is canonical. -/
theorem expandRuns_kind_unique :
    ∀ (l₁ l₂ : List Nat) (f₁ f₂ : Bool) (pos : Nat),
      (∀ c ∈ l₁, 1 ≤ c) → (∀ c ∈ l₂, 1 ≤ c) →
      (∀ idx, segKindAt pos idx (expandRuns f₁ l₁) = segKindAt pos idx (expandRuns f₂ l₂)) →
      l₁ = l₂ ∧ (l₁ ≠ [] → f₁ = f₂) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ f₁ f₂ pos _ hp₂ hk
    have h0 := hk pos
    rw [segKindAt_expandRuns_start f₂ l₂ pos hp₂] at h0
    cases l₂ with
    | nil => exact ⟨rfl, fun h => absurd rfl h⟩
    | cons _ _ => simp [expandRuns, segKindAt] at h0
  | cons c₁ t₁ ih =>
    intro l₂ f₁ f₂ pos hp₁ hp₂ hk
    have hc₁ : 1 ≤ c₁ := hp₁ c₁ (List.mem_cons_self ..)
    have hp₁t : ∀ c ∈ t₁, 1 ≤ c := fun c hc => hp₁ c (List.mem_cons_of_mem _ hc)
    have h0 := hk pos
    rw [segKindAt_expandRuns_start f₁ _ pos hp₁, segKindAt_expandRuns_start f₂ l₂ pos hp₂] at h0
    cases l₂ with
    | nil => simp at h0
    | cons c₂ t₂ =>
      have hc₂ : 1 ≤ c₂ := hp₂ c₂ (List.mem_cons_self ..)
      have hp₂t : ∀ c ∈ t₂, 1 ≤ c := fun c hc => hp₂ c (List.mem_cons_of_mem _ hc)
      simp only [List.cons_ne_nil, ↓reduceIte, Option.some.injEq] at h0
      subst h0
      -- Unfold one run on each side.
      have hk' : ∀ idx,
          (if pos ≤ idx ∧ idx < pos + c₁ then some f₁
            else segKindAt (pos + c₁) idx (expandRuns (!f₁) t₁)) =
          (if pos ≤ idx ∧ idx < pos + c₂ then some f₁
            else segKindAt (pos + c₂) idx (expandRuns (!f₁) t₂)) := by
        intro idx
        have := hk idx
        cases f₁ <;> simpa [expandRuns, segKindAt] using this
      have hceq : c₁ = c₂ := by
        rcases Nat.lt_trichotomy c₁ c₂ with hlt | heq | hgt
        · exfalso
          have h1 := hk' (pos + c₁)
          have hn1 : ¬ (pos ≤ pos + c₁ ∧ pos + c₁ < pos + c₁) := by omega
          have hy2 : pos ≤ pos + c₁ ∧ pos + c₁ < pos + c₂ := by omega
          rw [ite_eq_right hn1, ite_eq_left hy2, segKindAt_expandRuns_start _ _ _ hp₁t] at h1
          split at h1
          · cases h1
          · simp only [Option.some.injEq] at h1; cases f₁ <;> simp at h1
        · exact heq
        · exfalso
          have h1 := hk' (pos + c₂)
          have hn2 : ¬ (pos ≤ pos + c₂ ∧ pos + c₂ < pos + c₂) := by omega
          have hy1 : pos ≤ pos + c₂ ∧ pos + c₂ < pos + c₁ := by omega
          rw [ite_eq_left hy1, ite_eq_right hn2, segKindAt_expandRuns_start _ _ _ hp₂t] at h1
          split at h1
          · cases h1
          · simp only [Option.some.injEq] at h1; cases f₁ <;> simp at h1
      subst hceq
      have htail : ∀ idx, segKindAt (pos + c₁) idx (expandRuns (!f₁) t₁) =
          segKindAt (pos + c₁) idx (expandRuns (!f₁) t₂) := by
        intro idx
        by_cases hin : pos ≤ idx ∧ idx < pos + c₁
        · have hnone : ∀ t, (∀ c ∈ t, 1 ≤ c) →
              segKindAt (pos + c₁) idx (expandRuns (!f₁) t) = none := by
            intro t _
            cases hsk : segKindAt (pos + c₁) idx (expandRuns (!f₁) t) with
            | none => rfl
            | some v =>
              have := segKindAt_bounds _ _ _ v hsk
              omega
          rw [hnone t₁ hp₁t, hnone t₂ hp₂t]
        · have := hk' idx
          rw [ite_eq_right hin, ite_eq_right hin] at this
          exact this
      have := (ih t₂ (!f₁) (!f₁) (pos + c₁) hp₁t hp₂t htail).1
      exact ⟨by rw [this], fun _ => rfl⟩

/-! ### Redacting a Full-Tree Proof -/

/-- `partitionInputRuns` on a single revealed run succeeds only on exactly `n` entries, and then
    emits `partitionRevealedRun`'s unit segments. -/
theorem partitionInputRuns_single {DigestRef : Type} (keep : Nat → Bool) (n : Nat)
    (entries : List DigestRef) (segs : List (Bool × Nat)) (kept : List DigestRef)
    (h : partitionInputRuns keep 0 [(false, n)] entries = some (segs, kept)) :
    entries.length = n ∧ segs = (partitionRevealedRun keep 0 entries).1 := by
  simp only [partitionInputRuns] at h
  split at h
  · cases h
  · next hlen =>
    cases hd : entries.drop n with
    | nil =>
      rw [hd] at h
      simp only [partitionInputRuns, List.append_nil, Option.some.injEq, Prod.mk.injEq] at h
      have hlen' : entries.length = n := by
        have := List.length_drop (l := entries) (i := n)
        rw [hd] at this; simp at this; omega
      refine ⟨hlen', ?_⟩
      rw [← h.1, List.take_of_length_le (by omega)]
    | cons _ _ =>
      rw [hd] at h
      simp [partitionInputRuns] at h

/-- Unfold a successful `redact = true` slice into its run-level pipeline. -/
theorem sliceProof_redact_unfold {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (keep : Nat → Bool)
    (out : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (rev : List (Nat × DigestRef × Seed))
    (h : sliceProof ops proof resolve keep true = some (out, rev)) :
    headerChecksOk ops proof = true ∧
    ∃ segs0 kept fh rl recorded cov hs ss,
      partitionInputRuns keep 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries =
        some (segs0, kept) ∧
      coalesceSegments (if proof.unwritten > 0 then segs0 ++ [(true, proof.unwritten)] else segs0) =
        some (fh, rl) ∧
      emitOutputRuns ops.ggmLeft ops.ggmRight proof.seqId recorded cov true 0 (expandRuns fh rl) = some (hs, ss) ∧
      out.height = proof.height ∧ out.unwritten = 0 ∧ out.pad = none ∧
      out.firstHidden = fh ∧ out.runLengths = rl ∧ out.seedMode = .revealed ∧
      out.seeds = ss ∧ out.hashes = hs := by
  unfold sliceProof at h
  by_cases h1 : (!headerChecksOk ops proof) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  · have hhdr : headerChecksOk ops proof = true := by simpa using h1
    refine ⟨hhdr, ?_⟩
    simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and] at h
    cases h3 : wideCoverForProof proof with
    | none => rw [h3] at h; cases h
    | some wcP =>
      rw [h3] at h; dsimp only at h
      cases h4 : parseRuns ops proof.seqId resolve wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
      | none => rw [h4] at h; cases h
      | some parsed =>
        rw [h4] at h; dsimp only at h
        by_cases h5 : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
        · simp only [h5, ↓reduceIte] at h; cases h
        · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
          cases h6 : partitionInputRuns keep 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries with
          | none => rw [h6] at h; cases h
          | some pt =>
            rw [h6] at h; dsimp only at h
            by_cases h7 : pt.2.isEmpty = true
            · simp only [h7, ↓reduceIte] at h; cases h
            · simp only [h7, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at h
              cases h8 : coalesceSegments (if proof.unwritten > 0 then pt.1 ++ [(true, proof.unwritten)] else pt.1) with
              | none =>
                rw [show (decide (proof.unwritten > 0)) = decide (proof.unwritten > 0) from rfl] at h
                simp only [decide_eq_true_eq] at h
                rw [h8] at h; cases h
              | some cs =>
                simp only [decide_eq_true_eq] at h
                rw [h8] at h; dsimp only at h
                cases h9 : emitOutputRuns ops.ggmLeft ops.ggmRight proof.seqId
                    (feedBlocksTracked ops.hashNode [] [] (parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten)).2
                    parsed.revealedCover true 0 (expandRuns cs.1 cs.2) with
                | none => rw [h9] at h; cases h
                | some em =>
                  rw [h9] at h; dsimp only at h
                  injection h with hp
                  injection hp with heq _
                  subst heq
                  exact ⟨pt.1, pt.2, cs.1, cs.2, _, _, em.1, em.2, rfl, h8, h9,
                    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Segments built when redacting a single revealed run of `n` entries followed by `u` padding
    leaves: positive, and position `idx` is hidden iff it is not kept or lies in `[n, n + u)`. -/
theorem fullTree_redact_segs_kind {DigestRef : Type} (keep : Nat → Bool)
    (entries : List DigestRef) (n u : Nat) (hlen : entries.length = n) :
    let segs0 := (partitionRevealedRun keep 0 entries).1
    let segs := if u > 0 then segs0 ++ [(true, u)] else segs0
    (∀ s ∈ segs, 1 ≤ s.2) ∧
      ∀ idx, segKindAt 0 idx segs =
        if idx < n then some (!keep idx) else if idx < n + u then some true else none := by
  intro segs0 segs
  rcases partitionRevealedRun_spec keep 0 entries with ⟨htot, hpos, hkind, _⟩
  rw [hlen] at htot
  have htot0 : segTotal segs0 = n := htot
  have hk0 : ∀ idx, segKindAt 0 idx segs0 =
      if idx < n then some (!keep idx) else none := by
    intro idx
    by_cases hi : idx < n
    · have := hkind idx (by omega)
      simp only [Nat.zero_add] at this
      simp only [hi, ↓reduceIte]
      exact this
    · simp only [hi, ↓reduceIte]
      cases hsk : segKindAt 0 idx segs0 with
      | none => rfl
      | some v =>
        have := segKindAt_bounds 0 idx segs0 v hsk
        omega
  by_cases hu : u > 0
  · have hsegs : segs = segs0 ++ [(true, u)] := by simp [segs, hu]
    rw [hsegs]
    refine ⟨?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with h | h
      · exact hpos s h
      · rw [List.mem_singleton.mp h]; exact hu
    · intro idx
      rw [segKindAt_append, htot]
      by_cases hi : idx < n
      · have hc : 0 ≤ idx ∧ idx < 0 + n := by omega
        rw [ite_eq_left hc, hk0 idx]
        simp [hi]
      · have hc : ¬ (0 ≤ idx ∧ idx < 0 + n) := by omega
        rw [ite_eq_right hc]
        simp only [hi, ↓reduceIte, segKindAt, Nat.zero_add]
        by_cases hj : idx < n + u
        · have : n ≤ idx ∧ idx < n + u := by omega
          simp [this]
        · have : ¬ (n ≤ idx ∧ idx < n + u) := by omega
          simp [hj]
  · have hu0 : u = 0 := by omega
    have hsegs : segs = segs0 := by simp [segs, hu]
    rw [hsegs]
    refine ⟨hpos, ?_⟩
    intro idx
    rw [hk0 idx, hu0, Nat.add_zero]
    by_cases hi : idx < n <;> simp [hi]

/-- **Shape Independence of Redaction (full-tree proofs):**
    Redact two full-tree proofs (one revealed run of `nA`, resp. `nB`, leaves, then
    `2^H - n` padding leaves) of the **same height** to the same kept leaf positions. The two
    redacted proofs agree on every structural field: height, `unwritten = 0`, no pad,
    `firstHidden`, `runLengths`, `seedMode`, seed count and hash count. -/
theorem sliceProof_redact_fullTree_shape_eq
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (PA PB : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolveA resolveB : DigestRef → Digest) (keepA keepB : Nat → Bool) (nA nB : Nat)
    (hfhA : PA.firstHidden = false) (hrlA : PA.runLengths = [nA])
    (huwA : PA.unwritten = 2 ^ PA.height - nA)
    (hfhB : PB.firstHidden = false) (hrlB : PB.runLengths = [nB])
    (huwB : PB.unwritten = 2 ^ PB.height - nB)
    (hH : PA.height = PB.height)
    (hkeep : ∀ i, (decide (i < nA) && keepA i) = (decide (i < nB) && keepB i))
    (rA rB : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (revA revB : List (Nat × DigestRef × Seed))
    (hA : sliceProof ops PA resolveA keepA true = some (rA, revA))
    (hB : sliceProof ops PB resolveB keepB true = some (rB, revB)) :
    rA.shape = rB.shape ∧ rA.unwritten = 0 ∧ rA.pad = none ∧ rB.unwritten = 0 ∧ rB.pad = none := by
  rcases sliceProof_redact_unfold ops PA resolveA keepA rA revA hA with
    ⟨hhdrA, segsA, keptA, fhA, rlA, recA, covA, hsA, ssA, hpA, hcA, heA,
      hHA, huA, hpadA, hfA, hrA, hmA, hsdA, hhsA⟩
  rcases sliceProof_redact_unfold ops PB resolveB keepB rB revB hB with
    ⟨hhdrB, segsB, keptB, fhB, rlB, recB, covB, hsB, ssB, hpB, hcB, heB,
      hHB, huB, hpadB, hfB, hrB, hmB, hsdB, hhsB⟩
  -- Header: `n ≤ 2^H`.
  have hsumA := (headerChecksOk_unpack ops PA hhdrA).2.2.2.2.2.1
  have hsumB := (headerChecksOk_unpack ops PB hhdrB).2.2.2.2.2.1
  rw [hrlA, huwA] at hsumA
  rw [hrlB, huwB] at hsumB
  have hsA' : nA = 2 ^ PA.height - (2 ^ PA.height - nA) := by
    have : sumLengths [nA] = nA := by simp [sumLengths]
    rw [this] at hsumA; exact hsumA
  have hsB' : nB = 2 ^ PB.height - (2 ^ PB.height - nB) := by
    have : sumLengths [nB] = nB := by simp [sumLengths]
    rw [this] at hsumB; exact hsumB
  have hnA : nA ≤ 2 ^ PA.height := by
    generalize 2 ^ PA.height = X at hsA' ⊢; omega
  have hnB : nB ≤ 2 ^ PB.height := by
    generalize 2 ^ PB.height = X at hsB' ⊢; omega
  -- One revealed run on each side.
  have hrunsA : expandRuns PA.firstHidden PA.runLengths = [(false, nA)] := by rw [hfhA, hrlA]; rfl
  have hrunsB : expandRuns PB.firstHidden PB.runLengths = [(false, nB)] := by rw [hfhB, hrlB]; rfl
  rw [hrunsA] at hpA
  rw [hrunsB] at hpB
  rcases partitionInputRuns_single keepA nA PA.entries segsA keptA hpA with ⟨hlenA, rfl⟩
  rcases partitionInputRuns_single keepB nB PB.entries segsB keptB hpB with ⟨hlenB, rfl⟩
  rcases fullTree_redact_segs_kind keepA PA.entries nA PA.unwritten hlenA with ⟨hposA, hkA⟩
  rcases fullTree_redact_segs_kind keepB PB.entries nB PB.unwritten hlenB with ⟨hposB, hkB⟩
  -- Coalescing is canonical: recover the kind function of the output runs.
  have hneA : (if PA.unwritten > 0 then (partitionRevealedRun keepA 0 PA.entries).1 ++
      [(true, PA.unwritten)] else (partitionRevealedRun keepA 0 PA.entries).1) ≠ [] := by
    intro h0; rw [h0] at hcA; cases hcA
  have hneB : (if PB.unwritten > 0 then (partitionRevealedRun keepB 0 PB.entries).1 ++
      [(true, PB.unwritten)] else (partitionRevealedRun keepB 0 PB.entries).1) ≠ [] := by
    intro h0; rw [h0] at hcB; cases hcB
  rcases coalesceSegments_spec _ hneA hposA with ⟨fhA', rlA', hcA', hrlneA, hrlposA, _, hkindA⟩
  rcases coalesceSegments_spec _ hneB hposB with ⟨fhB', rlB', hcB', _, hrlposB, _, hkindB⟩
  rw [hcA] at hcA'
  rw [hcB] at hcB'
  simp only [Option.some.injEq, Prod.mk.injEq] at hcA' hcB'
  rcases hcA' with ⟨rfl, rfl⟩
  rcases hcB' with ⟨rfl, rfl⟩
  have hsizeA : nA + PA.unwritten = 2 ^ PA.height := by omega
  have hsizeB : nB + PB.unwritten = 2 ^ PA.height := by rw [hH]; omega
  have hkinds : ∀ idx, segKindAt 0 idx (expandRuns fhA rlA) = segKindAt 0 idx (expandRuns fhB rlB) := by
    intro idx
    rw [hkindA, hkindB, hkA, hkB, hsizeA, hsizeB]
    have hk := hkeep idx
    by_cases ha : idx < nA <;> by_cases hb : idx < nB
    · simp only [ha, hb, decide_true, Bool.true_and] at hk
      simp [ha, hb, hk]
    · simp only [ha, hb, decide_true, decide_false, Bool.true_and, Bool.false_and] at hk
      have : idx < 2 ^ PA.height := by omega
      simp [ha, hb, hk, this]
    · simp only [ha, hb, decide_true, decide_false, Bool.true_and, Bool.false_and] at hk
      have : idx < 2 ^ PA.height := by omega
      simp [ha, hb, ← hk, this]
    · simp [ha, hb]
  rcases expandRuns_kind_unique rlA rlB fhA fhB 0 hrlposA hrlposB hkinds with ⟨rfl, hfeq⟩
  have hfeq' := hfeq hrlneA
  subst hfeq'
  -- Output hash and seed counts depend only on the output runs.
  rcases emitOutputRuns_redact_length _ _ _ _ _ 0 _ _ _ heA with ⟨hlhA, hlsA⟩
  rcases emitOutputRuns_redact_length _ _ _ _ _ 0 _ _ _ heB with ⟨hlhB, hlsB⟩
  refine ⟨?_, huA, hpadA, huB, hpadB⟩
  simp only [PeakProof.shape, hHA, hHB, hH, huA, huB, hpadA, hpadB, hfA, hfB, hrA, hrB, hmA, hmB,
    hsdA, hsdB, hhsA, hhsB, hlhA, hlhB, hlsA, hlsB]

/-! ### Hidden Blocks Never Meet Revealed Seed Covers -/

/-- Hidden blocks of the runs at `pos` are aligned and lie in `[pos, pos + segTotal runs)`. -/
theorem hiddenRunBlocks_bounds (pos : Nat) (runs : List (Bool × Nat)) (b : Peak)
    (hb : b ∈ hiddenRunBlocks pos runs) :
    b.Aligned ∧ pos ≤ b.p ∧ b.endExcl ≤ pos + segTotal runs := by
  induction runs generalizing pos with
  | nil => cases hb
  | cons hd tl ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      simp only [hiddenRunBlocks, List.mem_append] at hb
      rcases hb with hc | ht
      · have := (cover_validTiling pos c).mem_bounds hc
        simp only [segTotal]; exact ⟨this.1, this.2.1, by omega⟩
      · have := ih (pos + c) ht
        simp only [segTotal]; exact ⟨this.1, by omega, by omega⟩
    | false =>
      simp only [hiddenRunBlocks] at hb
      have := ih (pos + c) hb
      simp only [segTotal]; exact ⟨this.1, by omega, by omega⟩

/-- Every revealed seed-cover block produced by `parseRuns` at `pos` lies in a revealed run, inside
    `[pos, pos + segTotal runs)`. -/
theorem parseRuns_revealedCover_bounds
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest) (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat)) (seeds : List Seed) (hashes : List Hash)
    (entries : List DigestRef) (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops sid resolve wideCover pos runs seeds hashes entries = some parsed) :
    ∀ b s, (b, s) ∈ parsed.revealedCover → pos ≤ b.p ∧ b.endExcl ≤ pos + segTotal runs := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    simp only [parseRuns, Option.some.injEq] at hp
    subst hp
    intro b s hm; cases hm
  | cons hd tl ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      · cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl seeds
            (hashes.drop (cover pos c).length) entries with
        | none => rw [hrec] at hp; cases hp
        | some tail =>
          rw [hrec] at hp
          simp only [Option.some.injEq] at hp
          subst hp
          intro b s hm
          have := ih (pos + c) _ _ _ tail hrec b s hm
          simp only [segTotal]; omega
    | false =>
      simp only [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => rw [hobs] at hp; cases hp
      | some bp =>
        rcases bp with ⟨bSeeds, remSeeds⟩
        rw [hobs] at hp
        dsimp only at hp
        split at hp
        · cases hp
        · cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl remSeeds hashes (entries.drop c) with
          | none => rw [hrec] at hp; cases hp
          | some tail =>
            rw [hrec] at hp
            simp only [Option.some.injEq] at hp
            subst hp
            intro b s hm
            rcases List.mem_append.mp hm with hcur | htl
            · have hb := (cover_validTiling pos c).mem_bounds (List.of_mem_zip hcur).1
              simp only [segTotal]; omega
            · have := ih (pos + c) _ _ _ tail hrec b s htl
              simp only [segTotal]; omega

/-- **Hidden blocks are disjoint from revealed seed covers:** no seed-cover block of `parseRuns`
    contains the first position of any hidden block of the same runs. -/
theorem parseRuns_hidden_not_in_cover
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest) (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat)) (seeds : List Seed) (hashes : List Hash)
    (entries : List DigestRef) (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops sid resolve wideCover pos runs seeds hashes entries = some parsed) :
    ∀ b ∈ hiddenRunBlocks pos runs, ∀ b' s, (b', s) ∈ parsed.revealedCover →
      ¬ b'.ContainsIndex b.p := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil => intro b hb; cases hb
  | cons hd tl ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      · cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl seeds
            (hashes.drop (cover pos c).length) entries with
        | none => rw [hrec] at hp; cases hp
        | some tail =>
          rw [hrec] at hp
          simp only [Option.some.injEq] at hp
          subst hp
          intro b hb b' s hm hcont
          simp only [hiddenRunBlocks, List.mem_append] at hb
          rcases hb with hcur | htl
          · -- `b` lies in this hidden run, `b'` strictly after it.
            have hbb := (cover_validTiling pos c).mem_bounds hcur
            have hb' := parseRuns_revealedCover_bounds ops sid resolve wideCover (pos + c) tl seeds _ entries
              tail hrec b' s hm
            have := b.size_pos
            dsimp [Peak.ContainsIndex, Peak.endExcl] at hcont hbb
            omega
          · exact ih (pos + c) _ _ _ tail hrec b htl b' s hm hcont
    | false =>
      simp only [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => rw [hobs] at hp; cases hp
      | some bp =>
        rcases bp with ⟨bSeeds, remSeeds⟩
        rw [hobs] at hp
        dsimp only at hp
        split at hp
        · cases hp
        · cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl remSeeds hashes (entries.drop c) with
          | none => rw [hrec] at hp; cases hp
          | some tail =>
            rw [hrec] at hp
            simp only [Option.some.injEq] at hp
            subst hp
            intro b hb b' s hm hcont
            simp only [hiddenRunBlocks] at hb
            rcases List.mem_append.mp hm with hcur | htl
            · -- `b'` lies in this revealed run, `b` strictly after it.
              have hb' := (cover_validTiling pos c).mem_bounds (List.of_mem_zip hcur).1
              have hbb := hiddenRunBlocks_bounds (pos + c) tl b hb
              dsimp [Peak.ContainsIndex, Peak.endExcl] at hcont hb'
              omega
            · exact ih (pos + c) _ _ _ tail hrec b hb b' s htl hcont

/-- Every `(hidden block, hash)` pair of the runs at `pos` is one of the blocks `parseRuns` feeds
    to the Merkle fold. -/
theorem parseRuns_hidden_mem_blocks
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest) (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat)) (seeds : List Seed) (hashes : List Hash)
    (entries : List DigestRef) (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops sid resolve wideCover pos runs seeds hashes entries = some parsed) :
    ∀ bx ∈ (hiddenRunBlocks pos runs).zip hashes, bx ∈ parsed.blocks := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil => intro bx hm; simp [hiddenRunBlocks] at hm
  | cons hd tl ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      · next hlen =>
        cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl seeds
            (hashes.drop (cover pos c).length) entries with
        | none => rw [hrec] at hp; cases hp
        | some tail =>
          rw [hrec] at hp
          simp only [Option.some.injEq] at hp
          subst hp
          intro bx hm
          have hsplit : hashes = hashes.take (cover pos c).length ++ hashes.drop (cover pos c).length :=
            (List.take_append_drop _ _).symm
          rw [hsplit] at hm
          simp only [hiddenRunBlocks] at hm
          rw [List.zip_append (by rw [List.length_take]; omega)] at hm
          rcases List.mem_append.mp hm with hcur | htl
          · exact List.mem_append_left _ hcur
          · exact List.mem_append_right _ (ih (pos + c) _ _ _ tail hrec bx htl)
    | false =>
      simp only [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => rw [hobs] at hp; cases hp
      | some bp =>
        rcases bp with ⟨bSeeds, remSeeds⟩
        rw [hobs] at hp
        dsimp only at hp
        split at hp
        · cases hp
        · cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl remSeeds hashes (entries.drop c) with
          | none => rw [hrec] at hp; cases hp
          | some tail =>
            rw [hrec] at hp
            simp only [Option.some.injEq] at hp
            subst hp
            intro bx hm
            simp only [hiddenRunBlocks] at hm
            exact List.mem_append_right _ (ih (pos + c) _ _ _ tail hrec bx hm)

/-! ### Secret Inputs of a Padded Subtree Hash -/

/-- Secret inputs of the symbolic hash term `padTreeHash pad n t`, read off the same recursion:
    the salt of every written leaf it feeds to `hashLeaf`, and `pad` for every padding block it
    feeds to `hashUnwritten`. A holder who cannot derive one of these cannot recompute the hash. -/
def padTreeInputs {Digest Seed : Type} (pad : Seed) (n : Nat) :
    {h p : Nat} → DyadicTree (Digest × Seed) h p → List Seed
  | 0, p, .leaf _ v => if n ≤ p then [pad] else [v.2]
  | _ + 1, p, .node l r => if n ≤ p then [pad] else padTreeInputs pad n l ++ padTreeInputs pad n r

/-- The input at a subtree's first position: `pad` if it is a padding position, otherwise the salt
    of the written leaf there. -/
theorem padTreeInputs_first {Digest Seed : Type} (pad : Seed) (n : Nat) {h p : Nat}
    (t : DyadicTree (Digest × Seed) h p) :
    (n ≤ p → pad ∈ padTreeInputs pad n t) ∧
      (p < n → ∃ v, (p, v) ∈ treeLeaves t ∧ v.2 ∈ padTreeInputs pad n t) := by
  induction t with
  | leaf p₀ v =>
    refine ⟨fun hle => by simp [padTreeInputs, hle], fun hlt => ⟨v, by simp [treeLeaves], ?_⟩⟩
    have : ¬ n ≤ p₀ := by omega
    simp [padTreeInputs, this]
  | @node h' p' l r ihl _ =>
    refine ⟨fun hle => by simp [padTreeInputs, hle], fun hlt => ?_⟩
    rcases ihl.2 hlt with ⟨v, hv, hin⟩
    have : ¬ n ≤ p' := by omega
    exact ⟨v, List.mem_append_left _ hv, by simp only [padTreeInputs, this, ↓reduceIte]; exact List.mem_append_left _ hin⟩

end TwinPeaks
