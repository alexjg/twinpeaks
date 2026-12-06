/-
  §8.1 Third-party Run-Interval Slicing & Redaction (`sliceProof`) for Plain Merkle Trees:
  - `O(|entries| + |hashes| + height)` run-interval partitioning (never `O(2^height)`),
  - Step 1 replays `[0, n)` AND the blinded padding blocks `U(pad, h, p)` of `[n, 2^height)` into
    `feedBlocksTracked`,
  - When `redact = true`, appends `(true, unwritten)` so excised commits and unwritten padding
    coalesce into one hidden suffix (`unwritten = 0`, `pad = none`, hiding pre-fork `n`),
  - Step 3 hash lookup totality via `slicing_records_maximal_subblock`,
  - Step 4 nested seed-cover lookup totality via `parsed.revealedCover`,
  - `redact = true` seed confinement (`sliceProof_redact_seeds_confined`), and
  - End-to-end slicing completeness (`sliceProof_verifies`).
-/
import TwinPeaks.Impl.Proof

namespace TwinPeaks

@[simp] theorem expandRuns_true (c : Nat) (rest : List Nat) :
    expandRuns true (c :: rest) = (true, c) :: expandRuns false rest := rfl

@[simp] theorem expandRuns_false (c : Nat) (rest : List Nat) :
    expandRuns false (c :: rest) = (false, c) :: expandRuns true rest := rfl

/-! ### Run-Interval Segment Coalescing (§8.1 Step 2) -/

/-- Coalesce adjacent positive-length `(isHidden, len)` segments into maximal alternating
    `(firstHidden, runLengths)` without ever expanding hidden runs leaf-by-leaf. -/
def coalesceSegments : List (Bool × Nat) → Option (Bool × List Nat)
  | [] => none
  | [(isHid, c)] => some (isHid, [c])
  | (isHid, c) :: rest =>
    match coalesceSegments rest with
    | none => none
    | some (_, []) => some (isHid, [c])
    | some (nextHid, c₂ :: cs) =>
      if isHid == nextHid then
        some (isHid, (c + c₂) :: cs)
      else
        some (isHid, c :: c₂ :: cs)

def segTotal : List (Bool × Nat) → Nat
  | [] => 0
  | (_, c) :: rest => c + segTotal rest

theorem segTotal_append (s₁ s₂ : List (Bool × Nat)) :
    segTotal (s₁ ++ s₂) = segTotal s₁ + segTotal s₂ := by
  induction s₁ with
  | nil => simp [segTotal]
  | cons _ _ ih => simp [segTotal, ih, Nat.add_assoc]

theorem segTotal_expandRuns (isHid : Bool) (lens : List Nat) :
    segTotal (expandRuns isHid lens) = sumLengths lens := by
  induction lens generalizing isHid with
  | nil => rfl
  | cons c cs ih => simp [expandRuns, segTotal, sumLengths, ih (!isHid)]

def segKindAt (pos idx : Nat) : List (Bool × Nat) → Option Bool
  | [] => none
  | (isHid, c) :: rest =>
    if pos ≤ idx ∧ idx < pos + c then some isHid
    else segKindAt (pos + c) idx rest

theorem segKindAt_append (pos idx : Nat) (s₁ s₂ : List (Bool × Nat)) :
    segKindAt pos idx (s₁ ++ s₂) =
      if pos ≤ idx ∧ idx < pos + segTotal s₁ then segKindAt pos idx s₁
      else segKindAt (pos + segTotal s₁) idx s₂ := by
  induction s₁ generalizing pos with
  | nil =>
    simp only [List.nil_append, segTotal, Nat.add_zero]
    have hnot : ¬ (pos ≤ idx ∧ idx < pos) := by omega
    simp [hnot]
  | cons hd tl ih =>
    rcases hd with ⟨b, c⟩
    simp only [List.cons_append, segKindAt, segTotal]
    by_cases h1 : pos ≤ idx ∧ idx < pos + c
    · have h2 : pos ≤ idx ∧ idx < pos + (c + segTotal tl) := by omega
      simp [h1, h2]
    · simp only [h1, ↓reduceIte]
      rw [ih (pos + c)]
      by_cases h2 : pos ≤ idx ∧ idx < pos + (c + segTotal tl)
      · have h3 : pos + c ≤ idx ∧ idx < pos + c + segTotal tl := by omega
        simp [h2, h3]
      · have h3 : ¬ (pos + c ≤ idx ∧ idx < pos + c + segTotal tl) := by omega
        have hadd : pos + c + segTotal tl = pos + (c + segTotal tl) := by omega
        simp only [h2, h3, ↓reduceIte]
        rw [hadd]

theorem segKindAt_bounds (pos idx : Nat) (segs : List (Bool × Nat)) (v : Bool)
    (h : segKindAt pos idx segs = some v) :
    pos ≤ idx ∧ idx < pos + segTotal segs := by
  induction segs generalizing pos with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨b, c⟩
    dsimp [segKindAt, segTotal] at h ⊢
    by_cases h1 : pos ≤ idx ∧ idx < pos + c
    · omega
    · simp only [h1, ↓reduceIte] at h
      rcases ih (pos + c) h with ⟨hlo, hhi⟩; omega

theorem coalesceSegments_spec (segs : List (Bool × Nat)) (hne : segs ≠ [])
    (hpos : ∀ s ∈ segs, 1 ≤ s.2) :
    ∃ firstHid lens,
      coalesceSegments segs = some (firstHid, lens) ∧
      lens ≠ [] ∧
      (∀ c ∈ lens, 1 ≤ c) ∧
      sumLengths lens = segTotal segs ∧
      (∀ pos idx, segKindAt pos idx (expandRuns firstHid lens) = segKindAt pos idx segs) := by
  induction segs with
  | nil => contradiction
  | cons hd tl ih =>
    rcases hd with ⟨b, c⟩
    have hc : 1 ≤ c := hpos (b, c) (List.mem_cons_self ..)
    cases tl with
    | nil =>
      refine ⟨b, [c], rfl, by simp, ?_, by simp [sumLengths, segTotal], ?_⟩
      · intro x hx; simp at hx; omega
      · intro pos idx; rfl
    | cons hd₂ tl' =>
      have hpos_tl : ∀ s ∈ (hd₂ :: tl'), 1 ≤ s.2 := fun s hs => hpos s (List.mem_cons_of_mem _ hs)
      rcases ih (by simp) hpos_tl with ⟨nextHid, lens', hrec, hlne, hlpos, hsum, hkind⟩
      cases lens' with
      | nil => contradiction
      | cons c₂ cs =>
        dsimp [coalesceSegments]
        rw [hrec]
        dsimp
        by_cases heq : b = nextHid
        · subst heq
          simp only [beq_self_eq_true, ↓reduceIte]
          refine ⟨b, (c + c₂) :: cs, rfl, by simp, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · have := hlpos c₂ (List.mem_cons_self ..); omega
            · exact hlpos x (List.mem_cons_of_mem _ hmem)
          · simp only [sumLengths, segTotal] at hsum ⊢; omega
          · intro pos idx
            have hk_tl := hkind (pos + c) idx
            dsimp [expandRuns, segKindAt] at hk_tl ⊢
            by_cases h1 : pos ≤ idx ∧ idx < pos + c
            · have h2 : pos ≤ idx ∧ idx < pos + (c + c₂) := by omega
              simp [h1, h2]
            · simp only [h1, ↓reduceIte]
              rw [← hk_tl]
              by_cases h2 : pos + c ≤ idx ∧ idx < pos + c + c₂
              · have h3 : pos ≤ idx ∧ idx < pos + (c + c₂) := by omega
                simp [h2, h3]
              · have h3 : ¬ (pos ≤ idx ∧ idx < pos + (c + c₂)) := by omega
                have hadd : pos + (c + c₂) = pos + c + c₂ := by omega
                simp only [h2, h3, ↓reduceIte]
                rw [hadd]
        · have hne_b : (b == nextHid) = false := beq_false_of_ne heq
          have hnot_b : (!b) = nextHid := by cases b <;> cases nextHid <;> simp at heq ⊢
          simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
          refine ⟨b, c :: c₂ :: cs, rfl, by simp, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hmem
            · exact hc
            · exact hlpos x (List.mem_cons.mpr hmem)
          · simp only [sumLengths, segTotal] at hsum ⊢; omega
          · intro pos idx
            have hk_tl := hkind (pos + c) idx
            dsimp [expandRuns, segKindAt] at hk_tl ⊢
            by_cases h1 : pos ≤ idx ∧ idx < pos + c
            · simp [h1]
            · simp only [h1, ↓reduceIte, hnot_b]
              exact hk_tl

/-- Partition a revealed run `[pos, pos + entries.length)` into unit segments and kept entries. -/
def partitionRevealedRun {DigestRef : Type} (keep : Nat → Bool) (pos : Nat) :
    List DigestRef → List (Bool × Nat) × List DigestRef
  | [] => ([], [])
  | r :: rs =>
    let (segs, kept) := partitionRevealedRun keep (pos + 1) rs
    if keep pos then ((false, 1) :: segs, r :: kept)
    else ((true, 1) :: segs, kept)

theorem partitionRevealedRun_spec {DigestRef : Type} (keep : Nat → Bool) (pos : Nat)
    (entries : List DigestRef) :
    let res := partitionRevealedRun keep pos entries
    segTotal res.1 = entries.length ∧
    (∀ s ∈ res.1, 1 ≤ s.2) ∧
    (∀ i, i < entries.length → segKindAt pos (pos + i) res.1 = some (!keep (pos + i))) ∧
    res.2 = ((unitBlocks pos entries).filter (fun p => keep p.1.p)).map Prod.snd := by
  induction entries generalizing pos with
  | nil => simp [partitionRevealedRun, segTotal, unitBlocks]
  | cons r rs ih =>
    rcases ih (pos + 1) with ⟨htot, hpos, hkind, hkept⟩
    dsimp [partitionRevealedRun]
    cases hk : keep pos with
    | false =>
      simp only [hk, Bool.false_eq_true, ↓reduceIte, segTotal, unitBlocks,
        List.filter_cons, List.map_cons, List.length_cons]
      refine ⟨by omega, ?_, ?_, hkept⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hm
        · exact Nat.le_refl 1
        · exact hpos s hm
      · intro i hi
        cases i with
        | zero => simp [segKindAt, hk]
        | succ j =>
          have hnot : ¬ (pos ≤ pos + (j + 1) ∧ pos + (j + 1) < pos + 1) := by omega
          simp only [segKindAt, hnot, ↓reduceIte]
          have hadd : pos + (j + 1) = (pos + 1) + j := by omega
          rw [hadd]; exact hkind j (by omega)
    | true =>
      simp only [hk, ↓reduceIte, segTotal, unitBlocks,
        List.filter_cons, List.map_cons, List.length_cons]
      refine ⟨by omega, ?_, ?_, congrArg (r :: ·) hkept⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hm
        · exact Nat.le_refl 1
        · exact hpos s hm
      · intro i hi
        cases i with
        | zero => simp [segKindAt, hk]
        | succ j =>
          have hnot : ¬ (pos ≤ pos + (j + 1) ∧ pos + (j + 1) < pos + 1) := by omega
          simp only [segKindAt, hnot, ↓reduceIte]
          have hadd : pos + (j + 1) = (pos + 1) + j := by omega
          rw [hadd]; exact hkind j (by omega)

/-- Walk input runs in `[0, n)` in `O(|entries| + |runs|)` (never expanding hidden runs!). -/
def partitionInputRuns {DigestRef : Type} (keep : Nat → Bool) (pos : Nat) :
    List (Bool × Nat) → List DigestRef → Option (List (Bool × Nat) × List DigestRef)
  | [], [] => some ([], [])
  | [], _ :: _ => none
  | (true, c) :: rest, entries =>
    match partitionInputRuns keep (pos + c) rest entries with
    | none => none
    | some (segs, kept) => some ((true, c) :: segs, kept)
  | (false, c) :: rest, entries =>
    if entries.length < c then none
    else
      let (curSegs, curKept) := partitionRevealedRun keep pos (entries.take c)
      match partitionInputRuns keep (pos + c) rest (entries.drop c) with
      | none => none
      | some (segs, kept) => some (curSegs ++ segs, curKept ++ kept)

/-- Lookup a recorded subtree hash in `recorded`. -/
def lookupRecorded {Hash : Type} (recorded : List (Peak × Hash)) (target : Peak) : Option Hash :=
  (recorded.find? (fun bh => bh.1 == target)).map Prod.snd

/-- Build hidden hashes and (when `redact = true`) revealed seeds for the output runs. -/
def emitOutputRuns {Seed SeqId Hash : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (recorded : List (Peak × Hash))
    (coverSeeds : List (Peak × Seed))
    (redact : Bool)
    (pos : Nat) :
    List (Bool × Nat) → Option (List Hash × List Seed)
  | [] => some ([], [])
  | (true, c) :: rest =>
    let bs := cover pos c
    match mapOption (lookupRecorded recorded) bs,
          emitOutputRuns ggmLeft ggmRight sid recorded coverSeeds redact (pos + c) rest with
    | some hs, some (tailH, tailS) => some (hs ++ tailH, tailS)
    | _, _ => none
  | (false, c) :: rest =>
    let bs := cover pos c
    match emitOutputRuns ggmLeft ggmRight sid recorded coverSeeds redact (pos + c) rest with
    | none => none
    | some (tailH, tailS) =>
      if redact then
        match mapOption (deriveFromCover ggmLeft ggmRight sid coverSeeds) bs with
        | some ss => some (tailH, ss ++ tailS)
        | none => none
      else
        some (tailH, tailS)

/-- Run-interval §8.1 slicing & redaction of a `PeakProof` in `O(|entries| + |hashes| + height)`. -/
def sliceProof {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (keep : Nat → Bool)
    (redact : Bool) :
    Option (PeakProof PubKey SeqId Seed Hash DigestRef Sig × List (Nat × DigestRef × Seed)) :=
  if !headerChecksOk ops proof then none
  else
    let n := 2 ^ proof.height - proof.unwritten
    let canPreserve := match proof.seedMode with
      | .prefix => true
      | .looseStep => n == 1
      | .revealed => false
    if !redact && !canPreserve then none
    else
      match wideCoverForProof proof with
      | none => none
      | some (wideCover, initSeeds) =>
        let runs := expandRuns proof.firstHidden proof.runLengths
        match parseRuns ops proof.seqId resolve wideCover 0 runs initSeeds proof.hashes proof.entries with
        | none => none
        | some parsed =>
          if !parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty then
            none
          else
            let allBlocks := parsed.blocks ++ unwrittenBlocks ops proof.pad n proof.unwritten
            let (_, recorded) := feedBlocksTracked ops.hashNode [] [] allBlocks
            match partitionInputRuns keep 0 runs proof.entries with
            | none => none
            | some (segs0, outEntries) =>
              if outEntries.isEmpty then none
              else
                let segs := if redact && proof.unwritten > 0 then segs0 ++ [(true, proof.unwritten)] else segs0
                match coalesceSegments segs with
                | none => none
                | some (outFirstHid, outRunLengths) =>
                  let outRuns := expandRuns outFirstHid outRunLengths
                  match emitOutputRuns ops.ggmLeft ops.ggmRight proof.seqId recorded parsed.revealedCover redact 0 outRuns with
                  | none => none
                  | some (outHashes, derivedSeeds) =>
                    let outSeedMode := if redact then SeedMode.revealed else SeedMode.prefix
                    let outUnwritten := if redact then 0 else proof.unwritten
                    let outPad := if redact then none else proof.pad
                    let outSeeds := if redact then derivedSeeds else proof.seeds
                    let sliced : PeakProof PubKey SeqId Seed Hash DigestRef Sig := {
                      author      := proof.author
                      seqId       := proof.seqId
                      height      := proof.height
                      unwritten   := outUnwritten
                      pad         := outPad
                      firstHidden := outFirstHid
                      runLengths  := outRunLengths
                      seedMode    := outSeedMode
                      seeds       := outSeeds
                      hashes      := outHashes
                      entries     := outEntries
                      signature   := proof.signature
                    }
                    some (sliced, parsed.revealed.filter (fun t => keep t.1))

/-! ### Basic Mode & Redaction Properties -/

theorem sliceProof_header_eq {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (keep : Nat → Bool) (redact : Bool)
    (out : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (rev : List (Nat × DigestRef × Seed))
    (h : sliceProof ops proof resolve keep redact = some (out, rev)) :
    out.author = proof.author ∧ out.seqId = proof.seqId ∧
    out.height = proof.height ∧ out.signature = proof.signature ∧
    (redact = false → out.seedMode = .prefix ∧ out.unwritten = proof.unwritten ∧ out.seeds = proof.seeds ∧
      out.pad = proof.pad) := by
  unfold sliceProof at h
  by_cases h1 : (!headerChecksOk ops proof) = true
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (!redact && !(match proof.seedMode with
        | .prefix => true | .looseStep => 2 ^ proof.height - proof.unwritten == 1 | .revealed => false)) = true
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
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
              · simp only [h7, Bool.false_eq_true, ↓reduceIte] at h
                cases h8 : coalesceSegments (if redact && proof.unwritten > 0 then pt.1 ++ [(true, proof.unwritten)] else pt.1) with
                | none => rw [h8] at h; cases h
                | some cs =>
                  rw [h8] at h; dsimp only at h
                  cases h9 : emitOutputRuns ops.ggmLeft ops.ggmRight proof.seqId
                      (feedBlocksTracked ops.hashNode [] [] (parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten)).2
                      parsed.revealedCover redact 0 (expandRuns cs.1 cs.2) with
                  | none => rw [h9] at h; cases h
                  | some em =>
                    rw [h9] at h; dsimp only at h
                    injection h with hp
                    injection hp with heq _
                    rw [← heq]
                    exact ⟨rfl, rfl, rfl, rfl, fun hrf => by simp [hrf]⟩

theorem sliceProof_redact_mode {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (keep : Nat → Bool)
    (out : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (rev : List (Nat × DigestRef × Seed))
    (h : sliceProof ops proof resolve keep true = some (out, rev)) :
    out.seedMode = .revealed ∧ out.unwritten = 0 ∧ out.pad = none := by
  unfold sliceProof at h
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩
  exact ⟨rfl, rfl, rfl⟩

theorem sliceProof_preserves_redacted {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (keep : Nat → Bool) (redact : Bool)
    (out : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (rev : List (Nat × DigestRef × Seed))
    (hred : proof.seedMode = .revealed)
    (h : sliceProof ops proof resolve keep redact = some (out, rev)) :
    out.seedMode = .revealed := by
  cases redact with
  | true => exact (sliceProof_redact_mode ops proof resolve keep out rev h).1
  | false =>
    unfold sliceProof at h
    split at h; · cases h
    simp [hred] at h

/-! ### Core Geometry & Proof Lemmas -/

private theorem lookupRecorded_some_of_mem {Hash : Type}
    (recorded : List (Peak × Hash)) (target : Peak) (x : Hash)
    (hmem : (target, x) ∈ recorded) :
    ∃ x', lookupRecorded recorded target = some x' ∧ (target, x') ∈ recorded := by
  unfold lookupRecorded
  have hex : ∃ bh ∈ recorded, (bh.1 == target) = true :=
    ⟨(target, x), hmem, beq_self_eq_true target⟩
  cases hfind : recorded.find? (fun bh => bh.1 == target) with
  | none =>
    rcases hex with ⟨bh, hm, hp⟩
    exact absurd (List.find?_eq_none.mp hfind bh hm) (by simp [hp])
  | some bh =>
    have hbm := List.mem_of_find?_eq_some hfind
    have hbeq : bh.1 = target := beq_iff_eq.mp (List.find?_some (p := fun bh : Peak × Hash => bh.1 == target) hfind)
    refine ⟨bh.2, rfl, ?_⟩
    rcases bh with ⟨b₁, x₁⟩; dsimp at hbeq; subst hbeq; exact hbm

private theorem mapOption_some_of_forall {α β : Type} (f : α → Option β) (xs : List α)
    (h : ∀ x ∈ xs, ∃ y, f x = some y) :
    ∃ ys, mapOption f xs = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    rcases h x (List.mem_cons_self ..) with ⟨y, hfy⟩
    rcases ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) with ⟨ys, hys⟩
    exact ⟨y :: ys, by simp [mapOption, hfy, hys]⟩

/-- Helper: `parseRuns` revealed indices are strictly increasing, bounded in `[pos, pos + total)`,
    and every `(anc, sAnc) ∈ parsed.revealedCover` generates the exact leaf salts in `parsed.revealed`. -/
theorem parseRuns_revealed_spec
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops sid resolve wideCover pos runs seeds hashes entries = some parsed) :
    (∀ t ∈ parsed.revealed, pos ≤ t.1 ∧ t.1 < pos + runs.foldr (fun rc acc => rc.2 + acc) 0) ∧
    (parsed.revealed.Pairwise (fun a b => a.1 < b.1)) ∧
    (∀ anc sAnc, (anc, sAnc) ∈ parsed.revealedCover →
      anc.Aligned ∧
      ∀ idx, anc.ContainsIndex idx →
        ∃ r, (idx, r, deriveSubseed ops.ggmLeft ops.ggmRight sid anc.h anc.p sAnc 0 idx) ∈ parsed.revealed) := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp; injection hp with hp; subst hp
    exact ⟨(by intro _ hm; cases hm), List.Pairwise.nil, (by intro _ _ hm; cases hm)⟩
  | cons hd tl ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp; · cases hp
      · cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl seeds
            (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec, Option.some.injEq] at hp; subst hp
          rcases ih (pos + c) seeds _ entries tail hrec with ⟨hbnd, hpw, hcov⟩
          refine ⟨fun t ht => by have := hbnd t ht; dsimp; omega, hpw, hcov⟩
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bsPair =>
        rcases bsPair with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp; · cases hp
        · next hlenE =>
          cases hrec : parseRuns ops sid resolve wideCover (pos + c) tl remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec, Option.some.injEq] at hp; subst hp
            rcases ih (pos + c) remSeeds hashes (entries.drop c) tail hrec with ⟨hbndT, hpwT, hcovT⟩
            have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight sid wideCover
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsaltsLen : (expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight sid pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hbLen
            have hcurELen : (entries.take c).length = c := by rw [List.length_take]; omega
            let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds)
            let pairs := (entries.take c).zip salts
            have hpairsLen : pairs.length = c := by
              dsimp [pairs, salts]; rw [List.length_zip, hcurELen, hsaltsLen, Nat.min_self]
            have hcur_bnd : ∀ t ∈ (unitBlocks pos pairs).map (fun x => (x.1.p, x.2.1, x.2.2)),
                pos ≤ t.1 ∧ t.1 < pos + c := by
              intro t ht
              rw [List.mem_map] at ht
              rcases ht with ⟨⟨b, rs⟩, hm_ub, rfl⟩
              rw [unitBlocks_mem_iff] at hm_ub
              rcases hm_ub with ⟨i, hi, rfl, _⟩
              dsimp; omega
            have hcur_pw : ∀ (p0 : Nat) (xs : List (DigestRef × Seed)),
                ((unitBlocks p0 xs).map (fun x => (x.1.p, x.2.1, x.2.2))).Pairwise (fun a b => a.1 < b.1) := by
              intro p0 xs
              induction xs generalizing p0 with
              | nil => exact List.Pairwise.nil
              | cons _ rest ihr =>
                simp only [unitBlocks, List.map_cons, List.pairwise_cons]
                refine ⟨?_, ihr (p0 + 1)⟩
                intro t ht
                rw [List.mem_map] at ht
                rcases ht with ⟨⟨b, rs⟩, hm, rfl⟩
                rw [unitBlocks_mem_iff] at hm
                rcases hm with ⟨i, _, rfl, _⟩
                dsimp; omega
            refine ⟨?_, ?_, ?_⟩
            · intro t ht
              rw [List.mem_append] at ht
              rcases ht with hc_m | ht_m
              · have := hcur_bnd t hc_m; dsimp; omega
              · have := hbndT t ht_m; dsimp; omega
            · rw [List.pairwise_append]
              refine ⟨hcur_pw pos pairs, hpwT, ?_⟩
              intro a ha b hb
              have h1 := hcur_bnd a ha
              have h2 := hbndT b hb
              omega
            · intro anc sAnc hm_cov
              rw [List.mem_append] at hm_cov
              rcases hm_cov with hcur_c | htail_c
              · have hanc_in : anc ∈ cover pos c := (List.of_mem_zip hcur_c).1
                have hvt := cover_validTiling pos c
                have hanc_al := validTiling_mem_aligned hvt hanc_in
                have hanc_bnd := ValidTiling.mem_bounds hvt hanc_in
                refine ⟨hanc_al, ?_⟩
                intro idx hcont
                have hi_lt : idx - pos < c := by dsimp [Peak.ContainsIndex, Peak.endExcl] at hcont hanc_bnd; omega
                have hidx_eq : pos + (idx - pos) = idx := by dsimp [Peak.ContainsIndex] at hcont; omega
                rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight sid pos c (cover pos c) bSeeds
                    hvt hbLen (idx - pos) hi_lt with ⟨b', s', hmem', hcont', hget_s⟩
                rcases List.mem_iff_getElem.mp hcur_c with ⟨i₁, hi₁, hg₁⟩
                rcases List.mem_iff_getElem.mp hmem' with ⟨i₂, hi₂, hg₂⟩
                rw [List.length_zip, hbLen, Nat.min_self] at hi₁ hi₂
                have hb₁ : anc = (cover pos c)[i₁] := by
                  rw [List.getElem_zip] at hg₁; exact congrArg Prod.fst hg₁.symm
                have hb₂ : b' = (cover pos c)[i₂] := by
                  rw [List.getElem_zip] at hg₂; exact congrArg Prod.fst hg₂.symm
                have hdisj : ∀ {p0 r0 : Nat} {bs0 : List Peak}, ValidTiling p0 r0 bs0 →
                        ∀ (a b : Nat) (ha : a < bs0.length) (hb : b < bs0.length),
                          bs0[a].ContainsIndex idx → bs0[b].ContainsIndex idx → a = b := by
                      intro p0 r0 bs0 ht0
                      induction ht0 with
                      | nil _ => intro _ _ ha; cases ha
                      | @cons p1 r1 b0 rest0 hp0 _ _ htail0 iht =>
                        intro a b ha hb hca hcb
                        cases a with
                        | zero =>
                          cases b with
                          | zero => rfl
                          | succ b' =>
                            have hbnd' := ValidTiling.mem_bounds htail0 (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
                            dsimp [Peak.ContainsIndex, Peak.endExcl] at hca hcb hbnd'
                            omega
                        | succ a' =>
                          cases b with
                          | zero =>
                            have hbnd' := ValidTiling.mem_bounds htail0 (List.getElem_mem (Nat.lt_of_succ_lt_succ ha))
                            dsimp [Peak.ContainsIndex, Peak.endExcl] at hca hcb hbnd'
                            omega
                          | succ b' =>
                            exact congrArg Nat.succ (iht a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) hca hcb)
                have hdisj : ∀ {p0 r0 : Nat} {bs0 : List Peak}, ValidTiling p0 r0 bs0 →
                    ∀ (a b : Nat) (ha : a < bs0.length) (hb : b < bs0.length),
                      bs0[a].ContainsIndex idx → bs0[b].ContainsIndex idx → a = b := by
                  intro p0 r0 bs0 ht0
                  induction ht0 with
                  | nil _ => intro _ _ ha; cases ha
                  | @cons p1 r1 b0 rest0 hp0 _ _ htail0 iht =>
                    intro a b ha hb hca hcb
                    cases a with
                    | zero =>
                      cases b with
                      | zero => rfl
                      | succ b' =>
                        have hbnd' := ValidTiling.mem_bounds htail0 (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
                        dsimp [Peak.ContainsIndex, Peak.endExcl] at hca hcb hbnd'
                        omega
                    | succ a' =>
                      cases b with
                      | zero =>
                        have hbnd' := ValidTiling.mem_bounds htail0 (List.getElem_mem (Nat.lt_of_succ_lt_succ ha))
                        dsimp [Peak.ContainsIndex, Peak.endExcl] at hca hcb hbnd'
                        omega
                      | succ b' =>
                        exact congrArg Nat.succ (iht a' b' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb) hca hcb)
                rw [hidx_eq] at hcont'
                have hi_eq : i₁ = i₂ := hdisj hvt i₁ i₂ hi₁ hi₂ (hb₁ ▸ hcont) (hb₂ ▸ hcont')
                subst hi_eq
                have heq_pair : (anc, sAnc) = (b', s') := by rw [← hg₁, hg₂]
                injection heq_pair with hanc_e hs_e
                subst hanc_e; subst hs_e
                refine ⟨(entries.take c)[idx - pos]'(by omega), List.mem_append_left _ ?_⟩
                rw [List.mem_map]
                refine ⟨(⟨0, idx⟩, ((entries.take c)[idx - pos]'(by omega),
                  deriveSubseed ops.ggmLeft ops.ggmRight sid anc.h anc.p sAnc 0 idx)), ?_, rfl⟩
                rw [unitBlocks_mem_iff]
                refine ⟨idx - pos, by rw [hpairsLen]; exact hi_lt, by rw [hidx_eq], ?_⟩
                rw [List.getElem_zip, hget_s, hidx_eq]
              · rcases hcovT anc sAnc htail_c with ⟨hal, hidx⟩
                exact ⟨hal, fun idx hc => let ⟨r, hr⟩ := hidx idx hc; ⟨r, List.mem_append_right _ hr⟩⟩

/-- Unique membership by index in a `Pairwise (a.1 < b.1)` list. -/
theorem pairwise_unique_idx {α β : Type} {xs : List (Nat × α × β)}
    (hpw : xs.Pairwise (fun a b => a.1 < b.1))
    {idx : Nat} {a₁ a₂ : α} {b₁ b₂ : β}
    (h₁ : (idx, a₁, b₁) ∈ xs) (h₂ : (idx, a₂, b₂) ∈ xs) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction hpw with
  | nil => cases h₁
  | @cons hd tl hrel _ ih =>
    rcases hd with ⟨hdi, hda, hdb⟩
    simp only [List.mem_cons, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl, rfl⟩ | hm₁ <;> rcases h₂ with ⟨hidx, ha, hb⟩ | hm₂
    · exact ⟨ha.symm, hb.symm⟩
    · have := hrel _ hm₂; dsimp at this; omega
    · subst hidx; have := hrel _ hm₁; dsimp at this; omega
    · exact ih hm₁ hm₂

/-- Exact correspondence between a contiguous range `[x, x + c)` of a `Pairwise (a.1 < b.1)`
    list and `List.filter`! -/
private theorem pairwise_filter_range {α β : Type}
    (xs : List (Nat × α × β)) (hpw : xs.Pairwise (fun a b => a.1 < b.1))
    (x c : Nat)
    (hall : ∀ i, i < c → ∃ a b, (x + i, a, b) ∈ xs) :
    let hfilt := xs.filter (fun t => decide (x ≤ t.1 ∧ t.1 < x + c))
    ∃ hlen : hfilt.length = c,
    ∀ i (hi : i < c),
      (hfilt[i]'(by omega)).1 = x + i ∧
      hfilt[i]'(by omega) ∈ xs := by
  induction c generalizing x with
  | zero =>
    have hnil : xs.filter (fun t => decide (x ≤ t.1 ∧ t.1 < x + 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t _; simp
    exact ⟨by simp [hnil], (by intro _ hi; cases hi)⟩
  | succ c' ih =>
    rcases hall 0 (by omega) with ⟨a0, b0, hm0⟩
    simp only [Nat.add_zero] at hm0
    have hsplit : xs.filter (fun t => decide (x ≤ t.1 ∧ t.1 < x + (c' + 1))) =
        (x, a0, b0) :: xs.filter (fun t => decide (x + 1 ≤ t.1 ∧ t.1 < (x + 1) + c')) := by
      clear ih hall
      induction hpw with
      | nil => cases hm0
      | @cons hd tl hrel htl_pw ihp =>
        rcases hd with ⟨hdi, hda, hdb⟩
        simp only [List.mem_cons, Prod.mk.injEq] at hm0
        rcases hm0 with ⟨rfl, rfl, rfl⟩ | hmt
        · simp only [List.filter_cons, Nat.le_refl, true_and]
          have hlt0 : x < x + (c' + 1) := by omega
          have hnot1 : ¬ (x + 1 ≤ x ∧ x < (x + 1) + c') := by omega
          simp only [hlt0, decide_true, hnot1, decide_false, ↓reduceIte]
          congr 1
          apply List.filter_congr
          intro t ht
          have hgt := hrel t ht
          dsimp at hgt
          simp only [decide_eq_decide]
          omega
        · have hhd_lt : hdi < x := hrel _ hmt
          have hnot0 : ¬ (x ≤ hdi ∧ hdi < x + (c' + 1)) := by omega
          have hnot1 : ¬ (x + 1 ≤ hdi ∧ hdi < (x + 1) + c') := by omega
          simp only [List.filter_cons, hnot0, hnot1, decide_false]
          exact ihp hmt
    rcases ih (x + 1) (fun i hi => by
      rcases hall (i + 1) (by omega) with ⟨a, b, hm⟩
      exact ⟨a, b, by rwa [show x + (i + 1) = (x + 1) + i by omega] at hm⟩) with ⟨hlen', hget'⟩
    have hlen_full : (xs.filter (fun t => decide (x ≤ t.1 ∧ t.1 < x + (c' + 1)))).length = c' + 1 := by
      rw [hsplit, List.length_cons, hlen']
    refine ⟨hlen_full, ?_⟩
    intro i hi
    have hget_eq : ∀ (l₁ l₂ : List (Nat × α × β)) (he : l₁ = l₂) (k : Nat) (hk : k < l₁.length),
        l₁[k] = l₂[k]'(he ▸ hk) := by rintro _ _ rfl _ _; rfl
    have hi_f : i < (xs.filter (fun t => decide (x ≤ t.1 ∧ t.1 < x + (c' + 1)))).length := by omega
    rw [hget_eq _ _ hsplit i hi_f]
    cases i with
    | zero => exact ⟨(Nat.add_zero x).symm, hm0⟩
    | succ j =>
      rcases hget' j (by omega) with ⟨hidx, hm⟩
      simp only [List.getElem_cons_succ]
      exact ⟨by omega, hm⟩

/-- Partitioning alternating runs `expandRuns isHid runLens` always succeeds when `parseRuns`
    succeeds with empty `remEntries`, and every output revealed cover block lies inside some
    block of `parsed.revealedCover`! -/
theorem partitionInputRuns_of_parseRuns
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (keep : Nat → Bool)
    (pos : Nat) (isHid : Bool) (runLens : List Nat)
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hpos_runs : ∀ c ∈ runLens, 1 ≤ c)
    (hp : parseRuns ops sid resolve wideCover pos (expandRuns isHid runLens) seeds hashes entries = some parsed)
    (hremE : parsed.remEntries = []) :
    ∃ segs kept,
      partitionInputRuns keep pos (expandRuns isHid runLens) entries = some (segs, kept) ∧
      segTotal segs = sumLengths runLens ∧
      (∀ s ∈ segs, 1 ≤ s.2) ∧
      kept = (parsed.revealed.filter (fun t => keep t.1)).map (fun t => t.2.1) ∧
      (∀ idx r salt, (idx, r, salt) ∈ parsed.revealed →
        segKindAt pos idx segs = some (!keep idx)) ∧
      (∀ idx, pos ≤ idx → idx < pos + sumLengths runLens →
        segKindAt pos idx segs = some false →
        ∃ r salt, (idx, r, salt) ∈ parsed.revealed ∧ keep idx = true) ∧
      (∀ b x, (b, x) ∈ parsed.blocks →
        (∀ i, b.ContainsIndex i → segKindAt pos i segs = some true) ∨
        (∃ r salt, b = ⟨0, b.p⟩ ∧ (b.p, r, salt) ∈ parsed.revealed ∧ keep b.p = true)) ∧
      (∀ x c, pos ≤ x → x + c ≤ pos + sumLengths runLens →
        (∀ i, x ≤ i ∧ i < x + c → segKindAt pos i segs = some false) →
        ∀ b ∈ cover x c,
          ∃ anc sAnc, (anc, sAnc) ∈ parsed.revealedCover ∧ b.h ≤ anc.h ∧ b.SubsetOf anc) := by
  induction runLens generalizing pos isHid seeds hashes entries parsed with
  | nil =>
    dsimp [expandRuns, parseRuns] at hp; injection hp with hp; subst hp
    dsimp at hremE; subst hremE
    refine ⟨[], [], rfl, rfl, (by intro _ hm; cases hm), rfl,
      (by intro _ _ _ hm; cases hm), (by intro idx hlo hhi; dsimp [sumLengths] at hhi; omega),
      (by intro _ _ hm; cases hm), ?_⟩
    intro x c hx hle _ b hb
    have hc0 : c = 0 := by dsimp [sumLengths] at hle; omega
    subst hc0; simp [cover] at hb
  | cons c rest ih =>
    have hc1 : 1 ≤ c := hpos_runs c (List.mem_cons_self ..)
    have hpos_rest : ∀ c' ∈ rest, 1 ≤ c' := fun c' hc' => hpos_runs c' (List.mem_cons_of_mem _ hc')
    cases isHid with
    | true =>
      rw [expandRuns_true] at hp
      dsimp only [parseRuns] at hp
      split at hp; · cases hp
      · cases hrec : parseRuns ops sid resolve wideCover (pos + c) (expandRuns false rest) seeds
            (hashes.drop (cover pos c).length) entries with
        | none => rw [hrec] at hp; cases hp
        | some tail =>
          rw [hrec] at hp; injection hp with hp; subst hp
          rcases ih (pos + c) false seeds _ entries tail hpos_rest hrec hremE with
            ⟨segs, kept, hpart, htot, hseg_pos, hkept, hrev_kind, hfalse_rev, hblk_kind, hcov_sub⟩
          refine ⟨(true, c) :: segs, kept, ?_, ?_, ?_, hkept, ?_, ?_, ?_, ?_⟩
          · rw [expandRuns_true]; dsimp only [partitionInputRuns]; rw [hpart]
          · simp [segTotal, sumLengths, htot]
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hm
            · exact hc1
            · exact hseg_pos s hm
          · intro idx r salt hrm
            have hbr := (parseRuns_revealed_spec ops sid resolve wideCover (pos + c) (expandRuns false rest)
              seeds _ entries tail hrec).1 (idx, r, salt) hrm
            have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by dsimp at hbr; omega
            simp only [segKindAt, hnot, ↓reduceIte]
            exact hrev_kind idx r salt hrm
          · intro idx hlo hhi hsk
            by_cases hin : pos ≤ idx ∧ idx < pos + c
            · dsimp only [segKindAt] at hsk; simp only [hin, and_self, ↓reduceIte] at hsk; cases hsk
            · simp only [segKindAt, hin, ↓reduceIte] at hsk
              exact hfalse_rev idx (by omega) (by dsimp [sumLengths] at hhi; omega) hsk
          · intro b x hm
            rw [List.mem_append] at hm
            rcases hm with hcur | htail_m
            · left
              have hb_cov : b ∈ cover pos c := (List.of_mem_zip hcur).1
              have hbnd := ValidTiling.mem_bounds (cover_validTiling pos c) hb_cov
              intro i hcont
              dsimp [Peak.ContainsIndex] at hcont
              have hin : pos ≤ i ∧ i < pos + c := by omega
              simp [segKindAt, hin]
            · rcases hblk_kind b x htail_m with hhid | hrev
              · left
                intro i hcont
                have htTail := (parseRuns_validTiling ops sid resolve wideCover (pos + c)
                  (expandRuns false rest) seeds _ entries tail hrec).1
                have hbnd := ValidTiling.mem_bounds htTail (List.mem_map.mpr ⟨(b, x), htail_m, rfl⟩)
                dsimp only [Peak.ContainsIndex] at hcont
                have hbp : pos + c ≤ b.p := hbnd.2.1
                have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
                simp only [segKindAt, hnot, ↓reduceIte]
                exact hhid i hcont
              · right; exact hrev
          · intro x c' hx hle hall b hb
            by_cases hc'0 : c' = 0
            · subst hc'0; simp [cover] at hb
            · have hx_ge : pos + c ≤ x := by
                refine Classical.byContradiction fun hlt => ?_
                have h1 := hall x ⟨Nat.le_refl _, by omega⟩
                have hin : pos ≤ x ∧ x < pos + c := by omega
                simp [segKindAt, hin] at h1
              apply hcov_sub x c' hx_ge (by dsimp [sumLengths] at hle; omega)
              · intro i hi
                have h1 := hall i hi
                have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
                simp only [segKindAt, hnot, ↓reduceIte] at h1
                exact h1
              · exact hb
    | false =>
      rw [expandRuns_false] at hp
      dsimp only [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => rw [hobs] at hp; cases hp
      | some bsPair =>
        rcases bsPair with ⟨bSeeds, remSeeds⟩
        rw [hobs] at hp
        dsimp only at hp
        split at hp; · cases hp
        · next hlenE =>
          cases hrec : parseRuns ops sid resolve wideCover (pos + c) (expandRuns true rest) remSeeds
              hashes (entries.drop c) with
          | none => rw [hrec] at hp; cases hp
          | some tail =>
            rw [hrec] at hp; injection hp with hp; subst hp
            rcases ih (pos + c) true remSeeds hashes (entries.drop c) tail hpos_rest hrec hremE with
              ⟨segs, kept, hpart, htot, hseg_pos, hkept, hrev_kind, hfalse_rev, hblk_kind, hcov_sub⟩
            have hcurE_len : (entries.take c).length = c := by rw [List.length_take]; omega
            rcases partitionRevealedRun_spec keep pos (entries.take c) with
              ⟨hcur_tot, hcur_pos, hcur_kind, hcur_kept⟩
            rw [hcurE_len] at hcur_tot
            have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight sid wideCover
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsaltsLen : (expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight sid pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hbLen
            refine ⟨(partitionRevealedRun keep pos (entries.take c)).1 ++ segs,
                    (partitionRevealedRun keep pos (entries.take c)).2 ++ kept,
                    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [expandRuns_false]; dsimp only [partitionInputRuns]
              split
              · omega
              · rw [hpart]
            · rw [segTotal_append, hcur_tot, htot]; rfl
            · intro s hs; rw [List.mem_append] at hs; rcases hs with h1 | h2
              · exact hcur_pos s h1
              · exact hseg_pos s h2
            · rw [List.filter_append, List.map_append, hkept]
              congr 1; rw [hcur_kept]
              have hfilt_zip : ∀ (p0 : Nat) (es : List DigestRef) (ss : List Seed),
                  es.length = ss.length →
                  (((unitBlocks p0 (es.zip ss)).map (fun x => (x.1.p, x.2.1, x.2.2))).filter
                    (fun t => keep t.1)).map (fun t => t.2.1) =
                  ((unitBlocks p0 es).filter (fun p => keep p.1.p)).map Prod.snd := by
                intro p0 es ss hlen_eq
                induction es generalizing p0 ss with
                | nil => cases ss with | nil => rfl | cons _ _ => simp at hlen_eq
                | cons e es' ihe =>
                  cases ss with
                  | nil => simp at hlen_eq
                  | cons s ss' =>
                    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen_eq
                    simp only [List.zip_cons_cons, unitBlocks, List.map_cons, List.filter_cons]
                    cases keep p0 <;> simp [ihe (p0 + 1) ss' hlen_eq]
              exact (hfilt_zip pos (entries.take c)
                (expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds))
                (by omega)).symm
            · intro idx r salt hrm
              rw [segKindAt_append, hcur_tot]
              rw [List.mem_append] at hrm
              rcases hrm with hcur | htail_m
              · rw [List.mem_map] at hcur
                rcases hcur with ⟨⟨b, rs⟩, hmem_ub, heq⟩
                rw [unitBlocks_mem_iff] at hmem_ub
                rcases hmem_ub with ⟨i, hi, rfl, _⟩
                simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, _, _⟩
                have hi_c : i < c := by rw [List.length_zip, hcurE_len, hsaltsLen, Nat.min_self] at hi; exact hi
                have hin : pos ≤ pos + i ∧ pos + i < pos + c := by omega
                simp only [hin, and_self, ↓reduceIte]
                exact hcur_kind i (by omega)
              · have hbr := (parseRuns_revealed_spec ops sid resolve wideCover (pos + c)
                  (expandRuns true rest) remSeeds hashes (entries.drop c) tail hrec).1 (idx, r, salt) htail_m
                have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by dsimp at hbr; omega
                simp only [hnot, ↓reduceIte]
                exact hrev_kind idx r salt htail_m
            · intro idx hlo hhi hsk
              rw [segKindAt_append, hcur_tot] at hsk
              by_cases hin : pos ≤ idx ∧ idx < pos + c
              · simp only [hin, and_self, ↓reduceIte] at hsk
                have hk_eq := hcur_kind (idx - pos) (by omega)
                rw [show pos + (idx - pos) = idx by omega, hsk] at hk_eq
                have hkeep_t : keep idx = true := by cases hk : keep idx <;> simp [hk] at hk_eq ⊢
                let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds)
                have hsaltsLen' : salts.length = c := hsaltsLen
                have hi_s : idx - pos < salts.length := by omega
                have hi_e : idx - pos < (entries.take c).length := by omega
                refine ⟨(entries.take c)[idx - pos]'hi_e, salts[idx - pos]'hi_s,
                  List.mem_append_left _ ?_, hkeep_t⟩
                rw [List.mem_map]
                refine ⟨(⟨0, idx⟩, ((entries.take c)[idx - pos]'hi_e, salts[idx - pos]'hi_s)), ?_, rfl⟩
                rw [unitBlocks_mem_iff]
                refine ⟨idx - pos, (by rw [List.length_zip, hcurE_len, hsaltsLen, Nat.min_self]; omega),
                  (by congr 1; omega), (by rw [List.getElem_zip])⟩
              · simp only [hin, ↓reduceIte] at hsk
                rcases hfalse_rev idx (by omega) (by dsimp [sumLengths] at hhi; omega) hsk with ⟨r, s, hm, hk⟩
                exact ⟨r, s, List.mem_append_right _ hm, hk⟩
            · intro b x hm
              rw [List.mem_append] at hm
              rcases hm with hcur | htail_m
              · rw [unitBlocks_mem_iff] at hcur
                rcases hcur with ⟨i, hi, rfl, _⟩
                rw [List.length_map, List.length_zip, hcurE_len, hsaltsLen, Nat.min_self] at hi
                cases hk : keep (pos + i) with
                | false =>
                  left
                  intro j hj
                  have hjeq : j = pos + i := by dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size] at hj; omega
                  subst hjeq
                  rw [segKindAt_append, hcur_tot]
                  have hin : pos ≤ pos + i ∧ pos + i < pos + c := by omega
                  simp only [hin, and_self, ↓reduceIte]
                  rw [hcur_kind i (by rw [hcurE_len]; exact hi), hk]; rfl
                | true =>
                  right
                  let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds)
                  have hsaltsLen' : salts.length = c := hsaltsLen
                  have hi_s : i < salts.length := by omega
                  have hi_e : i < (entries.take c).length := by omega
                  refine ⟨(entries.take c)[i]'hi_e, salts[i]'hi_s, rfl, ?_, (by simpa using hk)⟩
                  apply List.mem_append_left
                  rw [List.mem_map]
                  refine ⟨(⟨0, pos + i⟩, ((entries.take c)[i]'hi_e, salts[i]'hi_s)), ?_, rfl⟩
                  rw [unitBlocks_mem_iff]
                  refine ⟨i, (by rw [List.length_zip, hcurE_len, hsaltsLen, Nat.min_self]; exact hi), rfl, ?_⟩
                  rw [List.getElem_zip]
              · rcases hblk_kind b x htail_m with hhid | hrev
                · left
                  intro j hj
                  have htTail := (parseRuns_validTiling ops sid resolve wideCover (pos + c)
                    (expandRuns true rest) remSeeds hashes (entries.drop c) tail hrec).1
                  have hbnd := ValidTiling.mem_bounds htTail (List.mem_map.mpr ⟨(b, x), htail_m, rfl⟩)
                  dsimp only [Peak.ContainsIndex] at hj
                  have hbp : pos + c ≤ b.p := hbnd.2.1
                  have hnot : ¬ (pos ≤ j ∧ j < pos + c) := by omega
                  rw [segKindAt_append, hcur_tot]
                  simp only [hnot, ↓reduceIte]
                  exact hhid j hj
                · right
                  rcases hrev with ⟨r, salt, hbeq, hrm, hk⟩
                  exact ⟨r, salt, hbeq, List.mem_append_right _ hrm, hk⟩
            · intro x c' hx hle hall b hb
              by_cases hc'0 : c' = 0
              · subst hc'0; simp [cover] at hb
              · by_cases hx_lt : x < pos + c
                · have hend_le : x + c' ≤ pos + c := by
                    cases rest with
                    | nil => dsimp [sumLengths] at hle; omega
                    | cons c₂ rest₂ =>
                      have hc₂ : 1 ≤ c₂ := hpos_rest c₂ (List.mem_cons_self ..)
                      have hsegs_head : ∃ segs₂, segs = (true, c₂) :: segs₂ := by
                        dsimp [expandRuns, partitionInputRuns] at hpart
                        cases hsub_p : partitionInputRuns keep (pos + c + c₂) (expandRuns false rest₂) (entries.drop c) with
                        | none => simp [hsub_p] at hpart
                        | some p2 =>
                          simp only [hsub_p, Option.some.injEq, Prod.mk.injEq] at hpart
                          exact ⟨p2.1, hpart.1.symm⟩
                      rcases hsegs_head with ⟨segs₂, hsegs_eq⟩
                      refine Classical.byContradiction fun hgt => ?_
                      have h1 := hall (pos + c) ⟨by omega, by omega⟩
                      rw [segKindAt_append, hcur_tot] at h1
                      have hnot : ¬ (pos ≤ pos + c ∧ pos + c < pos + c) := by omega
                      simp only [hnot, ↓reduceIte, hsegs_eq, segKindAt] at h1
                      have hin₂ : pos + c ≤ pos + c ∧ pos + c < pos + c + c₂ := by omega
                      simp [hin₂] at h1
                  rcases cover_nested_subblock pos c x c' hx hend_le hb with ⟨anc, hanc_mem, hle_h, hsub_a⟩
                  rcases List.mem_iff_getElem.mp hanc_mem with ⟨ia, hia, hg_a⟩
                  refine ⟨anc, bSeeds[ia]'(by omega), List.mem_append_left _ ?_, hle_h, hsub_a⟩
                  rw [List.mem_iff_getElem]
                  refine ⟨ia, by rw [List.length_zip, hbLen, Nat.min_self]; exact hia, ?_⟩
                  rw [List.getElem_zip, hg_a]
                · have hx_ge : pos + c ≤ x := by omega
                  rcases hcov_sub x c' hx_ge (by dsimp [sumLengths] at hle; omega) (by
                    intro i hi
                    have h1 := hall i hi
                    rw [segKindAt_append, hcur_tot] at h1
                    have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
                    simp only [hnot, ↓reduceIte] at h1
                    exact h1) b hb with ⟨anc, sAnc, hm_c, hle_h, hsub_a⟩
                  exact ⟨anc, sAnc, List.mem_append_right _ hm_c, hle_h, hsub_a⟩

/-- Helper: `emitOutputRuns` succeeds and `parseRuns` over the emitted output reproduces `kept`
    and only `et.Subtree` blocks! -/
private theorem emitOutputRuns_and_parseRuns
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest)
    {height : Nat}
    (et : EvalTree Hash height 0)
    (recorded : List (Peak × Hash))
    (hrec_sub : ∀ b x, (b, x) ∈ recorded → et.Subtree ops.hashNode b x)
    (hrec_hid : ∀ b, b.Aligned → b.SubsetOf ⟨height, 0⟩ →
      (∀ bh ∈ et.blocks, b.SubsetOf bh.1 → bh.1.h ≤ b.h) →
      ∃ x, (b, x) ∈ recorded)
    (revealed : List (Nat × DigestRef × Seed))
    (coverSeeds : List (Peak × Seed))
    (wideCoverOut : Option (List (Peak × Seed)))
    (redact : Bool)
    (hmode_wc : redact = true → wideCoverOut = none)
    (hmode_false : redact = false → ∃ wc, wideCoverOut = some wc)
    (hcov_salt : ∀ anc sAnc, (anc, sAnc) ∈ coverSeeds →
      anc.Aligned ∧
      ∀ idx, anc.ContainsIndex idx →
        ∃ r, (idx, r, deriveSubseed ops.ggmLeft ops.ggmRight sid anc.h anc.p sAnc 0 idx) ∈ revealed)
    (hwc_salt : ∀ wc, wideCoverOut = some wc →
      ∀ b, b.Aligned →
        (∃ anc sAnc, (anc, sAnc) ∈ coverSeeds ∧ b.h ≤ anc.h ∧ b.SubsetOf anc) →
        ∃ s, deriveFromCover ops.ggmLeft ops.ggmRight sid wc b = some s ∧
          ∀ idx, b.ContainsIndex idx →
            ∃ r, (idx, r, deriveSubseed ops.ggmLeft ops.ggmRight sid b.h b.p s 0 idx) ∈ revealed)
    (hrev_pw : revealed.Pairwise (fun a b => a.1 < b.1))
    (hrev_sub : ∀ idx r salt, (idx, r, salt) ∈ revealed →
      et.Subtree ops.hashNode ⟨0, idx⟩ (ops.hashLeaf (resolve r) salt sid))
    (outRuns : List (Bool × Nat))
    (hblk_keep : ∀ bh ∈ et.blocks,
      (∀ i, bh.1.ContainsIndex i → segKindAt 0 i outRuns = some true) ∨
      (bh.1.p ≥ segTotal outRuns) ∨
      (∃ r salt, bh.1 = ⟨0, bh.1.p⟩ ∧ (bh.1.p, r, salt) ∈ revealed ∧
        segKindAt 0 bh.1.p outRuns = some false))
    (pos : Nat) (isHid : Bool) (runLens : List Nat)
    (kept : List (Nat × DigestRef × Seed))
    (hpos_runs : ∀ c ∈ runLens, 1 ≤ c)
    (hruns_sub : ∀ i v, segKindAt pos i (expandRuns isHid runLens) = some v → segKindAt 0 i outRuns = some v)
    (hprev_false : isHid = true → pos > 0 → segKindAt 0 (pos - 1) outRuns = some false)
    (hruns_end : pos + sumLengths runLens = segTotal outRuns)
    (hruns_le : segTotal outRuns ≤ 2 ^ height)
    (hrev_cov : ∀ x c, pos ≤ x → x + c ≤ pos + sumLengths runLens →
      (∀ i, x ≤ i ∧ i < x + c → segKindAt pos i (expandRuns isHid runLens) = some false) →
      ∀ b ∈ cover x c, ∃ anc sAnc, (anc, sAnc) ∈ coverSeeds ∧ b.h ≤ anc.h ∧ b.SubsetOf anc)
    (hkept_eq : kept = revealed.filter (fun t =>
      match segKindAt pos t.1 (expandRuns isHid runLens) with | some false => true | _ => false)) :
    ∃ outHashes derivedSeeds parsed,
      emitOutputRuns ops.ggmLeft ops.ggmRight sid recorded coverSeeds redact pos (expandRuns isHid runLens) =
        some (outHashes, derivedSeeds) ∧
      parseRuns ops sid resolve wideCoverOut pos (expandRuns isHid runLens)
        (if redact then derivedSeeds else []) outHashes (kept.map fun t => t.2.1) = some parsed ∧
      parsed.remSeeds = [] ∧ parsed.remHashes = [] ∧ parsed.remEntries = [] ∧
      parsed.revealed = kept ∧
      (∀ bh ∈ parsed.blocks, et.Subtree ops.hashNode bh.1 bh.2) ∧
      (redact = true → ∀ s ∈ derivedSeeds,
        ∃ (b anc : Peak) (sAnc : Seed), b.Aligned ∧ (anc, sAnc) ∈ coverSeeds ∧ b.h ≤ anc.h ∧ b.SubsetOf anc ∧
          s = deriveSubseed ops.ggmLeft ops.ggmRight sid anc.h anc.p sAnc b.h b.p ∧
          ∀ i, b.ContainsIndex i → segKindAt 0 i outRuns = some false) := by
  induction runLens generalizing pos isHid kept with
  | nil =>
    have hkept_nil : kept = [] := by rw [hkept_eq]; simp [expandRuns, segKindAt]
    subst hkept_nil
    refine ⟨[], [], ⟨[], [], [], [], [], []⟩, rfl, ?_, rfl, rfl, rfl, rfl,
      (by intro _ hm; cases hm), (by intro _ _ hm; cases hm)⟩
    cases redact <;> rfl
  | cons c rest ih =>
    have hc1 : 1 ≤ c := hpos_runs c (List.mem_cons_self ..)
    have hpos_rest : ∀ c' ∈ rest, 1 ≤ c' := fun c' hc' => hpos_runs c' (List.mem_cons_of_mem _ hc')
    have hsub_tl : ∀ i v, segKindAt (pos + c) i (expandRuns (!isHid) rest) = some v →
        segKindAt 0 i outRuns = some v := by
      intro i v hv
      have hb := segKindAt_bounds (pos + c) i (expandRuns (!isHid) rest) v hv
      apply hruns_sub i v
      dsimp [expandRuns, segKindAt]
      have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
      simp [hnot, hv]
    have hcov_tl : ∀ x c', pos + c ≤ x → x + c' ≤ pos + c + sumLengths rest →
        (∀ i, x ≤ i ∧ i < x + c' → segKindAt (pos + c) i (expandRuns (!isHid) rest) = some false) →
        ∀ b ∈ cover x c', ∃ anc sAnc, (anc, sAnc) ∈ coverSeeds ∧ b.h ≤ anc.h ∧ b.SubsetOf anc := by
      intro x c' hx hle hall b hb
      apply hrev_cov x c' (by omega) (by dsimp [sumLengths]; omega) _ b hb
      intro i hi
      have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
      simp [expandRuns, segKindAt, hnot, hall i hi]
    cases isHid with
    | true =>
      have hkept_tl : kept = revealed.filter (fun t =>
          match segKindAt (pos + c) t.1 (expandRuns false rest) with | some false => true | _ => false) := by
        rw [hkept_eq]
        apply List.filter_congr
        intro t _
        rw [expandRuns_true]
        dsimp only [segKindAt]
        by_cases hin : pos ≤ t.1 ∧ t.1 < pos + c
        · simp only [hin, and_self, ↓reduceIte]
          have hnot_tl : segKindAt (pos + c) t.1 (expandRuns false rest) = none := by
            cases h : segKindAt (pos + c) t.1 (expandRuns false rest) with
            | none => rfl
            | some v => have := segKindAt_bounds (pos + c) t.1 _ v h; omega
          rw [hnot_tl]
        · simp only [hin, ↓reduceIte]
      rcases ih (pos + c) false kept hpos_rest hsub_tl (by intro h; cases h)
          (by dsimp [sumLengths] at hruns_end; omega) hcov_tl hkept_tl with
        ⟨tailH, tailS, tailP, hemitT, hparseT, hremST, hremHT, hremET, hrevT, hsubT, hsecT⟩
      have hlook_all : ∀ b ∈ cover pos c, ∃ hVal, lookupRecorded recorded b = some hVal ∧
          et.Subtree ops.hashNode b hVal := by
        intro b hb
        have hvt := cover_validTiling pos c
        have hbal := validTiling_mem_aligned hvt hb
        have hbnd := ValidTiling.mem_bounds hvt hb
        have hsub_root : b.SubsetOf ⟨height, 0⟩ := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size, sumLengths] at hbnd hruns_end hruns_le ⊢; omega
        have hno_sup : ∀ bh ∈ et.blocks, b.SubsetOf bh.1 → bh.1.h ≤ b.h := by
          intro bh hbh hsub_bh
          rcases hblk_keep bh hbh with hhid | hge_tot | ⟨_, _, hbeq, _, _⟩
          · have hbh_lo : pos ≤ bh.1.p := by
              by_cases hp0 : pos = 0
              · omega
              · refine Classical.byContradiction fun hlt => ?_
                have hprev_f := hprev_false rfl (by omega)
                have hcont_pm1 : bh.1.ContainsIndex (pos - 1) := by
                  have h1 := hbnd.2.1; have h2 := hsub_bh.1; have h3 := hsub_bh.2; have h4 := b.size_pos
                  dsimp [Peak.ContainsIndex, Peak.endExcl] at h3 ⊢; omega
                have := hhid (pos - 1) hcont_pm1
                rw [hprev_f] at this; cases this
            have hbh_hi : bh.1.endExcl ≤ pos + c := by
              cases rest with
              | nil =>
                dsimp [sumLengths] at hruns_end
                refine Classical.byContradiction fun hgt => ?_
                have hcont_e : bh.1.ContainsIndex (pos + c) := by
                  have h1 := hbnd.2.2; have h2 := hsub_bh.1; have h3 := b.size_pos
                  dsimp [Peak.ContainsIndex, Peak.endExcl] at h1 hgt ⊢; omega
                have h1 := segKindAt_bounds 0 (pos + c) outRuns true (hhid (pos + c) hcont_e)
                omega
              | cons c₂ rest₂ =>
                have hc₂ : 1 ≤ c₂ := hpos_rest c₂ (List.mem_cons_self ..)
                have hnext_f : segKindAt 0 (pos + c) outRuns = some false := by
                  apply hsub_tl (pos + c) false
                  dsimp [expandRuns, segKindAt]
                  have hin : pos + c ≤ pos + c ∧ pos + c < pos + c + c₂ := by omega
                  simp [hin]
                refine Classical.byContradiction fun hgt => ?_
                have hcont_e : bh.1.ContainsIndex (pos + c) := by
                  have h1 := hbnd.2.2; have h2 := hsub_bh.1; have h3 := b.size_pos
                  dsimp [Peak.ContainsIndex, Peak.endExcl] at h1 hgt ⊢; omega
                have := hhid (pos + c) hcont_e
                rw [hnext_f] at this; cases this
            have hbh_al : bh.1.Aligned :=
              validTiling_mem_aligned (et.tilingEval ops.hashNode |>.validTiling (Nat.dvd_zero _))
                (List.mem_map.mpr ⟨bh, hbh, rfl⟩)
            exact cover_block_maximal pos c hb bh.1 hbh_al hbh_lo hbh_hi hsub_bh
          · dsimp [Peak.SubsetOf, Peak.endExcl, sumLengths] at hsub_bh hbnd hruns_end
            have := b.size_pos; have := hbnd.2.2; omega
          · rw [hbeq]; exact Nat.zero_le _
        rcases hrec_hid b hbal hsub_root hno_sup with ⟨x0, hm0⟩
        rcases lookupRecorded_some_of_mem recorded b x0 hm0 with ⟨x', hlk, hm'⟩
        exact ⟨x', hlk, hrec_sub b x' hm'⟩
      rcases mapOption_some_of_forall (lookupRecorded recorded) (cover pos c)
          (fun b hb => let ⟨v, hv, _⟩ := hlook_all b hb; ⟨v, hv⟩) with ⟨hs, hmap_hs⟩
      have hlen_hs : hs.length = (cover pos c).length := mapOption_length _ _ _ hmap_hs
      refine ⟨hs ++ tailH, tailS, { tailP with blocks := (cover pos c).zip hs ++ tailP.blocks },
        ?_, ?_, hremST, hremHT, hremET, hrevT, ?_, hsecT⟩
      · rw [expandRuns_true]; dsimp only [emitOutputRuns]; rw [hmap_hs, hemitT]
      · rw [expandRuns_true]; dsimp only [parseRuns]
        have hnotlt : ¬ ((hs ++ tailH).length < (cover pos c).length) := by rw [List.length_append, hlen_hs]; omega
        simp only [hnotlt, ↓reduceIte, show (hs ++ tailH).take (cover pos c).length = hs by
          rw [← hlen_hs, List.take_left], show (hs ++ tailH).drop (cover pos c).length = tailH by
          rw [← hlen_hs, List.drop_left]]
        rw [hparseT]
      · intro bh hbh
        rw [List.mem_append] at hbh
        rcases hbh with hcur | htl_m
        · rcases List.mem_iff_getElem.mp hcur with ⟨i, hi, heq⟩
          rw [List.length_zip, hlen_hs, Nat.min_self] at hi
          rw [List.getElem_zip] at heq
          have hlk_i := mapOption_getElem (lookupRecorded recorded) (cover pos c) hs hmap_hs i hi
          rcases hlook_all (cover pos c)[i] (List.getElem_mem hi) with ⟨v, hv, hsub_v⟩
          rw [hv] at hlk_i; injection hlk_i with hveq
          rw [← heq, ← hveq]; exact hsub_v
        · exact hsubT bh htl_m
    | false =>
      have hprev_next : ∀ (_ : true = true), pos + c > 0 → segKindAt 0 (pos + c - 1) outRuns = some false := by
        intro _ _
        apply hruns_sub (pos + c - 1) false
        dsimp [expandRuns, segKindAt]
        have hin : pos ≤ pos + c - 1 ∧ pos + c - 1 < pos + c := by omega
        simp [hin]
      let keptTail := revealed.filter (fun t =>
        match segKindAt (pos + c) t.1 (expandRuns true rest) with | some false => true | _ => false)
      rcases ih (pos + c) true keptTail hpos_rest hsub_tl hprev_next
          (by dsimp [sumLengths] at hruns_end; omega) hcov_tl rfl with
        ⟨tailH, tailS, tailP, hemitT, hparseT, hremST, hremHT, hremET, hrevT, hsubT, hsecT⟩
      -- Every `b ∈ cover pos c` is contained in some `(anc, sAnc) ∈ coverSeeds`!
      have hcur_cov : ∀ b ∈ cover pos c,
          ∃ anc sAnc, (anc, sAnc) ∈ coverSeeds ∧ b.h ≤ anc.h ∧ b.SubsetOf anc := by
        apply hrev_cov pos c (Nat.le_refl _) (by dsimp [sumLengths]; omega)
        intro i hi; dsimp [expandRuns, segKindAt]; simp [hi]
      -- Compute the derived block seeds `ss` for `cover pos c` (under `redact = true` or `wideCoverOut = some wc`)!
      have hcur_seeds_spec : ∃ ss,
          (redact = true → mapOption (deriveFromCover ops.ggmLeft ops.ggmRight sid coverSeeds) (cover pos c) = some ss) ∧
          (∀ wc, wideCoverOut = some wc → mapOption (deriveFromCover ops.ggmLeft ops.ggmRight sid wc) (cover pos c) = some ss) ∧
          ss.length = (cover pos c).length ∧
          (∀ b s, (b, s) ∈ (cover pos c).zip ss →
            ∀ idx, b.ContainsIndex idx →
              ∃ r, (idx, r, deriveSubseed ops.ggmLeft ops.ggmRight sid b.h b.p s 0 idx) ∈ revealed) ∧
          (redact = true → ∀ s ∈ ss,
            ∃ (b anc : Peak) (sAnc : Seed), b.Aligned ∧ (anc, sAnc) ∈ coverSeeds ∧ b.h ≤ anc.h ∧ b.SubsetOf anc ∧
              s = deriveSubseed ops.ggmLeft ops.ggmRight sid anc.h anc.p sAnc b.h b.p ∧
              ∀ i, b.ContainsIndex i → segKindAt 0 i outRuns = some false) := by
        cases hred : redact with
        | true =>
          have hwc_none : wideCoverOut = none := hmode_wc hred
          have hder_each : ∀ b ∈ cover pos c,
              ∃ s anc sAnc, (anc, sAnc) ∈ coverSeeds ∧ b.h ≤ anc.h ∧ b.SubsetOf anc ∧
                deriveFromCover ops.ggmLeft ops.ggmRight sid coverSeeds b = some s ∧
                s = deriveSubseed ops.ggmLeft ops.ggmRight sid anc.h anc.p sAnc b.h b.p := by
            intro b hb
            rcases hcur_cov b hb with ⟨anc, sAnc, hm, hle, hsub⟩
            rcases deriveFromCover_some_of_mem ops.ggmLeft ops.ggmRight sid coverSeeds b anc sAnc hm hle hsub with
              ⟨anc', sAnc', hm', hle', hsub', heq⟩
            exact ⟨_, anc', sAnc', hm', hle', hsub', heq, rfl⟩
          rcases mapOption_some_of_forall (deriveFromCover ops.ggmLeft ops.ggmRight sid coverSeeds) (cover pos c)
              (fun b hb => let ⟨s, _, _, _, _, _, heq, _⟩ := hder_each b hb; ⟨s, heq⟩) with ⟨ss, hmap_ss⟩
          have hlen_ss := mapOption_length _ _ _ hmap_ss
          refine ⟨ss, (fun _ => hmap_ss), (fun wc hwc => by rw [hwc_none] at hwc; cases hwc), hlen_ss, ?_, ?_⟩
          · intro b s hmem_z idx hcont
            rcases List.mem_iff_getElem.mp hmem_z with ⟨i, hi, heq⟩
            rw [List.length_zip, hlen_ss, Nat.min_self] at hi
            rw [List.getElem_zip] at heq
            have hb_eq : b = (cover pos c)[i] := congrArg Prod.fst heq.symm
            have hder_i := mapOption_getElem (deriveFromCover ops.ggmLeft ops.ggmRight sid coverSeeds) (cover pos c) ss hmap_ss i hi
            rcases hder_each (cover pos c)[i] (List.getElem_mem hi) with ⟨s', anc, sAnc, hm, hle, hsub, hder', hs'⟩
            rw [hder'] at hder_i; injection hder_i with hs_eq
            have hs_eq2 : s = s' := (congrArg Prod.snd heq.symm).trans hs_eq.symm
            subst hb_eq; subst hs_eq2; rw [hs']
            rcases hcov_salt anc sAnc hm with ⟨hal_anc, hidx_anc⟩
            have hal_b := validTiling_mem_aligned (cover_validTiling pos c) (List.getElem_mem hi)
            have hleaf_sub : (Peak.mk 0 idx).SubsetOf (cover pos c)[i] := by
              dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl, Peak.size] at hcont ⊢; omega
            rw [deriveSubseed_trans ops.ggmLeft ops.ggmRight sid anc (cover pos c)[i] ⟨0, idx⟩ sAnc
                hal_anc hal_b (Nat.zero_le _) hle hleaf_sub hsub]
            exact hidx_anc idx ⟨by dsimp [Peak.ContainsIndex, Peak.SubsetOf] at hcont hsub; omega,
                                by dsimp [Peak.ContainsIndex, Peak.SubsetOf] at hcont hsub; omega⟩
          · intro _ s hs_mem
            rcases List.mem_iff_getElem.mp hs_mem with ⟨i, hi, heq⟩
            have hi_b : i < (cover pos c).length := by omega
            have hder_i := mapOption_getElem (deriveFromCover ops.ggmLeft ops.ggmRight sid coverSeeds) (cover pos c) ss hmap_ss i hi_b
            rcases hder_each (cover pos c)[i] (List.getElem_mem hi_b) with ⟨s', anc, sAnc, hm, hle, hsub, hder', hs'⟩
            rw [hder'] at hder_i; injection hder_i with hs_eq
            have hal_b := validTiling_mem_aligned (cover_validTiling pos c) (List.getElem_mem hi_b)
            have hbnd_b := ValidTiling.mem_bounds (cover_validTiling pos c) (List.getElem_mem hi_b)
            refine ⟨(cover pos c)[i], anc, sAnc, hal_b, hm, hle, hsub, ?_, ?_⟩
            · rw [← heq, ← hs_eq, hs']
            · intro j hj
              apply hruns_sub j false
              dsimp [expandRuns, segKindAt]
              dsimp [Peak.ContainsIndex] at hj
              have hin : pos ≤ j ∧ j < pos + c := by omega
              simp [hin]
        | false =>
          cases hwc : wideCoverOut with
          | none => rcases hmode_false hred with ⟨_, h⟩; rw [hwc] at h; cases h
          | some wc =>
            have hder_each : ∀ b ∈ cover pos c,
                ∃ s, deriveFromCover ops.ggmLeft ops.ggmRight sid wc b = some s ∧
                  ∀ idx, b.ContainsIndex idx →
                    ∃ r, (idx, r, deriveSubseed ops.ggmLeft ops.ggmRight sid b.h b.p s 0 idx) ∈ revealed := by
              intro b hb
              exact hwc_salt wc hwc b (validTiling_mem_aligned (cover_validTiling pos c) hb) (hcur_cov b hb)
            rcases mapOption_some_of_forall (deriveFromCover ops.ggmLeft ops.ggmRight sid wc) (cover pos c)
                (fun b hb => let ⟨s, hs, _⟩ := hder_each b hb; ⟨s, hs⟩) with ⟨ss, hmap_ss⟩
            have hlen_ss := mapOption_length _ _ _ hmap_ss
            refine ⟨ss, (by intro h; cases h), (fun wc' hwc' => by injection hwc' with h'; subst h'; exact hmap_ss),
              hlen_ss, ?_, (by intro h; cases h)⟩
            intro b s hmem_z idx hcont
            rcases List.mem_iff_getElem.mp hmem_z with ⟨i, hi, heq⟩
            rw [List.length_zip, hlen_ss, Nat.min_self] at hi
            rw [List.getElem_zip] at heq
            have hder_i := mapOption_getElem (deriveFromCover ops.ggmLeft ops.ggmRight sid wc) (cover pos c) ss hmap_ss i hi
            rcases hder_each (cover pos c)[i] (List.getElem_mem hi) with ⟨s', hs', hidx'⟩
            rw [hs'] at hder_i; injection hder_i with hs_eq
            have hb_eq : b = (cover pos c)[i] := congrArg Prod.fst heq.symm
            have hs_eq2 : s = s' := (congrArg Prod.snd heq.symm).trans hs_eq.symm
            subst hb_eq; subst hs_eq2
            exact hidx' idx hcont
      rcases hcur_seeds_spec with ⟨ss, hss_red, hss_wc, hlen_ss, hss_salt, hss_sec⟩
      -- Show `kept = keptCur ++ keptTail` where `keptCur` has length `c` and matches `expandBlockSeeds ((cover pos c).zip ss)`!
      let keptCur := revealed.filter (fun t => decide (pos ≤ t.1 ∧ t.1 < pos + c))
      have hall_cur : ∀ i, i < c → ∃ r s, (pos + i, r, s) ∈ revealed := by
        intro i hi
        rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight sid pos c (cover pos c) ss
            (cover_validTiling pos c) hlen_ss i hi with ⟨b, s, hmz, hcb, _⟩
        rcases hss_salt b s hmz (pos + i) hcb with ⟨r, hr⟩
        exact ⟨r, _, hr⟩
      rcases pairwise_filter_range revealed hrev_pw pos c hall_cur with ⟨hlen_cur, hget_cur⟩
      have hkept_split : kept = keptCur ++ keptTail := by
        rw [hkept_eq]
        have hpart_f : ∀ (xs : List (Nat × DigestRef × Seed)),
            xs.Pairwise (fun a b => a.1 < b.1) →
            xs.filter (fun t => match segKindAt pos t.1 (expandRuns false (c :: rest)) with | some false => true | _ => false) =
              xs.filter (fun t => decide (pos ≤ t.1 ∧ t.1 < pos + c)) ++
              xs.filter (fun t => match segKindAt (pos + c) t.1 (expandRuns true rest) with | some false => true | _ => false) := by
          intro xs hpw
          induction hpw with
          | nil => rfl
          | @cons hd tl hrel _ ihp =>
            simp only [List.filter_cons]
            by_cases hin : pos ≤ hd.1 ∧ hd.1 < pos + c
            · have hsk_hd : segKindAt pos hd.1 (expandRuns false (c :: rest)) = some false := by
                simp [expandRuns, segKindAt, hin]
              have hsk_tl : segKindAt (pos + c) hd.1 (expandRuns true rest) = none := by
                cases h : segKindAt (pos + c) hd.1 (expandRuns true rest) with
                | none => rfl
                | some v => have := segKindAt_bounds (pos + c) hd.1 _ v h; omega
              simp only [hsk_hd, hin, and_self, decide_true, hsk_tl, List.cons_append]
              exact congrArg (hd :: ·) ihp
            · have hdec_f : decide (pos ≤ hd.1 ∧ hd.1 < pos + c) = false := decide_eq_false hin
              have hsk_eq : segKindAt pos hd.1 (expandRuns false (c :: rest)) =
                  segKindAt (pos + c) hd.1 (expandRuns true rest) := by
                simp [expandRuns, segKindAt, hin]
              simp only [hdec_f, hsk_eq]
              cases hst : segKindAt (pos + c) hd.1 (expandRuns true rest) with
              | none => exact ihp
              | some b =>
                cases b with
                | true => exact ihp
                | false =>
                  have hgt_tl : tl.filter (fun t => decide (pos ≤ t.1 ∧ t.1 < pos + c)) = [] := by
                    rw [List.filter_eq_nil_iff]
                    intro t ht
                    have h1 := hrel t ht
                    have h2 := segKindAt_bounds (pos + c) hd.1 _ false hst
                    simp; omega
                  rw [ihp, hgt_tl, List.nil_append]
                  rfl
        exact hpart_f revealed hrev_pw
      -- Now match `expandBlockSeeds ((cover pos c).zip ss)` with `keptCur.map (·.2.2)`!
      let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip ss)
      have hsalts_len : salts.length = c :=
        expandBlockSeeds_length ops.ggmLeft ops.ggmRight sid pos c (cover pos c) ss
          (cover_validTiling pos c) hlen_ss
      have hcur_rev_eq :
          (unitBlocks pos ((keptCur.map fun t => t.2.1).zip salts)).map (fun x => (x.1.p, x.2.1, x.2.2)) =
            keptCur := by
        apply List.ext_getElem
        · rw [List.length_map, unitBlocks_length, List.length_zip, List.length_map, hlen_cur, hsalts_len, Nat.min_self]
        · intro i hi₁ hi₂
          have hic : i < c := by rw [← hlen_cur]; exact hi₂
          rcases hget_cur i hic with ⟨hidx_i, hmem_i⟩
          rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight sid pos c (cover pos c) ss
              (cover_validTiling pos c) hlen_ss i hic with ⟨b, s, hmz, hcb, hget_s⟩
          rcases hss_salt b s hmz (pos + i) hcb with ⟨r', hr'⟩
          have huniq := pairwise_unique_idx hrev_pw
            (show (pos + i, (keptCur[i]'hi₂).2.1, (keptCur[i]'hi₂).2.2) ∈ revealed by
              rw [← hidx_i]; exact hmem_i) hr'
          simp only [List.getElem_map]
          have hsalts_i : i < salts.length := by rw [hsalts_len]; exact hic
          have hub_i : (unitBlocks pos ((keptCur.map fun t => t.2.1).zip salts))[i]'(by
              rw [unitBlocks_length, List.length_zip, List.length_map, hlen_cur, hsalts_len, Nat.min_self]; exact hic) =
              (⟨0, pos + i⟩, ((keptCur[i]'hi₂).2.1, salts[i]'hsalts_i)) := by
            have hget_ub : ∀ {α : Type} (p0 : Nat) (xs : List α) (k : Nat) (hk : k < xs.length),
                (unitBlocks p0 xs)[k]'(by rw [unitBlocks_length]; exact hk) = (⟨0, p0 + k⟩, xs[k]) := by
              intro α p0 xs
              induction xs generalizing p0 with
              | nil => intro _ hk; cases hk
              | cons _ tl ihu =>
                intro k hk
                cases k with
                | zero => rfl
                | succ j =>
                  simp only [unitBlocks, List.getElem_cons_succ]
                  rw [ihu (p0 + 1) j (Nat.lt_of_succ_lt_succ hk)]
                  exact Prod.ext (congrArg (Peak.mk 0) (by omega)) rfl
            rw [hget_ub pos ((keptCur.map fun t => t.2.1).zip salts) i
              (by rw [List.length_zip, List.length_map, hlen_cur, hsalts_len, Nat.min_self]; exact hic)]
            simp only [List.getElem_zip, List.getElem_map]
          rw [hub_i]
          ext
          · exact hidx_i.symm
          · rfl
          · dsimp only [salts]; rw [hget_s, ← huniq.2]
      refine ⟨tailH, if redact then ss ++ tailS else tailS,
        { tailP with
          blocks := unitBlocks pos (((keptCur.map fun t => t.2.1).zip salts).map
              fun rs => ops.hashLeaf (resolve rs.1) rs.2 sid) ++ tailP.blocks
          revealed := keptCur ++ tailP.revealed
          revealedCover := (cover pos c).zip ss ++ tailP.revealedCover },
        ?_, ?_, hremST, hremHT, hremET, ?_, ?_, ?_⟩
      · rw [expandRuns_false]; dsimp only [emitOutputRuns]; rw [hemitT]
        cases hred : redact with
        | true => simp [hss_red hred]
        | false => rfl
      · rw [expandRuns_false]; dsimp only [parseRuns]
        rw [hkept_split, List.map_append]
        have hobs_out :
            obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCoverOut (cover pos c)
              (if redact then (if redact then ss ++ tailS else tailS) else []) =
            some (ss, if redact then tailS else []) := by
          cases hred : redact with
          | true =>
            rw [hmode_wc hred]; dsimp [obtainBlockSeeds]
            have hnotlt : ¬ ((ss ++ tailS).length < (cover pos c).length) := by rw [List.length_append, hlen_ss]; omega
            simp only [hnotlt, ↓reduceIte,
              show (ss ++ tailS).take (cover pos c).length = ss by rw [← hlen_ss, List.take_left],
              show (ss ++ tailS).drop (cover pos c).length = tailS by rw [← hlen_ss, List.drop_left]]
          | false =>
            cases hwc : wideCoverOut with
            | none => rcases hmode_false hred with ⟨_, h⟩; rw [hwc] at h; cases h
            | some wc =>
              dsimp [obtainBlockSeeds]
              rw [hss_wc wc hwc]
        rw [hobs_out]
        have hlen_ent : ¬ ((keptCur.map (fun t => t.2.1) ++ keptTail.map (fun t => t.2.1)).length < c) := by
          rw [List.length_append, List.length_map, hlen_cur]; omega
        simp only [hlen_ent, ↓reduceIte,
          show (keptCur.map (fun t => t.2.1) ++ keptTail.map (fun t => t.2.1)).take c = keptCur.map (fun t => t.2.1) by
            rw [show c = (keptCur.map fun t => t.2.1).length by rw [List.length_map, hlen_cur], List.take_left],
          show (keptCur.map (fun t => t.2.1) ++ keptTail.map (fun t => t.2.1)).drop c = keptTail.map (fun t => t.2.1) by
            rw [show c = (keptCur.map fun t => t.2.1).length by rw [List.length_map, hlen_cur], List.drop_left]]
        rw [hparseT, hcur_rev_eq]
      · rw [hkept_split, hrevT]
      · intro bh hbh
        rcases bh with ⟨b₀, x₀⟩
        rw [List.mem_append] at hbh
        rcases hbh with hcur_b | htl_b
        · rw [unitBlocks_mem_iff] at hcur_b
          rcases hcur_b with ⟨i, hi, rfl, hx⟩
          rw [List.length_map, List.length_zip, List.length_map, hlen_cur, hsalts_len, Nat.min_self] at hi
          simp only [List.getElem_map, List.getElem_zip] at hx
          rcases hget_cur i hi with ⟨hidx_i, hmem_i⟩
          rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight sid pos c (cover pos c) ss
              (cover_validTiling pos c) hlen_ss i hi with ⟨b, s, hmz, hcb, hget_s⟩
          rcases hss_salt b s hmz (pos + i) hcb with ⟨r', hr'⟩
          have hi_k : i < keptCur.length := by rw [hlen_cur]; exact hi
          have huniq := pairwise_unique_idx hrev_pw
            (show (pos + i, (keptCur[i]'hi_k).2.1, (keptCur[i]'hi_k).2.2) ∈ revealed by
              rw [← hidx_i]; exact hmem_i) hr'
          rw [hx]; dsimp only [salts]; rw [hget_s, ← huniq.2]
          exact hrev_sub (pos + i) (keptCur[i]'hi_k).2.1 (keptCur[i]'hi_k).2.2
            (by rw [← hidx_i]; exact hmem_i)
        · exact hsubT (b₀, x₀) htl_b
      · intro hred s hs_m
        simp only [hred, ↓reduceIte, List.mem_append] at hs_m
        rcases hs_m with hcur_s | htl_s
        · exact hss_sec hred s hcur_s
        · exact hsecT hred s htl_s

/-- **§8.1 Empty-Slice Theorem:**
    Slicing a verified proof by `keep` returns `none` whenever zero revealed leaves satisfy `keep`. -/
theorem sliceProof_empty
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (keep : Nat → Bool) (redact : Bool)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hver : verifyProofDetail ops domain proof resolve = some (root, revealed))
    (hempty : revealed.filter (fun t => keep t.1) = []) :
    sliceProof ops proof resolve keep redact = none := by
  unfold verifyProofDetail at hver
  unfold sliceProof
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr]
  | true =>
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver ⊢
    rcases headerChecksOk_unpack ops proof hhdr with ⟨_, _, _, _, hpos_rl, _, _⟩
    by_cases hskip : (!redact && !(match proof.seedMode with
        | .prefix => true | .looseStep => 2 ^ proof.height - proof.unwritten == 1 | .revealed => false)) = true
    · simp only [hskip, ↓reduceIte]
    · simp only [hskip, ↓reduceIte]
      cases hwc : wideCoverForProof proof with
      | none => simp [hwc]
      | some wcPair =>
        rcases wcPair with ⟨wideCover, initSeeds⟩
        simp only [hwc] at hver ⊢
        cases hpr : parseRuns ops proof.seqId resolve wideCover 0
            (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries with
        | none => simp [hpr]
        | some parsed =>
          simp only [hpr] at hver ⊢
          by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
          · simp [hrem] at hver
          · simp only [hrem, ↓reduceIte] at hver ⊢
            have hremE : parsed.remEntries = [] := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
              exact Classical.byContradiction fun hne => hrem (Or.inr hne)
            have hrev_eq : parsed.revealed = revealed := by
              cases hstk : feedBlocks ops.hashNode []
                  ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                    fun bh => (bh.1.h, bh.2)) with
              | nil => rw [hstk] at hver; cases hver
              | cons hd tl =>
                cases tl with
                | cons _ _ => rw [hstk] at hver; cases hver
                | nil =>
                  rw [hstk] at hver; dsimp only at hver
                  rcases hd with ⟨topH, r⟩
                  by_cases hc : (topH == proof.height &&
                      ops.verify proof.author (ops.hashSign domain r proof.seqId proof.height) proof.signature) = true
                  · simp only [hc, ↓reduceIte] at hver
                    injection hver with hpair
                    exact congrArg Prod.snd hpair
                  · simp only [hc, ↓reduceIte] at hver; cases hver
            rcases partitionInputRuns_of_parseRuns ops proof.seqId resolve wideCover keep 0
                proof.firstHidden proof.runLengths initSeeds proof.hashes proof.entries parsed
                hpos_rl hpr hremE with ⟨segs0, outE, hpart, _, _, hout_eq, _, _, _, _⟩
            rw [hpart]
            have hout_nil : outE = [] := by rw [hout_eq, hrev_eq, hempty]; rfl
            simp [hout_nil]

/-- **§8.1 End-to-End Slicing Completeness & Seed Confinement Theorem:**
    For any verified `PeakProof` and any non-empty kept subset of its revealed leaves
    (requiring `redact = true` or `proof.seedMode = .prefix` or `LooseStep` with `n = 1`),
    `sliceProof` succeeds, returns a proof verifying to the **exact same root** and **exact
    filtered revealed triples**, and when `redact = true` sets `seedMode = .revealed`,
    `unwritten = 0`, and confines every output seed to blocks disjoint from all hidden leaves! -/
theorem sliceProof_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (keep : Nat → Bool) (redact : Bool)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hver : verifyProofDetail ops domain proof resolve = some (root, revealed))
    (hne : revealed.filter (fun t => keep t.1) ≠ [])
    (hmode_ok : redact = true ∨ proof.seedMode = .prefix ∨
      (proof.seedMode = .looseStep ∧ 2 ^ proof.height - proof.unwritten = 1)) :
    ∃ sliced,
      sliceProof ops proof resolve keep redact = some (sliced, revealed.filter (fun t => keep t.1)) ∧
      verifyProofDetail ops domain sliced resolve = some (root, revealed.filter (fun t => keep t.1)) ∧
      (redact = true →
        sliced.seedMode = .revealed ∧
        sliced.unwritten = 0 ∧
        ∀ s ∈ sliced.seeds,
          ∃ (b anc : Peak) (sAnc : Seed), b.Aligned ∧ b.h ≤ anc.h ∧ b.SubsetOf anc ∧
            s = deriveSubseed ops.ggmLeft ops.ggmRight proof.seqId anc.h anc.p sAnc b.h b.p ∧
            (∀ idx, anc.ContainsIndex idx → ∃ r, (idx, r, deriveSubseed ops.ggmLeft ops.ggmRight proof.seqId anc.h anc.p sAnc 0 idx) ∈ revealed) ∧
            (∀ i, b.ContainsIndex i → ∃ r s', (i, r, s') ∈ revealed ∧ keep i = true)) := by
  unfold verifyProofDetail at hver
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr] at hver
  | true =>
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    rcases headerChecksOk_unpack ops proof hhdr with ⟨hpub, hh64, huw, hrl_ne, hpos_rl, hsum_rl, _⟩
    let n := 2 ^ proof.height - proof.unwritten
    have hn1 : 1 ≤ n := by dsimp [n]; omega
    cases hwc : wideCoverForProof proof with
    | none => simp [hwc] at hver
    | some wcPair =>
      rcases wcPair with ⟨wideCover, initSeeds⟩
      simp only [hwc] at hver
      cases hpr : parseRuns ops proof.seqId resolve wideCover 0
          (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries with
      | none => simp [hpr] at hver
      | some parsed =>
        simp only [hpr] at hver
        by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
        · simp [hrem] at hver
        · simp only [hrem] at hver
          have hremS : parsed.remSeeds = [] := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
            exact Classical.byContradiction fun hne' => hrem (Or.inl (Or.inl hne'))
          have hremH : parsed.remHashes = [] := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
            exact Classical.byContradiction fun hne' => hrem (Or.inl (Or.inr hne'))
          have hremE : parsed.remEntries = [] := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
            exact Classical.byContradiction fun hne' => hrem (Or.inr hne')
          let allBlocks := parsed.blocks ++ unwrittenBlocks ops proof.pad n proof.unwritten
          -- Unpack `feedBlocks` and Ed25519 signature check from `hver`:
          cases hstk : feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) with
          | nil => change (match feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) with | _ => _) = _ at hver; rw [hstk] at hver; cases hver
          | cons hd tl =>
            cases tl with
            | cons _ _ => change (match feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) with | _ => _) = _ at hver; rw [hstk] at hver; cases hver
            | nil =>
              rcases hd with ⟨topH, r⟩
              change (match feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) with | _ => _) = _ at hver
              rw [hstk] at hver
              dsimp only at hver
              by_cases hcond : (topH == proof.height &&
                  ops.verify proof.author (ops.hashSign domain r proof.seqId proof.height) proof.signature) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hver
                rcases hver with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨rfl, hsig_ok⟩
                -- Build `EvalTree` for `allBlocks` and link `feedBlocksTracked`!
                rcases parseRuns_validTiling ops proof.seqId resolve wideCover 0
                    (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries
                    parsed hpr with ⟨htParsed, hrevMem⟩
                rw [sumLengths_expandRuns, hsum_rl] at htParsed
                have htAll : ValidTiling 0 (2 ^ proof.height) (allBlocks.map Prod.fst) := by
                  have htU : ValidTiling (0 + n) proof.unwritten ((unwrittenBlocks ops proof.pad n proof.unwritten).map Prod.fst) := by
                    simpa [Nat.zero_add] using headerChecksOk_unwrittenBlocks_validTiling ops proof hhdr n
                  have htApp := ValidTiling.append htParsed htU
                  have heqSize : n + proof.unwritten = 2 ^ proof.height := by dsimp [n]; omega
                  rw [heqSize] at htApp
                  simpa [allBlocks, List.map_append] using htApp
                rcases validTiling_exists_evalTree proof.height 0 (Nat.dvd_zero _) allBlocks htAll with
                  ⟨et, het_blocks⟩
                have het_root : et.root ops.hashNode = root := by
                  have hte := et.tilingEval ops.hashNode
                  have hfb_et := hte.feedBlocks_eq ops.hashNode hh64 [] (by intro _ hm; cases hm)
                  rw [het_blocks, hstk] at hfb_et
                  injection hfb_et with heq
                  injection heq with _ hr
                  exact hr.symm
                let tracked := feedBlocksTracked ops.hashNode [] [] allBlocks
                have hrec_sub : ∀ b x, (b, x) ∈ tracked.2 → et.Subtree ops.hashNode b x := by
                  intro b x hm
                  exact feedBlocksTracked_only_subtrees ops.hashNode et hh64 (by rwa [het_blocks])
                have hrec_hid : ∀ b, b.Aligned → b.SubsetOf ⟨proof.height, 0⟩ →
                    (∀ bh ∈ et.blocks, b.SubsetOf bh.1 → bh.1.h ≤ b.h) →
                    ∃ x, (b, x) ∈ tracked.2 := by
                  intro b hbal hsub hnosup
                  rcases slicing_records_maximal_subblock ops.hashNode et hh64 (Nat.dvd_zero _) [] []
                      (by intro _ h; cases h) b hbal hsub hnosup with ⟨x, hxm, _⟩
                  rw [het_blocks] at hxm
                  exact ⟨x, hxm⟩
                have hmem_sub : ∀ {h' P' : Nat} (t' : EvalTree Hash h' P') (bh : Peak × Hash),
                    bh ∈ t'.blocks → t'.Subtree ops.hashNode bh.1 bh.2 := by
                  intro h' P' t'
                  induction t' with
                  | cut _ _ _ =>
                    intro bh hbm'
                    simp only [EvalTree.blocks, List.mem_singleton] at hbm'
                    subst hbm'; exact ⟨rfl, rfl⟩
                  | node l r ihl ihr =>
                    intro bh hbm'
                    simp only [EvalTree.blocks, List.mem_append] at hbm'
                    rcases hbm' with hl | hr
                    · exact Or.inr (Or.inl (ihl bh hl))
                    · exact Or.inr (Or.inr (ihr bh hr))
                have hrev_sub : ∀ idx ref salt, (idx, ref, salt) ∈ parsed.revealed →
                    et.Subtree ops.hashNode ⟨0, idx⟩ (ops.hashLeaf (resolve ref) salt proof.seqId) := by
                  intro idx ref salt hrm
                  have hbm : (⟨0, idx⟩, ops.hashLeaf (resolve ref) salt proof.seqId) ∈ et.blocks := by
                    rw [het_blocks]; exact List.mem_append_left _ (hrevMem idx ref salt hrm)
                  exact hmem_sub et _ hbm
                -- Partition input runs and coalesce!
                rcases parseRuns_revealed_spec ops proof.seqId resolve wideCover 0
                    (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries
                    parsed hpr with ⟨hrev_bnd, hrev_pw, hcov_salt⟩
                rcases partitionInputRuns_of_parseRuns ops proof.seqId resolve wideCover keep 0
                    proof.firstHidden proof.runLengths initSeeds proof.hashes proof.entries parsed
                    hpos_rl hpr hremE with
                  ⟨segs0, outE, hpart, htot0, hpos0, hout_eq, hrev_kind, hfalse_rev, hblk_kind, hcov_sub⟩
                have hout_ne : outE ≠ [] := by
                  rw [hout_eq]; intro hnil; exact hne (List.map_eq_nil_iff.mp hnil)
                let segs := if redact && proof.unwritten > 0 then segs0 ++ [(true, proof.unwritten)] else segs0
                have hsegs_ne : segs ≠ [] := by
                  intro hnil
                  have htot_s : segTotal segs = 0 := by rw [hnil]; rfl
                  dsimp only [segs] at htot_s
                  by_cases hru : redact = true ∧ proof.unwritten > 0
                  · simp only [hru.1, decide_eq_true hru.2, Bool.and_true, ↓reduceIte, segTotal_append,
                      segTotal, htot0, hsum_rl] at htot_s
                    omega
                  · have hbf : (redact && decide (proof.unwritten > 0)) = false := by
                      cases redact <;> simp at hru ⊢; omega
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte, htot0, hsum_rl] at htot_s
                    omega
                have hsegs_pos : ∀ s ∈ segs, 1 ≤ s.2 := by
                  intro s hs
                  dsimp only [segs] at hs
                  by_cases hru : redact = true ∧ proof.unwritten > 0
                  · simp only [hru.1, decide_eq_true hru.2, Bool.and_true, ↓reduceIte, List.mem_append,
                      List.mem_singleton] at hs
                    rcases hs with h1 | rfl
                    · exact hpos0 s h1
                    · exact hru.2
                  · have hbf : (redact && decide (proof.unwritten > 0)) = false := by
                      cases redact <;> simp at hru ⊢; omega
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hs
                    exact hpos0 s hs
                rcases coalesceSegments_spec segs hsegs_ne hsegs_pos with
                  ⟨outFirstHid, outRunLengths, hcoal, hout_rl_ne, hout_rl_pos, hout_sum, hout_kind⟩
                let outRuns := expandRuns outFirstHid outRunLengths
                have hout_tot : segTotal outRuns = if redact then 2 ^ proof.height else n := by
                  rw [segTotal_expandRuns, hout_sum]
                  dsimp only [segs]
                  cases redact with
                  | false => simp [htot0, hsum_rl, n]
                  | true =>
                    by_cases hu0 : proof.unwritten > 0
                    · simp [hu0, segTotal_append, segTotal, htot0, hsum_rl, n]; omega
                    · simp [hu0, htot0, hsum_rl, n]; omega
                -- Build `wideCoverOut` matching `wideCoverForProof sliced`!
                let outUnwritten := if redact then 0 else proof.unwritten
                let outSeedMode := if redact then SeedMode.revealed else SeedMode.prefix
                let wideCoverOut : Option (List (Peak × Seed)) :=
                  if redact then none else some ((peaks n).zip proof.seeds)
                have hcan_preserve : redact = false → (match proof.seedMode with
                    | .prefix => true | .looseStep => n == 1 | .revealed => false) = true := by
                  intro hrf
                  rcases hmode_ok with hrt | hpfx | ⟨hls, hn_eq1⟩
                  · rw [hrf] at hrt; cases hrt
                  · simp [hpfx]
                  · simp [hls, n, hn_eq1]
                -- When `redact = false`, `wideCover` in `hpr` ALREADY equals `some ((peaks n).zip proof.seeds)`!
                have hwc_eq_out : redact = false → wideCover = some ((peaks n).zip proof.seeds) ∧
                    proof.seeds.length = (peaks n).length := by
                  intro hrf
                  rcases hmode_ok with hrt | hpfx | ⟨hls, hn_eq1⟩
                  · rw [hrf] at hrt; cases hrt
                  · unfold wideCoverForProof at hwc
                    rw [hpfx] at hwc
                    by_cases hlen_s : (proof.seeds.length == (peaks n).length) = true
                    · simp only [n, hlen_s, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwc
                      exact ⟨hwc.1.symm, beq_iff_eq.mp hlen_s⟩
                    · simp only [n, hlen_s, ↓reduceIte] at hwc; cases hwc
                  · unfold wideCoverForProof at hwc
                    rw [hls] at hwc
                    cases hss : proof.seeds with
                    | nil => simp [hss] at hwc
                    | cons s0 restS =>
                      cases restS with
                      | cons _ _ => simp [hss] at hwc
                      | nil =>
                        simp only [hss] at hwc
                        by_cases hcs : (proof.entries.length == 1 &&
                            (if n == 1 then !proof.firstHidden && proof.runLengths == [1] && proof.hashes.isEmpty
                             else proof.firstHidden && proof.runLengths == [n - 1, 1])) = true
                        · simp only [n, hcs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwc
                          have hpk1 : peaks n = [stepBlock n] := by
                            have hn1' : n = 1 := hn_eq1
                            rw [hn1']
                            have hp1 : peaks 1 = [⟨0, 0⟩] := peaks_pow2 0
                            have hs1 : stepBlock 1 = ⟨0, 0⟩ := by unfold stepBlock; rw [stepHeight.eq_def]; simp
                            rw [hp1, hs1]
                          rw [hpk1, ← hwc.1]; simp [hss, n, List.zip_cons_cons]
                        · simp only [n, hcs, ↓reduceIte] at hwc; cases hwc
                -- Now establish `hwc_salt` for `redact = false`: every `b ⊆ anc ∈ parsed.revealedCover`
                -- inside `[0, n)` derives the exact same salt from `(peaks n).zip proof.seeds`!
                have hwc_salt : ∀ wc, wideCoverOut = some wc →
                    ∀ b, b.Aligned →
                      (∃ anc sAnc, (anc, sAnc) ∈ parsed.revealedCover ∧ b.h ≤ anc.h ∧ b.SubsetOf anc) →
                      ∃ s, deriveFromCover ops.ggmLeft ops.ggmRight proof.seqId wc b = some s ∧
                        ∀ idx, b.ContainsIndex idx →
                          ∃ r, (idx, r, deriveSubseed ops.ggmLeft ops.ggmRight proof.seqId b.h b.p s 0 idx) ∈ parsed.revealed := by
                  intro wc hwc_o b hbal ⟨anc, sAnc, hm_rc, hle_ba, hsub_ba⟩
                  have hrf : redact = false := by cases redact <;> simp [wideCoverOut] at hwc_o ⊢
                  rcases hwc_eq_out hrf with ⟨hwc_in, hlen_ps⟩
                  simp only [wideCoverOut, hrf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hwc_o
                  subst hwc_o
                  -- `anc ∈ parsed.revealedCover` came from `obtainBlockSeeds (some ((peaks n).zip proof.seeds))`!
                  -- Therefore `sAnc = deriveFromCover ((peaks n).zip proof.seeds) anc` for some `(pAnc, sP) ∈ (peaks n).zip proof.seeds`!
                  have hrc_from_wc : ∀ pos0 isH0 lens0 s0 h0 e0 res0,
                      parseRuns ops proof.seqId resolve (some ((peaks n).zip proof.seeds)) pos0 (expandRuns isH0 lens0) s0 h0 e0 = some res0 →
                      ∀ a sa, (a, sa) ∈ res0.revealedCover →
                        ∃ pa spa, (pa, spa) ∈ (peaks n).zip proof.seeds ∧ a.h ≤ pa.h ∧ a.SubsetOf pa ∧
                          sa = deriveSubseed ops.ggmLeft ops.ggmRight proof.seqId pa.h pa.p spa a.h a.p := by
                    intro pos0 isH0 lens0
                    induction lens0 generalizing pos0 isH0 with
                    | nil => intro _ _ _ _ hp' _ _ hm'; dsimp [expandRuns, parseRuns] at hp'; injection hp' with hp'; subst hp'; cases hm'
                    | cons c0 rest0 ihr =>
                      intro s0 h0 e0 res0 hp' a sa hm'
                      cases isH0 with
                      | true =>
                        rw [expandRuns_true] at hp'; dsimp only [parseRuns] at hp'
                        split at hp'; · cases hp'
                        · cases h1 : parseRuns ops proof.seqId resolve (some ((peaks n).zip proof.seeds)) (pos0 + c0) (expandRuns false rest0) s0 _ e0 with
                          | none => rw [h1] at hp'; cases hp'
                          | some t0 => rw [h1] at hp'; injection hp' with hp'; subst hp'; exact ihr (pos0 + c0) false _ _ _ _ h1 a sa hm'
                      | false =>
                        rw [expandRuns_false] at hp'; dsimp only [parseRuns] at hp'
                        cases ho : obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId (some ((peaks n).zip proof.seeds)) (cover pos0 c0) s0 with
                        | none => rw [ho] at hp'; cases hp'
                        | some bp =>
                          rw [ho] at hp'; dsimp only at hp'; split at hp'; · cases hp'
                          · cases h1 : parseRuns ops proof.seqId resolve (some ((peaks n).zip proof.seeds)) (pos0 + c0) (expandRuns true rest0) bp.2 h0 _ with
                            | none => rw [h1] at hp'; cases hp'
                            | some t0 =>
                              rw [h1] at hp'; injection hp' with hp'; subst hp'
                              rw [List.mem_append] at hm'
                              rcases hm' with hcur_m | htl_m
                              · unfold obtainBlockSeeds at ho
                                cases hmo : mapOption (deriveFromCover ops.ggmLeft ops.ggmRight proof.seqId ((peaks n).zip proof.seeds)) (cover pos0 c0) with
                                | none => simp [hmo] at ho
                                | some bss =>
                                  simp only [hmo, Option.some.injEq] at ho; rw [← ho] at hcur_m
                                  have hlb := mapOption_length _ _ _ hmo
                                  rcases List.mem_iff_getElem.mp hcur_m with ⟨i0, hi0, hg0⟩
                                  rw [List.length_zip, hlb, Nat.min_self] at hi0
                                  rw [List.getElem_zip] at hg0
                                  have hget_m := mapOption_getElem _ _ _ hmo i0 hi0
                                  have ha_eq : a = (cover pos0 c0)[i0] := congrArg Prod.fst hg0.symm
                                  have hsa_eq : sa = bss[i0]'(by omega) := congrArg Prod.snd hg0.symm
                                  rw [← ha_eq, ← hsa_eq] at hget_m
                                  unfold deriveFromCover at hget_m
                                  cases hfd : ((peaks n).zip proof.seeds).find?
                                      (fun bs : Peak × Seed => decide (a.h ≤ bs.1.h ∧ bs.1.p ≤ a.p ∧ a.endExcl ≤ bs.1.endExcl)) with
                                  | none => rw [hfd] at hget_m; cases hget_m
                                  | some pr =>
                                    rw [hfd] at hget_m; injection hget_m with hs_eq'
                                    have hpm := List.mem_of_find?_eq_some hfd
                                    have hpc := of_decide_eq_true (List.find?_some (p := fun bs : Peak × Seed =>
                                      decide (a.h ≤ bs.1.h ∧ bs.1.p ≤ a.p ∧ a.endExcl ≤ bs.1.endExcl)) hfd)
                                    exact ⟨pr.1, pr.2, hpm, hpc.1, ⟨hpc.2.1, hpc.2.2⟩, hs_eq'.symm⟩
                              · exact ihr (pos0 + c0) true _ _ _ _ h1 a sa htl_m
                  rw [hwc_in] at hpr
                  rcases hrc_from_wc 0 proof.firstHidden proof.runLengths initSeeds proof.hashes proof.entries
                      parsed hpr anc sAnc hm_rc with ⟨pa, spa, hpa_mem, hle_ap, hsub_ap, hsanc_eq⟩
                  have hle_bp : b.h ≤ pa.h := Nat.le_trans hle_ba hle_ap
                  have hsub_bp : b.SubsetOf pa := ⟨Nat.le_trans hsub_ap.1 hsub_ba.1, Nat.le_trans hsub_ba.2 hsub_ap.2⟩
                  rcases deriveFromCover_some_of_mem ops.ggmLeft ops.ggmRight proof.seqId ((peaks n).zip proof.seeds) b pa spa
                      hpa_mem hle_bp hsub_bp with ⟨pa', spa', hpa'_mem, _, hsub_bp', hder_eq⟩
                  -- Because `peaks n` is a `ValidTiling 0 n`, `pa` and `pa'` both contain `b.p`, so `(pa, spa) = (pa', spa')`!
                  have heq_pa : (pa, spa) = (pa', spa') := by
                    rcases List.mem_iff_getElem.mp hpa_mem with ⟨i₁, hi₁, hg₁⟩
                    rcases List.mem_iff_getElem.mp hpa'_mem with ⟨i₂, hi₂, hg₂⟩
                    rw [List.length_zip, hlen_ps, Nat.min_self] at hi₁ hi₂
                    have hp₁ : pa = (peaks n)[i₁] := by rw [List.getElem_zip] at hg₁; exact congrArg Prod.fst hg₁.symm
                    have hp₂ : pa' = (peaks n)[i₂] := by rw [List.getElem_zip] at hg₂; exact congrArg Prod.fst hg₂.symm
                    have hvt_n := cover_validTiling 0 n
                    have hdisj : ∀ {p0 r0 : Nat} {bs0 : List Peak}, ValidTiling p0 r0 bs0 →
                        ∀ (a b0 : Nat) (ha : a < bs0.length) (hb0 : b0 < bs0.length),
                          bs0[a].ContainsIndex b.p → bs0[b0].ContainsIndex b.p → a = b0 := by
                      intro p0 r0 bs0 ht0
                      induction ht0 with
                      | nil _ => intro _ _ ha; cases ha
                      | @cons p1 r1 b0 rest0 hp0 _ _ htail0 iht =>
                        intro a b1 ha hb1 hca hcb
                        cases a with
                        | zero =>
                          cases b1 with
                          | zero => rfl
                          | succ b1' =>
                            have hbnd' := ValidTiling.mem_bounds htail0 (List.getElem_mem (Nat.lt_of_succ_lt_succ hb1))
                            dsimp [Peak.ContainsIndex, Peak.endExcl] at hca hcb hbnd'; omega
                        | succ a' =>
                          cases b1 with
                          | zero =>
                            have hbnd' := ValidTiling.mem_bounds htail0 (List.getElem_mem (Nat.lt_of_succ_lt_succ ha))
                            dsimp [Peak.ContainsIndex, Peak.endExcl] at hca hcb hbnd'; omega
                          | succ b1' => exact congrArg Nat.succ (iht a' b1' (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb1) hca hcb)
                    have hcb1 : pa.ContainsIndex b.p := by
                      have := b.size_pos; dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl] at hsub_bp ⊢; omega
                    have hcb2 : pa'.ContainsIndex b.p := by
                      have := b.size_pos; dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl] at hsub_bp' ⊢; omega
                    have hi_eq := hdisj hvt_n i₁ i₂ hi₁ hi₂ (hp₁ ▸ hcb1) (hp₂ ▸ hcb2)
                    subst hi_eq; rw [← hg₁, hg₂]
                  injection heq_pa with hpa_eq hspa_eq
                  subst hpa_eq; subst hspa_eq
                  refine ⟨deriveSubseed ops.ggmLeft ops.ggmRight proof.seqId pa.h pa.p spa b.h b.p, hder_eq, ?_⟩
                  intro idx hcont_b
                  have hpa_al := validTiling_mem_aligned (cover_validTiling 0 n) (List.of_mem_zip hpa_mem).1
                  rcases hcov_salt anc sAnc hm_rc with ⟨hanc_al, hidx_anc⟩
                  have hleaf_sub_b : (Peak.mk 0 idx).SubsetOf b := by
                    dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl, Peak.size] at hcont_b ⊢; omega
                  have hleaf_sub_a : (Peak.mk 0 idx).SubsetOf anc :=
                    ⟨Nat.le_trans hsub_ba.1 hleaf_sub_b.1, Nat.le_trans hleaf_sub_b.2 hsub_ba.2⟩
                  rw [deriveSubseed_trans ops.ggmLeft ops.ggmRight proof.seqId pa b ⟨0, idx⟩ spa
                      hpa_al hbal (Nat.zero_le _) hle_bp hleaf_sub_b hsub_bp]
                  rw [← deriveSubseed_trans ops.ggmLeft ops.ggmRight proof.seqId pa anc ⟨0, idx⟩ spa
                      hpa_al hanc_al (Nat.zero_le _) hle_ap hleaf_sub_a hsub_ap, ← hsanc_eq]
                  exact hidx_anc idx ⟨hleaf_sub_a.1, by have h2 := hleaf_sub_a.2; dsimp [Peak.endExcl, Peak.size] at h2 ⊢; omega⟩
                -- Establish `hblk_keep` on `et.blocks = parsed.blocks ++ unwrittenBlocks`:
                have hblk_keep : ∀ bh ∈ et.blocks,
                    (∀ i, bh.1.ContainsIndex i → segKindAt 0 i outRuns = some true) ∨
                    (bh.1.p ≥ segTotal outRuns) ∨
                    (∃ r salt, bh.1 = ⟨0, bh.1.p⟩ ∧ (bh.1.p, r, salt) ∈ parsed.revealed ∧
                      segKindAt 0 bh.1.p outRuns = some false) := by
                  intro bh hbh
                  rw [het_blocks, List.mem_append] at hbh
                  rcases hbh with hp_b | hu_b
                  · rcases hblk_kind bh.1 bh.2 hp_b with hhid | ⟨r', s', hbeq, hrm, hk⟩
                    · left
                      intro i hi
                      rw [hout_kind 0 i]
                      dsimp only [segs]
                      have h1 := hhid i hi
                      have hb1 := segKindAt_bounds 0 i segs0 true h1
                      by_cases hru : redact = true ∧ proof.unwritten > 0
                      · simp only [hru.1, decide_eq_true hru.2, Bool.and_true, ↓reduceIte, segKindAt_append]
                        simp only [hb1, and_self, ↓reduceIte]; exact h1
                      · have hbf : (redact && decide (proof.unwritten > 0)) = false := by
                          cases redact <;> simp at hru ⊢; omega
                        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact h1
                    · right; right
                      refine ⟨r', s', hbeq, hrm, ?_⟩
                      rw [hout_kind 0 bh.1.p]
                      have h1 := hrev_kind bh.1.p r' s' hrm
                      rw [hk] at h1
                      have hb1 := segKindAt_bounds 0 bh.1.p segs0 false h1
                      dsimp only [segs]
                      by_cases hru : redact = true ∧ proof.unwritten > 0
                      · simp only [hru.1, decide_eq_true hru.2, Bool.and_true, ↓reduceIte, segKindAt_append]
                        simp only [hb1, and_self, ↓reduceIte]; exact h1
                      · have hbf : (redact && decide (proof.unwritten > 0)) = false := by
                          cases redact <;> simp at hru ⊢; omega
                        simp only [hbf, Bool.false_eq_true, ↓reduceIte]; exact h1
                  · have hb' := (mem_unwrittenBlocks ops hu_b).1
                    have hbnd := ValidTiling.mem_bounds (cover_validTiling n proof.unwritten) hb'
                    cases hred : redact with
                    | false =>
                      right; left; rw [hout_tot]; simp only [hred, Bool.false_eq_true, ↓reduceIte]; exact hbnd.2.1
                    | true =>
                      left
                      intro i hi
                      have hupos : proof.unwritten > 0 := by
                        dsimp [Peak.ContainsIndex, Peak.endExcl] at hi hbnd; omega
                      rw [hout_kind 0 i]
                      dsimp only [segs]
                      simp only [hred, decide_eq_true hupos, Bool.and_true, ↓reduceIte, segKindAt_append,
                        htot0, hsum_rl, Nat.zero_add]
                      dsimp [Peak.ContainsIndex, Peak.endExcl] at hi hbnd
                      have hnot : ¬ (0 ≤ i ∧ i < 2 ^ proof.height - proof.unwritten) := by dsimp [n] at hbnd; omega
                      have hin : 2 ^ proof.height - proof.unwritten ≤ i ∧ i < 2 ^ proof.height - proof.unwritten + proof.unwritten := by
                        dsimp [n] at hbnd; omega
                      simp only [hnot, ↓reduceIte, segKindAt, hin, and_self]
                -- Establish `hkept_eq` and `hrev_cov` for `outRuns`:
                let keptList := parsed.revealed.filter (fun t => keep t.1)
                have hkept_eq : keptList = parsed.revealed.filter (fun t =>
                    match segKindAt 0 t.1 outRuns with | some false => true | _ => false) := by
                  apply List.filter_congr
                  intro t ht
                  rw [hout_kind 0 t.1]
                  have h1 := hrev_kind t.1 t.2.1 t.2.2 ht
                  have hb1 := segKindAt_bounds 0 t.1 segs0 (!keep t.1) h1
                  dsimp only [segs]
                  have hsk_s : segKindAt 0 t.1 segs = some (!keep t.1) := by
                    by_cases hru : redact = true ∧ proof.unwritten > 0
                    · simp only [segs, hru.1, decide_eq_true hru.2, Bool.and_true, ↓reduceIte,
                        segKindAt_append, hb1, and_self, ↓reduceIte, h1]
                    · have hbf : (redact && decide (proof.unwritten > 0)) = false := by
                        cases redact <;> simp at hru ⊢; omega
                      simp [segs, hbf, h1]
                  rw [hsk_s]
                  cases keep t.1 <;> rfl
                have hrev_cov : ∀ x c, 0 ≤ x → x + c ≤ 0 + sumLengths outRunLengths →
                    (∀ i, x ≤ i ∧ i < x + c → segKindAt 0 i outRuns = some false) →
                    ∀ b ∈ cover x c, ∃ anc sAnc, (anc, sAnc) ∈ parsed.revealedCover ∧ b.h ≤ anc.h ∧ b.SubsetOf anc := by
                  intro x c hx hle hall b hb
                  by_cases hc0 : c = 0
                  · subst hc0; simp [cover] at hb
                  · have hle_n : x + c ≤ n := by
                      refine Classical.byContradiction fun hgt => ?_
                      have h1 := hall (x + c - 1) ⟨by omega, by omega⟩
                      rw [hout_kind 0 (x + c - 1)] at h1
                      dsimp only [segs] at h1
                      by_cases hru : redact = true ∧ proof.unwritten > 0
                      · simp only [hru.1, decide_eq_true hru.2, Bool.and_true, ↓reduceIte, segKindAt_append,
                          htot0, hsum_rl, Nat.zero_add] at h1
                        have hnot : ¬ (0 ≤ x + c - 1 ∧ x + c - 1 < 2 ^ proof.height - proof.unwritten) := by dsimp [n] at hgt; omega
                        simp only [hnot, ↓reduceIte, segKindAt] at h1
                        by_cases hin2 : 2 ^ proof.height - proof.unwritten ≤ x + c - 1 ∧
                            x + c - 1 < 2 ^ proof.height - proof.unwritten + proof.unwritten
                        · simp only [hin2, and_self, ↓reduceIte] at h1; cases h1
                        · simp only [hin2, ↓reduceIte] at h1; cases h1
                      · have hbf : (redact && decide (proof.unwritten > 0)) = false := by
                          cases redact <;> simp at hru ⊢; omega
                        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h1
                        have hb1 := segKindAt_bounds 0 (x + c - 1) segs0 false h1
                        rw [htot0, hsum_rl] at hb1; omega
                    apply hcov_sub x c hx (by omega) _ b hb
                    intro i hi
                    have h1 := hall i hi
                    rw [hout_kind 0 i] at h1
                    dsimp only [segs] at h1
                    by_cases hru : redact = true ∧ proof.unwritten > 0
                    · simp only [hru.1, decide_eq_true hru.2, Bool.and_true, ↓reduceIte, segKindAt_append,
                        htot0, hsum_rl, Nat.zero_add] at h1
                      have hin : 0 ≤ i ∧ i < 2 ^ proof.height - proof.unwritten := by dsimp [n] at hle_n; omega
                      simp only [hin, and_self, ↓reduceIte] at h1
                      exact h1
                    · have hbf : (redact && decide (proof.unwritten > 0)) = false := by
                        cases redact <;> simp at hru ⊢; omega
                      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h1
                      exact h1
                -- Invoke `emitOutputRuns_and_parseRuns`!
                rcases emitOutputRuns_and_parseRuns ops proof.seqId resolve et tracked.2 hrec_sub hrec_hid
                    parsed.revealed parsed.revealedCover wideCoverOut redact
                    (fun hr => by simp [wideCoverOut, hr])
                    (fun hrf => ⟨(peaks n).zip proof.seeds, by simp [wideCoverOut, hrf]⟩)
                    hcov_salt hwc_salt hrev_pw hrev_sub outRuns hblk_keep
                    0 outFirstHid outRunLengths keptList hout_rl_pos
                    (fun _ _ hv => hv) (by intro _ h; omega)
                    (by rw [Nat.zero_add, segTotal_expandRuns])
                    (by rw [hout_tot]; cases redact <;> dsimp [n] <;> omega)
                    hrev_cov hkept_eq with
                  ⟨outHashes, derivedSeeds, outParsed, hemit, hparse_out, hremSO, hremHO, hremEO, hrevO, hsubO, hsecO⟩
                let outSeeds := if redact then derivedSeeds else proof.seeds
                let outPad := if redact then none else proof.pad
                let sliced : PeakProof PubKey SeqId Seed Hash DigestRef Sig := {
                  author      := proof.author
                  seqId       := proof.seqId
                  height      := proof.height
                  unwritten   := outUnwritten
                  pad         := outPad
                  firstHidden := outFirstHid
                  runLengths  := outRunLengths
                  seedMode    := outSeedMode
                  seeds       := outSeeds
                  hashes      := outHashes
                  entries     := outE
                  signature   := proof.signature
                }
                refine ⟨sliced, ?_, ?_, ?_⟩
                · -- `sliceProof` evaluates to `some (sliced, keptList)`!
                  unfold sliceProof
                  rw [hhdr]
                  have hcan_ok : (!redact && !(match proof.seedMode with
                      | .prefix => true | .looseStep => 2 ^ proof.height - proof.unwritten == 1 | .revealed => false)) = false := by
                    cases hred : redact with
                    | true => rfl
                    | false => simp [hcan_preserve hred, n]
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcan_ok, hwc, hpr, hrem]
                  rw [hpart]
                  have hout_ne_b : outE.isEmpty = false := List.isEmpty_eq_false_iff.mpr hout_ne
                  simp only [hout_ne_b, Bool.false_eq_true, ↓reduceIte]
                  change (match coalesceSegments segs with | _ => _) = _
                  rw [hcoal]
                  dsimp only
                  change (match emitOutputRuns ops.ggmLeft ops.ggmRight proof.seqId tracked.2 parsed.revealedCover redact 0 outRuns with | _ => _) = _
                  rw [hemit]
                · -- `verifyProofDetail` evaluates to `some (root, keptList)`!
                  have hpad_o : outPad.isSome = (outUnwritten != 0) := by
                    cases redact with
                    | true => rfl
                    | false => exact headerChecksOk_pad ops proof hhdr
                  have hout_hdr : headerChecksOk ops sliced = true := by
                    unfold headerChecksOk
                    have huw_o : outUnwritten < 2 ^ proof.height := by
                      dsimp [outUnwritten]; cases redact with | true => exact Nat.two_pow_pos _ | false => exact huw
                    have hsum_o : sumLengths outRunLengths = 2 ^ proof.height - outUnwritten := by
                      have h1 := hout_tot
                      rw [segTotal_expandRuns] at h1
                      rw [h1]; dsimp [outUnwritten, n]; cases redact with
                      | true => simp
                      | false => simp
                    -- Minimal height: kept from the input, or `treeHeight (2 ^ height) = height`
                    -- once redaction sets `unwritten = 0`.
                    have hht_o : proof.height = treeHeight (2 ^ proof.height - outUnwritten) := by
                      dsimp only [outUnwritten]; cases redact with
                      | true => simp only [↓reduceIte, Nat.sub_zero, treeHeight_pow2]
                      | false => exact headerChecksOk_height ops proof hhdr
                    have hne_rl : outRunLengths.isEmpty = false := List.isEmpty_eq_false_iff.mpr hout_rl_ne
                    have hne_e : outE.isEmpty = false := List.isEmpty_eq_false_iff.mpr hout_ne
                    have hall_rl : outRunLengths.all (fun c => decide (1 ≤ c)) = true :=
                      List.all_eq_true.mpr (fun c hc => decide_eq_true (hout_rl_pos c hc))
                    dsimp only [sliced]
                    simp [hpub, hh64, huw_o, ← hht_o, hne_rl, hall_rl, hsum_o, hne_e, hpad_o]
                  have hout_wc : wideCoverForProof sliced = some (wideCoverOut, if redact then derivedSeeds else []) := by
                    cases redact with
                    | true => rfl
                    | false =>
                      have hlen_ps := (hwc_eq_out rfl).2
                      unfold wideCoverForProof
                      dsimp only [sliced, outSeedMode, outUnwritten, outSeeds, wideCoverOut]
                      simp [n, hlen_ps]
                  unfold verifyProofDetail
                  rw [hout_hdr, hout_wc]
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [sliced]
                  rw [hout_eq]
                  change (match parseRuns ops proof.seqId resolve wideCoverOut 0 outRuns
                      (if redact then derivedSeeds else []) outHashes (keptList.map fun t => t.2.1) with | _ => _) = _
                  rw [hparse_out]
                  simp only [hremSO, hremHO, hremEO, List.isEmpty_nil, Bool.not_true, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte]
                  let nOut := 2 ^ proof.height - outUnwritten
                  let outAllBlocks := outParsed.blocks ++ unwrittenBlocks ops outPad nOut outUnwritten
                  have htOutP := (parseRuns_validTiling ops proof.seqId resolve wideCoverOut 0 outRuns
                      (if redact then derivedSeeds else []) outHashes (keptList.map fun t => t.2.1)
                      outParsed hparse_out).1
                  have hsum_o : outRuns.foldr (fun rc acc => rc.2 + acc) 0 = nOut := by
                    rw [sumLengths_expandRuns]
                    have h1 := hout_tot; rw [segTotal_expandRuns] at h1
                    rw [h1]; dsimp [nOut, outUnwritten, n]; cases redact with
                    | true => simp
                    | false => simp
                  rw [hsum_o] at htOutP
                  have htOutAll : ValidTiling 0 (2 ^ proof.height) (outAllBlocks.map Prod.fst) := by
                    have htU : ValidTiling (0 + nOut) outUnwritten ((unwrittenBlocks ops outPad nOut outUnwritten).map Prod.fst) := by
                      simpa [Nat.zero_add] using unwrittenBlocks_validTiling ops outPad nOut outUnwritten
                        (by
                          by_cases hz : outUnwritten = 0
                          · exact Or.inr hz
                          · left; rw [hpad_o]; simpa using hz)
                    have htApp := ValidTiling.append htOutP htU
                    have heqSize : nOut + outUnwritten = 2 ^ proof.height := by
                      dsimp [nOut, outUnwritten]; cases redact with
                      | true => simp
                      | false => dsimp; omega
                    rw [heqSize] at htApp
                    simpa [outAllBlocks, List.map_append] using htApp
                  have hsub_all : ∀ bh ∈ outAllBlocks, et.Subtree ops.hashNode bh.1 bh.2 := by
                    intro bh hbh
                    rw [List.mem_append] at hbh
                    rcases hbh with h1 | h2
                    · exact hsubO bh h1
                    · cases hred : redact with
                      | true => simp [outPad, hred, unwrittenBlocks] at h2
                      | false =>
                        have hbm : bh ∈ et.blocks := by
                          rw [het_blocks]; apply List.mem_append_right
                          simpa [nOut, outUnwritten, outPad, hred, n] using h2
                        exact hmem_sub et bh hbm
                  have hte_out := tilingEval_of_subtrees ops.hashNode et (Nat.dvd_zero _) htOutAll hsub_all
                  have hfb_out := hte_out.feedBlocks_eq ops.hashNode hh64 [] (by intro _ hm; cases hm)
                  dsimp only [pushAndMerge] at hfb_out
                  rw [het_root] at hfb_out
                  change (match feedBlocks ops.hashNode [] (outAllBlocks.map fun bh => (bh.1.h, bh.2)) with
                    | [(topH, r)] => if topH == proof.height && ops.verify proof.author (ops.hashSign domain r proof.seqId proof.height) proof.signature then some (r, outParsed.revealed) else none
                    | _ => none) = _
                  rw [hfb_out]
                  simp [hsig_ok, hrevO, keptList]
                · intro hred
                  refine ⟨by simp [sliced, outSeedMode, hred], by simp [sliced, outUnwritten, hred], ?_⟩
                  intro s hs
                  dsimp only [sliced, outSeeds] at hs
                  simp only [hred, ↓reduceIte] at hs
                  rcases hsecO hred s hs with ⟨b, anc, sAnc, hbal, hm_rc, hle_ba, hsub_ba, hs_eq, hall_f⟩
                  rcases hcov_salt anc sAnc hm_rc with ⟨_, hidx_anc⟩
                  refine ⟨b, anc, sAnc, hbal, hle_ba, hsub_ba, hs_eq, hidx_anc, ?_⟩
                  intro i hi
                  have h1 := hall_f i hi
                  rw [hout_kind 0 i] at h1
                  dsimp only [segs] at h1
                  have hi_lt_n : i < n := by
                    by_cases hup : proof.unwritten > 0
                    · simp only [hred, decide_eq_true hup, Bool.and_true, ↓reduceIte, segKindAt_append, htot0, hsum_rl, Nat.zero_add] at h1
                      by_cases hin : 0 ≤ i ∧ i < 2 ^ proof.height - proof.unwritten
                      · dsimp [n]; omega
                      · simp only [hin, ↓reduceIte, segKindAt] at h1
                        by_cases hin2 : 2 ^ proof.height - proof.unwritten ≤ i ∧
                            i < 2 ^ proof.height - proof.unwritten + proof.unwritten
                        · simp only [hin2, and_self, ↓reduceIte] at h1; cases h1
                        · simp only [hin2, ↓reduceIte] at h1; cases h1
                    · have hb1 := segKindAt_bounds 0 i segs0 false (by
                        simp only [hred, decide_eq_false hup, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1; exact h1)
                      rw [htot0, hsum_rl] at hb1; omega
                  have hsk0 : segKindAt 0 i segs0 = some false := by
                    by_cases hup : proof.unwritten > 0
                    · simp only [hred, decide_eq_true hup, Bool.and_true, ↓reduceIte, segKindAt_append, htot0, hsum_rl, Nat.zero_add] at h1
                      have hin : 0 ≤ i ∧ i < 2 ^ proof.height - proof.unwritten := by dsimp [n] at hi_lt_n; omega
                      simp only [hin, and_self, ↓reduceIte] at h1; exact h1
                    · simp only [hred, decide_eq_false hup, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h1; exact h1
                  exact hfalse_rev i (Nat.zero_le _) (by omega) hsk0
              · simp [hcond] at hver

end TwinPeaks
