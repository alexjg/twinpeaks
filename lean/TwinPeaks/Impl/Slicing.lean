/-
  §8.1 Third-party Run-Interval Slicing & Redaction (`sliceProof`):
  - `O(|entries| + |hashes| + height)` run-interval partitioning (never `O(2^height)`),
  - Step 1 & Step 3 hash lookup totality on arbitrarily sliced proofs (nested forks),
  - Step 4 nested seed-cover lookup totality (`deriveSeedFromCover_always_succeeds`),
  - `redact = true` seed confinement (`sliceProof_redact_wideSeeds_false`), and
  - End-to-end slicing completeness (`sliceProof_verifies`).
-/
import TwinPeaks.Impl.Proof

namespace TwinPeaks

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

/-- Total length of a list of `(isHidden, len)` segments. -/
def segTotal : List (Bool × Nat) → Nat
  | [] => 0
  | (_, c) :: rest => c + segTotal rest

/-- Whether leaf index `idx` falls inside a hidden (`true`) or revealed (`false`) segment
    starting at `pos`. -/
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
            · have h12 : pos ≤ idx ∧ idx < pos + (c + c₂) := by omega
              simp [h1, h12]
            · simp only [h1, ↓reduceIte]
              rw [← hk_tl]
              by_cases h2 : pos + c ≤ idx ∧ idx < pos + c + c₂
              · have h12 : pos ≤ idx ∧ idx < pos + (c + c₂) := by omega
                simp [h2, h12]
              · have h12 : ¬ (pos ≤ idx ∧ idx < pos + (c + c₂)) := by omega
                have hadd : pos + (c + c₂) = pos + c + c₂ := by omega
                simp only [h2, h12, ↓reduceIte]
                rw [hadd]
        · have hbeq : (b == nextHid) = false := beq_false_of_ne heq
          simp only [hbeq]
          have hnot_eq : (!b) = nextHid := by cases b <;> cases nextHid <;> simp at heq ⊢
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
            rw [hnot_eq]
            split
            · rfl
            · exact hk_tl

/-- Partition a single input revealed run `[pos, pos + entries.length)` into unit segments
    in `O(entries.length)` time (never called on hidden runs!). -/
def sliceRevealedRun {DigestRef : Type} (keepIdx : Nat → Bool) (pos : Nat) :
    List DigestRef → List (Bool × Nat) × List DigestRef
  | [] => ([], [])
  | r :: rs =>
    let (tailSegs, tailKept) := sliceRevealedRun keepIdx (pos + 1) rs
    if keepIdx pos then
      ((false, 1) :: tailSegs, r :: tailKept)
    else
      ((true, 1) :: tailSegs, tailKept)

/-- Walk input runs left-to-right in `O(|entries| + |inRuns|)` time:
    hidden runs are forwarded verbatim as `(true, c)` in `O(1)`! -/
def sliceRunsRaw {DigestRef : Type} (keepIdx : Nat → Bool) (pos : Nat) :
    List (Bool × Nat) → List DigestRef → Option (List (Bool × Nat) × List DigestRef)
  | [], _ => some ([], [])
  | (true, c) :: rest, entries =>
    match sliceRunsRaw keepIdx (pos + c) rest entries with
    | none => none
    | some (tailSegs, tailKept) => some ((true, c) :: tailSegs, tailKept)
  | (false, c) :: rest, entries =>
    if entries.length < c then none
    else
      let (curSegs, curKept) := sliceRevealedRun keepIdx pos (entries.take c)
      match sliceRunsRaw keepIdx (pos + c) rest (entries.drop c) with
      | none => none
      | some (tailSegs, tailKept) => some (curSegs ++ tailSegs, curKept ++ tailKept)

/-- Collect all `(Peak, Seed)` pairs covering revealed leaves of an input proof. -/
def collectProofSeeds {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (height start : Nat) (wideRoot : Option Seed) (pos : Nat) :
    List (Bool × Nat) → List Seed → List (Peak × Seed)
  | [], _ => []
  | (true, c) :: rest, seeds =>
    collectProofSeeds ggmLeft ggmRight height start wideRoot (pos + c) rest seeds
  | (false, c) :: rest, seeds =>
    let bs := cover pos c
    match obtainBlockSeeds ggmLeft ggmRight height start wideRoot bs seeds with
    | none => []
    | some (bSeeds, remSeeds) =>
      bs.zip bSeeds ++
        collectProofSeeds ggmLeft ggmRight height start wideRoot (pos + c) rest remSeeds

/-- Look up the seed for sub-block `target` from a covering `(anc, sAnc)` pair. -/
def deriveSeedFromCover {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (coverSeeds : List (Peak × Seed)) (target : Peak) : Option Seed :=
  match coverSeeds.find? (fun bs =>
      decide (bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) with
  | none => none
  | some (anc, sAnc) =>
    some (deriveSubseed ggmLeft ggmRight anc.h anc.p sAnc target.h target.p)

/-- Look up the recorded hash of block `b` in the Step 1 replay table. -/
def lookupRecordedHash {Hash : Type} (recorded : List (Peak × Hash)) (b : Peak) : Option Hash :=
  match recorded.find? (fun bh => bh.1 == b) with
  | none => none
  | some (_, x) => some x

/-- Collect hashes for all hidden runs and (when `emitSeeds = true`) seeds for all
    revealed runs of the sliced proof (§8.1 Steps 3 & 4). -/
def buildSlicedRuns {Hash Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (recorded : List (Peak × Hash))
    (coverSeeds : List (Peak × Seed))
    (emitSeeds : Bool)
    (pos : Nat) :
    List (Bool × Nat) → Option (List Hash × List Seed × List Peak)
  | [] => some ([], [], [])
  | (true, c) :: rest =>
    let bs := cover pos c
    match bs.mapM (lookupRecordedHash recorded),
          buildSlicedRuns ggmLeft ggmRight recorded coverSeeds emitSeeds (pos + c) rest with
    | some curHashes, some (tailH, tailS, tailB) =>
      some (curHashes ++ tailH, tailS, tailB)
    | _, _ => none
  | (false, c) :: rest =>
    let bs := cover pos c
    let curSeedsOpt : Option (List Seed) :=
      if emitSeeds then bs.mapM (deriveSeedFromCover ggmLeft ggmRight coverSeeds)
      else some []
    match curSeedsOpt,
          buildSlicedRuns ggmLeft ggmRight recorded coverSeeds emitSeeds (pos + c) rest with
    | some curSeeds, some (tailH, tailS, tailB) =>
      some (tailH, curSeeds ++ tailS, bs ++ tailB)
    | _, _ => none

/-- Executable §8.1 Run-Interval Slicing of a verified `PeakProof` to the subset of revealed
    indices satisfying `keepIdx : Nat → Bool`, with redaction mode `redact : Bool`.
    Runs in `O(|entries| + |hashes| + height)` — never expanding hidden runs! -/
def sliceProof {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (keepIdx : Nat → Bool)
    (redact : Bool) :
    Option (PeakProof PubKey SeqId Seed Hash DigestRef Sig × List Peak) :=
  let optWide : Option (Option Seed × List Seed) :=
    if proof.wideSeeds then
      match proof.seeds with
      | [sRoot] => some (some sRoot, [])
      | _ => none
    else
      some (none, proof.seeds)
  match optWide with
  | none => none
  | some (wideRoot, initSeeds) =>
    let inRuns := expandRuns proof.firstHidden proof.runLengths
    match parseRuns ops resolve proof.height proof.start wideRoot
        proof.start inRuns initSeeds proof.hashes proof.entries with
    | none => none
    | some parsed =>
      let (_, recorded) := feedBlocksTracked ops.hashNode [] [] parsed.blocks
      match sliceRunsRaw keepIdx proof.start inRuns proof.entries with
      | none => none
      | some (rawSegs, entries') =>
        if entries'.isEmpty then none
        else
          match coalesceSegments rawSegs with
          | none => none
          | some (firstHidden', runLengths') =>
            let outRuns := expandRuns firstHidden' runLengths'
            let wideSeeds' := !redact && proof.wideSeeds
            let coverSeeds :=
              match wideRoot with
              | some sRoot => [(⟨proof.height, proof.start⟩, sRoot)]
              | none =>
                collectProofSeeds ops.ggmLeft ops.ggmRight
                  proof.height proof.start none proof.start inRuns initSeeds
            match buildSlicedRuns ops.ggmLeft ops.ggmRight recorded coverSeeds
                (!wideSeeds') proof.start outRuns with
            | none => none
            | some (hashes', subSeeds, revealedBlocks) =>
              let seeds' := if wideSeeds' then proof.seeds else subSeeds
              some ({
                author      := proof.author
                seqId       := proof.seqId
                height      := proof.height
                start       := proof.start
                firstHidden := firstHidden'
                runLengths  := runLengths'
                wideSeeds   := wideSeeds'
                seeds       := seeds'
                hashes      := hashes'
                entries     := entries'
                signature   := proof.signature
              }, revealedBlocks)

/-- **Redacting Slice Disables `wide_seeds` (§4.2, §8.1 Step 4):**
    Whenever `sliceProof` runs with `redact = true`, the resulting proof always has
    `wideSeeds = false` (erasing any peak-wide root seed). -/
theorem sliceProof_redact_wideSeeds_false
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof out : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (keepIdx : Nat → Bool)
    (revBlocks : List Peak)
    (hs : sliceProof ops proof resolve keepIdx true = some (out, revBlocks)) :
    out.wideSeeds = false := by
  unfold sliceProof at hs
  cases hopt : (if proof.wideSeeds then
      match proof.seeds with
      | [sRoot] => some (some sRoot, ([] : List Seed))
      | _ => none
    else some (none, proof.seeds)) with
  | none => simp [hopt] at hs
  | some wp =>
    simp only [hopt] at hs
    cases hp : parseRuns ops resolve proof.height proof.start wp.1 proof.start
        (expandRuns proof.firstHidden proof.runLengths) wp.2 proof.hashes proof.entries with
    | none => simp [hp] at hs
    | some parsed =>
      simp only [hp] at hs
      cases hraw : sliceRunsRaw keepIdx proof.start (expandRuns proof.firstHidden proof.runLengths)
          proof.entries with
      | none => simp [hraw] at hs
      | some rp =>
        simp only [hraw] at hs
        split at hs; · cases hs
        split at hs; · cases hs
        split at hs; · cases hs
        simp only [Bool.not_true, Bool.false_and] at hs
        injection hs with hpair
        rcases Prod.mk.inj hpair with ⟨hout, _⟩
        rw [← hout]

/-! ### Step 3 Hash Lookup Totality & Step 4 Seed-Cover Totality (§8.1) -/

/-- **Step 3 Slicing Lookup Guarantee (§8.1 Step 3, including Nested Slicing):**
    For *any* aligned tiling `bs` of peak `(H_m, P_m)` and *any* new hidden run `[xNew, xNew + cNew)`
    inside `(H_m, P_m)` such that every input block overlapping `[xNew, xNew + cNew)` lies wholly
    inside `[xNew, xNew + cNew)`, EVERY block `target ∈ cover xNew cNew` is guaranteed to be
    recorded in `(feedBlocksTracked hashNode [] [] bs).2`, so `lookupRecordedHash` always succeeds! -/
theorem step3_lookup_always_succeeds {Hash : Type}
    (hashNode : Hash → Hash → Hash)
    (H_m P_m : Nat) (hP : 2 ^ H_m ∣ P_m)
    (bs : List (Peak × Hash))
    (ht : ValidTiling P_m (2 ^ H_m) (bs.map Prod.fst))
    (xNew cNew : Nat)
    (h_in_pk : P_m ≤ xNew ∧ xNew + cNew ≤ P_m + 2 ^ H_m)
    (h_hidden_contained : ∀ bh ∈ bs,
      bh.1.p < xNew + cNew → xNew < bh.1.endExcl →
        xNew ≤ bh.1.p ∧ bh.1.endExcl ≤ xNew + cNew)
    (target : Peak) (htarget : target ∈ cover xNew cNew) :
    ∃ x, lookupRecordedHash (feedBlocksTracked hashNode [] [] bs).2 target = some x := by
  rcases validTiling_exists_evalTree H_m P_m hP bs ht with ⟨t, ht_eq⟩
  rcases (cover_validTiling xNew cNew).mem_bounds htarget with ⟨hal_t, hlo_t, hhi_t⟩
  have hsub_pk : Peak.SubsetOf target ⟨H_m, P_m⟩ := by
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hhi_t ⊢
    omega
  have hno_sup : ∀ bh ∈ t.blocks, Peak.SubsetOf target bh.1 → bh.1.h ≤ target.h := by
    intro bh hbh hsub_bh
    rw [ht_eq] at hbh
    have ht_pos : 0 < target.size := target.size_pos
    have hbh_mem_fst : bh.1 ∈ bs.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hbh
    rcases ht.mem_bounds hbh_mem_fst with ⟨hal_bh, _, _⟩
    dsimp [Peak.SubsetOf] at hsub_bh
    have hov₁ : bh.1.p < xNew + cNew := by
      dsimp [Peak.endExcl] at hhi_t; omega
    have hov₂ : xNew < bh.1.endExcl := by
      dsimp [Peak.SubsetOf, Peak.endExcl] at hsub_bh ⊢; omega
    rcases h_hidden_contained bh hbh hov₁ hov₂ with ⟨hbh_lo, hbh_hi⟩
    exact cover_block_maximal xNew cNew htarget bh.1 hal_bh hbh_lo hbh_hi hsub_bh
  rcases slicing_records_maximal_subblock hashNode t hP [] []
    (by intro _ hm; cases hm) target hal_t hsub_pk hno_sup with ⟨xSub, hrec_mem, _⟩
  rw [ht_eq] at hrec_mem
  unfold lookupRecordedHash
  cases hfind : (feedBlocksTracked hashNode [] [] bs).2.find? (fun bh => bh.1 == target) with
  | some pair => exact ⟨pair.2, rfl⟩
  | none =>
    have hnone := List.find?_eq_none.mp hfind (target, xSub) hrec_mem
    simp at hnone

/-- **Step 4 Nested Seed-Cover Totality (§8.1 Step 4):**
    Whenever a new revealed run `[xNew, xNew + cNew)` lies inside an input revealed run
    `[xIn, xIn + cIn)` whose cover blocks are present in `coverSeeds`, EVERY block
    `target ∈ cover xNew cNew` has a covering ancestor in `coverSeeds`, so
    `deriveSeedFromCover` always succeeds! -/
theorem deriveSeedFromCover_always_succeeds {Seed : Type}
    (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (coverSeeds : List (Peak × Seed))
    (xIn cIn xNew cNew : Nat)
    (hlo : xIn ≤ xNew) (hhi : xNew + cNew ≤ xIn + cIn)
    (hcover_in : ∀ b ∈ cover xIn cIn, ∃ s, (b, s) ∈ coverSeeds)
    (target : Peak) (htarget : target ∈ cover xNew cNew) :
    ∃ s, deriveSeedFromCover ggmLeft ggmRight coverSeeds target = some s := by
  rcases cover_nested_subblock xIn cIn xNew cNew hlo hhi htarget with ⟨anc, hanc_mem, _, hsub⟩
  rcases hcover_in anc hanc_mem with ⟨sAnc, hsAnc_mem⟩
  unfold deriveSeedFromCover
  cases hfind : coverSeeds.find? (fun bs =>
      decide (bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) with
  | some pair => exact ⟨_, rfl⟩
  | none =>
    have hnone := List.find?_eq_none.mp hfind (anc, sAnc) hsAnc_mem
    dsimp [Peak.SubsetOf] at hsub
    simp [hsub.1, hsub.2] at hnone

/-! ### End-to-End Slicing Completeness Theorem (§8.1) -/

private theorem pairwise_filter_split {α : Type} (key : α → Nat) (mid : Nat)
    (p q : α → Bool) (xs : List α)
    (hpw : xs.Pairwise (fun a b => key a < key b))
    (hp : ∀ x ∈ xs, p x = true → key x < mid)
    (hq : ∀ x ∈ xs, q x = true → mid ≤ key x) :
    xs.filter (fun x => p x || q x) = xs.filter p ++ xs.filter q := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.pairwise_cons] at hpw
    rcases hpw with ⟨hlt_all, hpw_as⟩
    have ih_eq := ih hpw_as
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons]
    cases hpa : p a with
    | true =>
      have hqa : q a = false := by
        cases hq_val : q a with
        | false => rfl
        | true =>
          have h1 := hp a (List.mem_cons_self ..) hpa
          have h2 := hq a (List.mem_cons_self ..) hq_val
          omega
      simp [hqa, ih_eq]
    | false =>
      cases hqa : q a with
      | false => simp [ih_eq]
      | true =>
        have ha_ge : mid ≤ key a := hq a (List.mem_cons_self ..) hqa
        have hfp_nil : as.filter p = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx hpx
          have hlt := hlt_all x hx
          have hx_lt := hp x (List.mem_cons_of_mem _ hx) hpx
          omega
        simp [hfp_nil, ih_eq]

private theorem pairwise_exact_range {α : Type} (key : α → Nat) (x c : Nat) (xs : List α)
    (hpw : xs.Pairwise (fun a b => key a < key b))
    (hbnd : ∀ a ∈ xs, x ≤ key a ∧ key a < x + c)
    (hcov : ∀ i, i < c → ∃ a ∈ xs, key a = x + i) :
    xs.map key = (List.range c).map (fun i => x + i) := by
  induction c generalizing x xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a _ => have := hbnd a (List.mem_cons_self ..); omega
  | succ c' ih =>
    cases xs with
    | nil =>
      rcases hcov 0 (by omega) with ⟨_, hm, _⟩; cases hm
    | cons a as =>
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hlt_all, hpw_as⟩
      have ha_bnd := hbnd a (List.mem_cons_self ..)
      have ha_eq : key a = x := by
        rcases hcov 0 (by omega) with ⟨b, hb, hkb⟩
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb_as
        · omega
        · have := hlt_all b hb_as; omega
      have hrange : (List.range (c' + 1)).map (fun i => x + i) =
          x :: (List.range c').map (fun i => (x + 1) + i) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, List.cons.injEq, true_and]
        apply List.map_congr_left
        intro i _; dsimp [Function.comp]; omega
      rw [List.map_cons, ha_eq, hrange]
      congr 1
      apply ih (x + 1) as hpw_as
      · intro b hb
        have hlt := hlt_all b hb
        have hbb := hbnd b (List.mem_cons_of_mem _ hb)
        omega
      · intro i hi
        rcases hcov (i + 1) (by omega) with ⟨b, hb, hkb⟩
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb_as
        · omega
        · exact ⟨b, hb_as, by omega⟩

private theorem parseRuns_revealed_pairwise
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve height start wideRoot pos runs seeds hashes entries = some parsed) :
    parsed.revealed.Pairwise (fun a b => a.1 < b.1) ∧
    (∀ tr ∈ parsed.revealed, pos ≤ tr.1 ∧ tr.1 < pos + runs.foldr (fun rc acc => rc.2 + acc) 0) := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp; injection hp with hres; subst hres
    exact ⟨List.Pairwise.nil, by intro _ h; cases h⟩
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp; split at hp; · cases hp
      cases hrec : parseRuns ops resolve height start wideRoot (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec] at hp; injection hp with hres; subst hres
        rcases ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec with ⟨hpw, hbnd⟩
        refine ⟨hpw, fun tr htr => ?_⟩
        have := hbnd tr htr; dsimp; omega
    | false =>
      dsimp [parseRuns] at hp
      cases hopt : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => simp [hopt] at hp
      | some sp =>
        rcases sp with ⟨bSeeds, remSeeds⟩
        simp only [hopt] at hp
        have hbSeeds_len := obtainBlockSeeds_length _ _ _ _ _ _ _ _ _ hopt
        split at hp; · cases hp
        next hent_ok =>
        cases hrec : parseRuns ops resolve height start wideRoot (pos + c) rest remSeeds hashes
            (entries.drop c) with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec] at hp; injection hp with hres; subst hres
          rcases ih (pos + c) remSeeds hashes (entries.drop c) tail hrec with ⟨hpw_t, hbnd_t⟩
          let pairs := (entries.take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))
          have hcur_len : (entries.take c).length = c := by rw [List.length_take]; omega
          have hsalts_len := expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c
            (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len
          have hpairs_len : pairs.length = c := by dsimp [pairs]; simp [hcur_len, hsalts_len]
          have hunit_pw : ∀ (q : Nat) (ps : List (DigestRef × Seed)),
              ((unitBlocks q ps).map (fun x => (x.1.p, x.2.1, x.2.2))).Pairwise (fun a b => a.1 < b.1) ∧
              ∀ tr ∈ (unitBlocks q ps).map (fun x => (x.1.p, x.2.1, x.2.2)), q ≤ tr.1 ∧ tr.1 < q + ps.length := by
            intro q ps
            induction ps generalizing q with
            | nil => exact ⟨List.Pairwise.nil, by intro _ h; cases h⟩
            | cons p' ps' ihp =>
              rcases ihp (q + 1) with ⟨hpw', hbnd'⟩
              simp only [unitBlocks, List.map_cons, List.pairwise_cons, List.length_cons]
              refine ⟨⟨fun tr htr => ?_, hpw'⟩, fun tr htr => ?_⟩
              · have := hbnd' tr htr; omega
              · simp only [List.mem_cons] at htr
                rcases htr with rfl | ht
                · dsimp; omega
                · have := hbnd' tr ht; omega
          rcases hunit_pw pos pairs with ⟨hpw_c, hbnd_c⟩
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_append]
            refine ⟨hpw_c, hpw_t, fun a ha b hb => ?_⟩
            have ha_b := hbnd_c a ha
            have hb_b := hbnd_t b hb
            omega
          · intro tr htr
            rw [List.mem_append] at htr
            rcases htr with h1 | h2
            · have := hbnd_c tr h1; dsimp; omega
            · have := hbnd_t tr h2; dsimp; omega

private theorem unitBlocks_length {α : Type} (q : Nat) (xs : List α) :
    (unitBlocks q xs).length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons _ _ ih => simp [unitBlocks, ih]

private theorem unitBlocks_getElem {α : Type} (q : Nat) (xs : List α) (k : Nat)
    (hk : k < xs.length) :
    (unitBlocks q xs)[k]'(by rw [unitBlocks_length]; exact hk) = (⟨0, q + k⟩, xs[k]) := by
  induction xs generalizing q k with
  | nil => cases hk
  | cons x xs' ih =>
    cases k with
    | zero => simp [unitBlocks]
    | succ j =>
      simp only [unitBlocks, List.getElem_cons_succ]
      rw [ih (q + 1) j (by simp at hk; omega)]
      simp [Nat.add_assoc, Nat.add_comm 1 j]

private theorem sliceRevealedRun_props {DigestRef : Type} (keepIdx : Nat → Bool) (pos : Nat)
    (xs : List DigestRef) :
    segTotal (sliceRevealedRun keepIdx pos xs).1 = xs.length ∧
    (∀ s ∈ (sliceRevealedRun keepIdx pos xs).1, 1 ≤ s.2) ∧
    (∀ idx, pos ≤ idx → idx < pos + xs.length →
      segKindAt pos idx (sliceRevealedRun keepIdx pos xs).1 = some (!keepIdx idx)) ∧
    ((sliceRevealedRun keepIdx pos xs).1 ≠ [] ∨ xs = []) := by
  induction xs generalizing pos with
  | nil =>
    refine ⟨rfl, (by intro _ h; cases h), (by intro _ h1 h2; simp at h2; omega), Or.inr rfl⟩
  | cons r rs ih =>
    rcases ih (pos + 1) with ⟨htot, hpos, hkind, _⟩
    dsimp [sliceRevealedRun]
    by_cases hkeep : keepIdx pos = true
    · simp only [hkeep, ↓reduceIte]
      refine ⟨by dsimp [segTotal]; omega, ?_, ?_, Or.inl (by simp)⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | ht
        · exact Nat.le_refl 1
        · exact hpos s ht
      · intro idx hlo hhi
        dsimp [segKindAt]
        by_cases heq : idx = pos
        · subst heq; simp [hkeep]
        · have hnot : ¬ (pos ≤ idx ∧ idx < pos + 1) := by omega
          simp only [hnot, ↓reduceIte]
          have hhi' : idx < pos + 1 + rs.length := by omega
          exact hkind idx (by omega) hhi'
    · have hkf : keepIdx pos = false := by cases hk : keepIdx pos <;> simp_all
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by dsimp [segTotal]; omega, ?_, ?_, Or.inl (by simp)⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | ht
        · exact Nat.le_refl 1
        · exact hpos s ht
      · intro idx hlo hhi
        dsimp [segKindAt]
        by_cases heq : idx = pos
        · subst heq; simp [hkf]
        · have hnot : ¬ (pos ≤ idx ∧ idx < pos + 1) := by omega
          simp only [hnot, ↓reduceIte]
          have hhi' : idx < pos + 1 + rs.length := by omega
          exact hkind idx (by omega) hhi'

private theorem sliceRevealedRun_kept_filter {DigestRef Seed : Type}
    (keepIdx : Nat → Bool) (pos : Nat) (xs : List DigestRef) (salts : List Seed)
    (hlen : salts.length = xs.length) :
    (sliceRevealedRun keepIdx pos xs).2 =
      ((unitBlocks pos (xs.zip salts)).map (fun x => (x.1.p, x.2.1, x.2.2))
        |>.filter (fun tr => keepIdx tr.1)
        |>.map (fun tr => tr.2.1)) := by
  induction xs generalizing pos salts with
  | nil => simp [sliceRevealedRun, unitBlocks]
  | cons r rs ih =>
    cases salts with
    | nil => simp at hlen
    | cons s ss =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp [sliceRevealedRun, unitBlocks]
      rw [ih (pos + 1) ss hlen]
      cases hk : keepIdx pos <;> simp [hk]

private theorem sliceRunsRaw_of_parseRuns
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (height start : Nat) (wideRoot : Option Seed)
    (keepIdx : Nat → Bool) (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hpos_runs : ∀ r ∈ runs, 1 ≤ r.2)
    (hp : parseRuns ops resolve height start wideRoot pos runs seeds hashes entries = some parsed) :
    ∃ rawSegs entries',
      sliceRunsRaw keepIdx pos runs entries = some (rawSegs, entries') ∧
      segTotal rawSegs = runs.foldr (fun rc acc => rc.2 + acc) 0 ∧
      (∀ s ∈ rawSegs, 1 ≤ s.2) ∧
      (runs ≠ [] → rawSegs ≠ []) ∧
      entries' = (parsed.revealed.filter (fun tr => keepIdx tr.1)).map (fun tr => tr.2.1) ∧
      (∀ bh ∈ parsed.blocks,
        (bh.1.h = 0 ∧ ∃ r salt, (bh.1.p, r, salt) ∈ parsed.revealed) ∨
        (∀ idx, bh.1.ContainsIndex idx → segKindAt pos idx rawSegs = some true)) ∧
      (∀ idx, segKindAt pos idx rawSegs = some false →
        ∃ r salt, (idx, r, salt) ∈ parsed.revealed ∧ keepIdx idx = true) ∧
      (∀ idx r salt, (idx, r, salt) ∈ parsed.revealed →
        segKindAt pos idx rawSegs = some (!keepIdx idx)) := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with hres; subst hres
    refine ⟨[], [], rfl, rfl, (by intro _ h; cases h), (fun h => absurd rfl h), rfl,
      (by intro _ h; cases h), (by intro _ h; cases h), (by intro _ _ _ h; cases h)⟩
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    have hc : 1 ≤ c := hpos_runs (isHid, c) (List.mem_cons_self ..)
    have hpos_rest : ∀ r ∈ rest, 1 ≤ r.2 := fun r hr => hpos_runs r (List.mem_cons_of_mem _ hr)
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp; · cases hp
      next hlen_ok =>
      cases hrec : parseRuns ops resolve height start wideRoot (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec] at hp; injection hp with hres; subst hres
        rcases ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hpos_rest hrec with
          ⟨tSegs, tEnt, hraw, htot, htpos, _, hent, hblks, hfalse, hrevk⟩
        refine ⟨(true, c) :: tSegs, tEnt, ?_, ?_, ?_, fun _ => by simp, hent, ?_, ?_, ?_⟩
        · dsimp [sliceRunsRaw]; rw [hraw]
        · dsimp [segTotal]; omega
        · intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | hmem
          · exact hc
          · exact htpos s hmem
        · intro bh hbh
          simp only [List.mem_append] at hbh
          rcases hbh with hcur | htail_b
          · right
            have hfst : bh.1 ∈ (cover pos c) := by
              have hm := List.mem_map_of_mem (f := Prod.fst) hcur
              rw [List.map_fst_zip (by simp [Nat.not_lt.mp hlen_ok])] at hm
              exact hm
            rcases (cover_validTiling pos c).mem_bounds hfst with ⟨_, hlo_b, hhi_b⟩
            intro idx hcont
            dsimp [Peak.ContainsIndex] at hcont
            dsimp [segKindAt]
            have h1 : pos ≤ idx ∧ idx < pos + c := by omega
            simp [h1]
          · rcases hblks bh htail_b with h0 | hall
            · exact Or.inl h0
            · right
              have hvt_t := (parseRuns_validTiling ops resolve height start wideRoot (pos + c)
                rest seeds (hashes.drop (cover pos c).length) entries tail hrec).1
              have hmem_fst := List.mem_map_of_mem (f := Prod.fst) htail_b
              rcases hvt_t.mem_bounds hmem_fst with ⟨_, hlo_b, _⟩
              intro idx hcont
              dsimp [Peak.ContainsIndex] at hcont
              dsimp [segKindAt]
              have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by omega
              simp [hnot, hall idx hcont]
        · intro idx hsf
          dsimp [segKindAt] at hsf
          split at hsf
          · cases hsf
          · exact hfalse idx hsf
        · intro idx r salt hrm
          have hblk_m := (parseRuns_validTiling ops resolve height start wideRoot (pos + c)
            rest seeds (hashes.drop (cover pos c).length) entries tail hrec).2 idx r salt hrm
          have hvt_t := (parseRuns_validTiling ops resolve height start wideRoot (pos + c)
            rest seeds (hashes.drop (cover pos c).length) entries tail hrec).1
          have hbnd := hvt_t.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hblk_m)
          dsimp [segKindAt]
          have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by have := hbnd.2.1; dsimp at this; omega
          simp [hnot, hrevk idx r salt hrm]
    | false =>
      dsimp [parseRuns] at hp
      cases hopt : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => simp [hopt] at hp
      | some sp =>
        rcases sp with ⟨bSeeds, remSeeds⟩
        simp only [hopt] at hp
        have hbSeeds_len := obtainBlockSeeds_length _ _ _ _ _ _ _ _ _ hopt
        split at hp; · cases hp
        next hent_ok =>
        cases hrec : parseRuns ops resolve height start wideRoot (pos + c) rest remSeeds hashes
            (entries.drop c) with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec] at hp; injection hp with hres; subst hres
          rcases ih (pos + c) remSeeds hashes (entries.drop c) tail hpos_rest hrec with
            ⟨tSegs, tEnt, hraw, htot, htpos, _, hent, hblks, hfalse, hrevk⟩
          let curEntries := entries.take c
          have hcur_len : curEntries.length = c := by dsimp [curEntries]; rw [List.length_take]; omega
          let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)
          have hsalts_len : salts.length = c :=
            expandBlockSeeds_length _ _ pos c (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len
          rcases sliceRevealedRun_props keepIdx pos curEntries with
            ⟨hcur_tot, hcur_pos, hcur_kind, hcur_ne⟩
          have hcur_tot_c : segTotal (sliceRevealedRun keepIdx pos curEntries).1 = c := by
            rw [hcur_tot, hcur_len]
          refine ⟨(sliceRevealedRun keepIdx pos curEntries).1 ++ tSegs,
            (sliceRevealedRun keepIdx pos curEntries).2 ++ tEnt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp [sliceRunsRaw]
            simp only [hent_ok, ↓reduceIte, hraw]
            rfl
          · have hseg_app : ∀ xs ys, segTotal (xs ++ ys) = segTotal xs + segTotal ys := by
              intro xs ys; induction xs with | nil => simp [segTotal] | cons a _ iha => simp [segTotal, iha, Nat.add_assoc]
            rw [hseg_app, hcur_tot_c, htot]; rfl
          · intro s hs
            rw [List.mem_append] at hs
            rcases hs with h1 | h2
            · exact hcur_pos s h1
            · exact htpos s h2
          · intro _
            rcases hcur_ne with hne_c | hnil_c
            · intro happ; exact hne_c (List.append_eq_nil_iff.mp happ).1
            · rw [hnil_c] at hcur_len; simp at hcur_len; omega
          · rw [List.filter_append, List.map_append, ← hent]
            congr 1
            exact sliceRevealedRun_kept_filter keepIdx pos curEntries salts (by omega)
          · intro bh hbh
            rw [List.mem_append] at hbh
            rcases hbh with hcur | htail_b
            · left
              rw [unitBlocks_mem_iff] at hcur
              rcases hcur with ⟨i, hi, hbeq, _⟩
              have hi_p : i < (curEntries.zip salts).length := by simp at hi ⊢; omega
              rw [hbeq]
              refine ⟨rfl, (curEntries.zip salts)[i].1, (curEntries.zip salts)[i].2, ?_⟩
              apply List.mem_append_left
              rw [List.mem_map]
              refine ⟨(⟨0, pos + i⟩, (curEntries.zip salts)[i]), ?_, rfl⟩
              rw [unitBlocks_mem_iff]
              exact ⟨i, hi_p, rfl, rfl⟩
            · rcases hblks bh htail_b with ⟨h0, r, salt, hrm⟩ | hall
              · exact Or.inl ⟨h0, r, salt, List.mem_append_right _ hrm⟩
              · right
                have hvt_t := (parseRuns_validTiling ops resolve height start wideRoot (pos + c)
                  rest remSeeds hashes (entries.drop c) tail hrec).1
                have hbnd := hvt_t.mem_bounds (List.mem_map_of_mem (f := Prod.fst) htail_b)
                intro idx hcont
                dsimp [Peak.ContainsIndex] at hcont
                rw [segKindAt_append, hcur_tot_c]
                have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by omega
                simp [hnot, hall idx hcont]
          · intro idx hsf
            rw [segKindAt_append, hcur_tot_c] at hsf
            by_cases h1 : pos ≤ idx ∧ idx < pos + c
            · simp only [h1] at hsf
              rw [hcur_kind idx h1.1 (by omega)] at hsf
              have hkeep : keepIdx idx = true := by cases hk : keepIdx idx <;> simp_all
              let i := idx - pos
              have hi_c : i < c := by omega
              have hi_p : i < (curEntries.zip salts).length := by simp [hcur_len, hsalts_len]; exact hi_c
              refine ⟨(curEntries.zip salts)[i].1, (curEntries.zip salts)[i].2, ?_, hkeep⟩
              apply List.mem_append_left
              rw [List.mem_map]
              refine ⟨(⟨0, pos + i⟩, (curEntries.zip salts)[i]), ?_, by simp [i, Nat.add_sub_cancel' h1.1]⟩
              rw [unitBlocks_mem_iff]
              exact ⟨i, hi_p, rfl, rfl⟩
            · simp only [h1] at hsf
              rcases hfalse idx hsf with ⟨r, salt, hrm, hkeep⟩
              exact ⟨r, salt, List.mem_append_right _ hrm, hkeep⟩
          · intro idx r salt hrm
            rw [List.mem_append] at hrm
            rcases hrm with hcur | htail_r
            · rw [List.mem_map] at hcur
              rcases hcur with ⟨⟨blk, pair⟩, hbm, heq⟩
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl⟩
              rw [unitBlocks_mem_iff] at hbm
              rcases hbm with ⟨i, hi, rfl, _⟩
              have hi_c : i < c := by
                rw [List.length_zip, hcur_len, hsalts_len] at hi; omega
              rw [segKindAt_append, hcur_tot_c]
              have h1 : pos ≤ pos + i ∧ pos + i < pos + c := by omega
              simp only [h1]
              exact hcur_kind (pos + i) h1.1 (by omega)
            · have hblk_m := (parseRuns_validTiling ops resolve height start wideRoot (pos + c)
                rest remSeeds hashes (entries.drop c) tail hrec).2 idx r salt htail_r
              have hvt_t := (parseRuns_validTiling ops resolve height start wideRoot (pos + c)
                rest remSeeds hashes (entries.drop c) tail hrec).1
              have hbnd := hvt_t.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hblk_m)
              rw [segKindAt_append, hcur_tot_c]
              have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by have := hbnd.2.1; dsimp at this; omega
              simp only [hnot, ↓reduceIte]
              exact hrevk idx r salt htail_r

/-- Every `(b, s)` emitted by `collectProofSeeds` over alternating positive runs `expandRuns isHid lens`
    is an aligned sub-block whose derived leaf salts match `parseRuns`'s revealed triples, and every
    contiguous revealed interval `[xNew, xNew + cNew)` lies inside a single input revealed run! -/
private theorem collectProofSeeds_sound
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (isHid : Bool) (lens : List Nat) (hpos : ∀ c ∈ lens, 1 ≤ c)
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve height start wideRoot pos (expandRuns isHid lens) seeds hashes entries = some parsed) :
    let cs := collectProofSeeds ops.ggmLeft ops.ggmRight height start wideRoot pos (expandRuns isHid lens) seeds
    (∀ bs ∈ cs, bs.1.Aligned) ∧
    (∀ xNew cNew, 1 ≤ cNew →
      (∀ i, xNew ≤ i → i < xNew + cNew → ∃ r salt, (i, r, salt) ∈ parsed.revealed) →
      ∃ xIn cIn, (xIn ≤ xNew ∧ xNew + cNew ≤ xIn + cIn) ∧
        ∀ b ∈ cover xIn cIn, ∃ s, (b, s) ∈ cs) ∧
    (∀ idx r salt, (idx, r, salt) ∈ parsed.revealed →
      ∀ b s, (b, s) ∈ cs → b.ContainsIndex idx →
        deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p s 0 idx = salt) := by
  induction lens generalizing pos isHid seeds hashes entries parsed with
  | nil =>
    dsimp [expandRuns, parseRuns] at hp; injection hp with hres; subst hres
    refine ⟨(by intro _ h; cases h), ?_, (by intro _ _ _ h; cases h)⟩
    intro xNew cNew hc hrev
    rcases hrev xNew (Nat.le_refl _) (by omega) with ⟨_, _, hm⟩; cases hm
  | cons c cs ih =>
    have hc : 1 ≤ c := hpos c (List.mem_cons_self ..)
    have hpos_cs : ∀ x ∈ cs, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    cases isHid with
    | true =>
      dsimp [expandRuns, Bool.not, parseRuns] at hp
      split at hp; · cases hp
      cases hrec : parseRuns ops resolve height start wideRoot (pos + c) (expandRuns false cs) seeds
          (hashes.drop (cover pos c).length) entries with
      | none => rw [hrec] at hp; cases hp
      | some tail =>
        rw [hrec] at hp; injection hp with hres; subst hres
        exact ih (pos + c) false hpos_cs seeds (hashes.drop (cover pos c).length) entries tail hrec
    | false =>
      dsimp [expandRuns, Bool.not, parseRuns] at hp
      cases hopt : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => rw [hopt] at hp; cases hp
      | some sp =>
        rcases sp with ⟨bSeeds, remSeeds⟩
        rw [hopt] at hp; dsimp only at hp
        have hbSeeds_len := obtainBlockSeeds_length _ _ _ _ _ _ _ _ _ hopt
        split at hp; · cases hp
        next hent_ok =>
        cases hrec : parseRuns ops resolve height start wideRoot (pos + c) (expandRuns true cs) remSeeds hashes
            (entries.drop c) with
        | none => rw [hrec] at hp; cases hp
        | some tail =>
          rw [hrec] at hp; injection hp with hres; subst hres
          rcases ih (pos + c) true hpos_cs remSeeds hashes (entries.drop c) tail hrec with ⟨hal_t, hrun_t, hder_t⟩
          have hcs_eq : collectProofSeeds ops.ggmLeft ops.ggmRight height start wideRoot pos
              (expandRuns false (c :: cs)) seeds =
              (cover pos c).zip bSeeds ++
                collectProofSeeds ops.ggmLeft ops.ggmRight height start wideRoot (pos + c)
                  (expandRuns true cs) remSeeds := by
            dsimp [expandRuns, Bool.not, collectProofSeeds]; rw [hopt]
          have htail_ge : ∀ pos' runs' seeds',
              ∀ bs ∈ collectProofSeeds ops.ggmLeft ops.ggmRight height start wideRoot pos' runs' seeds',
                pos' ≤ bs.1.p := by
            intro pos' runs' seeds'
            induction runs' generalizing pos' seeds' with
            | nil => intro _ h; cases h
            | cons hd' tl' ih' =>
              rcases hd' with ⟨ihid', c'⟩
              cases ihid' with
              | true => intro bs hbs; have := ih' (pos' + c') seeds' bs hbs; omega
              | false =>
                intro bs hbs
                dsimp [collectProofSeeds] at hbs
                cases hopt' : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot
                    (cover pos' c') seeds' with
                | none => simp [hopt'] at hbs
                | some sp' =>
                  simp only [hopt'] at hbs
                  rw [List.mem_append] at hbs
                  rcases hbs with h1 | h2
                  · have hf : bs.1 ∈ cover pos' c' := by
                      have := List.mem_map_of_mem (f := Prod.fst) h1
                      have hl := obtainBlockSeeds_length _ _ _ _ _ _ _ _ _ hopt'
                      rw [List.map_fst_zip (by omega)] at this; exact this
                    exact (cover_validTiling pos' c').mem_bounds hf |>.2.1
                  · have := ih' (pos' + c') sp'.2 bs h2; omega
          have hcur_len : (entries.take c).length = c := by rw [List.length_take]; omega
          have hsalts_len := expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c
            (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len
          -- Index `pos + c` is NOT in `tail.revealed` because `expandRuns true cs` is either empty
          -- or starts with a hidden run `(true, c₂)` of length `c₂ ≥ 1`!
          have htail_not_boundary : ∀ r salt, (pos + c, r, salt) ∉ tail.revealed := by
            intro r salt hm
            cases cs with
            | nil =>
              dsimp [expandRuns, parseRuns] at hrec; injection hrec with ht; subst ht; cases hm
            | cons c₂ cs₂ =>
              have hc₂ : 1 ≤ c₂ := hpos_cs c₂ (List.mem_cons_self ..)
              dsimp [expandRuns, Bool.not, parseRuns] at hrec
              split at hrec; · cases hrec
              cases hrec₂ : parseRuns ops resolve height start wideRoot (pos + c + c₂)
                  (expandRuns false cs₂) remSeeds (hashes.drop (cover (pos + c) c₂).length) (entries.drop c) with
              | none => rw [hrec₂] at hrec; cases hrec
              | some tail₂ =>
                rw [hrec₂] at hrec; injection hrec with ht; subst ht
                have hbnd₂ := (parseRuns_revealed_pairwise ops resolve height start wideRoot
                  (pos + c + c₂) (expandRuns false cs₂) remSeeds
                  (hashes.drop (cover (pos + c) c₂).length) (entries.drop c) tail₂ hrec₂).2
                  (pos + c, r, salt) hm
                omega
          have hcur_lt_boundary : ∀ tr ∈ (unitBlocks pos ((entries.take c).zip
              (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).map
              (fun x => (x.1.p, x.2.1, x.2.2)),
              pos ≤ tr.1 ∧ tr.1 < pos + c := by
            intro tr htr
            rw [List.mem_map] at htr
            rcases htr with ⟨⟨blk, pair⟩, hbm, rfl⟩
            rw [unitBlocks_mem_iff] at hbm
            rcases hbm with ⟨i, hi, rfl, _⟩
            have hi_c : i < c := by
              rw [List.length_zip, hcur_len, hsalts_len] at hi; omega
            dsimp; omega
          rw [hcs_eq]
          refine ⟨?_, ?_, ?_⟩
          · intro bs hbs
            rw [List.mem_append] at hbs
            rcases hbs with h1 | h2
            · have hf : bs.1 ∈ cover pos c := by
                have := List.mem_map_of_mem (f := Prod.fst) h1
                rw [List.map_fst_zip (by omega)] at this; exact this
              exact (cover_validTiling pos c).mem_bounds hf |>.1
            · exact hal_t bs h2
          · intro xNew cNew hcNew hrev
            by_cases hle_end : xNew + cNew ≤ pos + c
            · have hx_ge : pos ≤ xNew := by
                rcases hrev xNew (Nat.le_refl _) (by omega) with ⟨r, salt, hrm⟩
                rw [List.mem_append] at hrm
                rcases hrm with h1 | h2
                · exact (hcur_lt_boundary _ h1).1
                · have := (parseRuns_revealed_pairwise ops resolve height start wideRoot (pos + c)
                    (expandRuns true cs) remSeeds hashes (entries.drop c) tail hrec).2 _ h2
                  omega
              refine ⟨pos, c, ⟨hx_ge, hle_end⟩, fun b hb => ?_⟩
              rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
              refine ⟨bSeeds[j]'(by omega), List.mem_append_left _ ?_⟩
              exact List.mem_of_getElem (i := j) (h := by simp [hbSeeds_len]; exact hj) (by simp)
            · by_cases hge_start : pos + c ≤ xNew
              · have hrev_tail : ∀ i, xNew ≤ i → i < xNew + cNew → ∃ r salt, (i, r, salt) ∈ tail.revealed := by
                  intro i hi₁ hi₂
                  rcases hrev i hi₁ hi₂ with ⟨r, salt, hrm⟩
                  rw [List.mem_append] at hrm
                  rcases hrm with h1 | h2
                  · have := hcur_lt_boundary _ h1; omega
                  · exact ⟨r, salt, h2⟩
                rcases hrun_t xNew cNew hcNew hrev_tail with ⟨xIn, cIn, hsub, hcov⟩
                exact ⟨xIn, cIn, hsub, fun b hb => let ⟨s, hs⟩ := hcov b hb; ⟨s, List.mem_append_right _ hs⟩⟩
              · exfalso
                rcases hrev (pos + c) (by omega) (by omega) with ⟨r, salt, hrm⟩
                rw [List.mem_append] at hrm
                rcases hrm with h1 | h2
                · have := hcur_lt_boundary _ h1; omega
                · exact htail_not_boundary r salt h2
          · intro idx r salt hrm b s hbs hcont
            rw [List.mem_append] at hrm
            rcases hrm with hcur | htail_r
            · rw [List.mem_map] at hcur
              rcases hcur with ⟨⟨blk, pair⟩, hbm, heq⟩
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨rfl, rfl, rfl⟩
              rw [unitBlocks_mem_iff] at hbm
              rcases hbm with ⟨i, hi, rfl, hp_i⟩
              have hi_c : i < c := by
                rw [List.length_zip, hcur_len, hsalts_len] at hi; omega
              have hsalt_eq : pair.2 = (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))[i]'(by omega) := by
                have := congrArg Prod.snd hp_i
                simp only [List.getElem_zip] at this; exact this
              rw [List.mem_append] at hbs
              rcases hbs with h1 | h2
              · rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight pos c
                  (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len i hi_c with
                  ⟨b₀, s₀, hb₀_mem, hcont₀, hget₀⟩
                have huniq : ∀ {p' r' : Nat} {bs' : List Peak} {ss' : List Seed},
                    ValidTiling p' r' bs' → ss'.length = bs'.length →
                    ∀ {b₁ b₂ : Peak} {s₁ s₂ : Seed},
                      (b₁, s₁) ∈ bs'.zip ss' → (b₂, s₂) ∈ bs'.zip ss' →
                      b₁.ContainsIndex (pos + i) → b₂.ContainsIndex (pos + i) →
                      b₁ = b₂ ∧ s₁ = s₂ := by
                  intro p' r' bs' ss' hvt' hlen'
                  induction hvt' generalizing ss' with
                  | nil _ => intro _ _ _ _ h _; cases h
                  | @cons p₀ r₀ head tl hp₀ _ hle₀ htail₀ ihu =>
                    cases ss' with
                    | nil => simp at hlen'
                    | cons sh st =>
                      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen'
                      intro b₁ b₂ s₁ s₂ hm₁ hm₂ hc₁ hc₂
                      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm₁ hm₂
                      rcases hm₁ with ⟨rfl, rfl⟩ | ht₁ <;> rcases hm₂ with ⟨rfl, rfl⟩ | ht₂
                      · exact ⟨rfl, rfl⟩
                      · exfalso
                        have hfst := List.mem_map_of_mem (f := Prod.fst) ht₂
                        rw [List.map_fst_zip (by omega)] at hfst
                        have hbnd := htail₀.mem_bounds hfst
                        dsimp [Peak.ContainsIndex, Peak.endExcl] at hc₁ hc₂ hbnd; omega
                      · exfalso
                        have hfst := List.mem_map_of_mem (f := Prod.fst) ht₁
                        rw [List.map_fst_zip (by omega)] at hfst
                        have hbnd := htail₀.mem_bounds hfst
                        dsimp [Peak.ContainsIndex, Peak.endExcl] at hc₁ hc₂ hbnd; omega
                      · exact ihu hlen' ht₁ ht₂ hc₁ hc₂
                rcases huniq (cover_validTiling pos c) hbSeeds_len h1 hb₀_mem hcont hcont₀ with ⟨rfl, rfl⟩
                rw [hsalt_eq, hget₀]
              · exfalso
                have hge := htail_ge (pos + c) (expandRuns true cs) remSeeds (b, s) h2
                dsimp [Peak.ContainsIndex] at hcont hge; omega
            · rw [List.mem_append] at hbs
              rcases hbs with h1 | h2
              · exfalso
                have hbnd_idx := (parseRuns_revealed_pairwise ops resolve height start wideRoot (pos + c)
                  (expandRuns true cs) remSeeds hashes (entries.drop c) tail hrec).2 (idx, r, salt) htail_r
                have hf : b ∈ cover pos c := by
                  have := List.mem_map_of_mem (f := Prod.fst) h1
                  rw [List.map_fst_zip (by omega)] at this; exact this
                have hbnd_b := (cover_validTiling pos c).mem_bounds hf
                dsimp [Peak.ContainsIndex] at hcont; omega
              · exact hder_t idx r salt htail_r b s h2 hcont

private theorem parseRuns_wideRoot_salt
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (height start : Nat) (hP : 2 ^ height ∣ start)
    (sRoot : Seed) (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hlo : start ≤ pos) (hhi : pos + runs.foldr (fun rc acc => rc.2 + acc) 0 ≤ start + 2 ^ height)
    (hp : parseRuns ops resolve height start (some sRoot) pos runs seeds hashes entries = some parsed) :
    ∀ idx r salt, (idx, r, salt) ∈ parsed.revealed →
      salt = deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot 0 idx := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp; injection hp with hres; subst hres
    intro _ _ _ h; cases h
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp; split at hp; · cases hp
      cases hrec : parseRuns ops resolve height start (some sRoot) (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec] at hp; injection hp with hres; subst hres
        exact ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail
          (by omega) (by dsimp at hhi; omega) hrec
    | false =>
      dsimp [parseRuns, obtainBlockSeeds] at hp
      split at hp; · cases hp
      cases hrec : parseRuns ops resolve height start (some sRoot) (pos + c) rest seeds hashes
          (entries.drop c) with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec] at hp; injection hp with hres; subst hres
        intro idx r salt hrm
        rw [List.mem_append] at hrm
        rcases hrm with hcur | htail_r
        · rw [List.mem_map] at hcur
          rcases hcur with ⟨⟨blk, pair⟩, hbm, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          rw [unitBlocks_mem_iff] at hbm
          rcases hbm with ⟨i, hi, rfl, hp_i⟩
          let bSeeds := (cover pos c).map (fun b =>
            deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot b.h b.p)
          have hcur_len : (entries.take c).length = c := by rw [List.length_take]; omega
          have hbSeeds_len : bSeeds.length = (cover pos c).length := List.length_map ..
          have hsalts_len := expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c
            (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len
          have hi_c : i < c := by
            dsimp [bSeeds] at hsalts_len
            rw [List.length_zip, hcur_len, hsalts_len] at hi; omega
          have hsalt_eq : pair.2 = (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))[i]'(by omega) := by
            have := congrArg Prod.snd hp_i
            simp only [List.getElem_zip] at this; exact this
          rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight pos c
            (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len i hi_c with
            ⟨b₀, s₀, hb₀_mem, hcont₀, hget₀⟩
          have hs₀_eq : s₀ = deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot b₀.h b₀.p := by
            rcases List.getElem_of_mem hb₀_mem with ⟨j, hj, hpair_j⟩
            simp only [List.getElem_zip, Prod.mk.injEq] at hpair_j
            rcases hpair_j with ⟨hb_j, hs_j⟩
            dsimp [bSeeds] at hs_j
            rw [List.getElem_map] at hs_j
            subst hb_j
            exact hs_j.symm
          have hb₀_in : b₀ ∈ cover pos c := by
            have := List.mem_map_of_mem (f := Prod.fst) hb₀_mem
            rw [List.map_fst_zip (by omega)] at this; exact this
          rcases (cover_validTiling pos c).mem_bounds hb₀_in with ⟨hal_b₀, hlo_b₀, hhi_b₀⟩
          have hsub_pk : Peak.SubsetOf b₀ ⟨height, start⟩ := by
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hhi_b₀ hhi ⊢; omega
          have hb₀_h_le : b₀.h ≤ height := by
            refine Classical.byContradiction fun hgt => ?_
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : height + 1 ≤ b₀.h)
            rw [Nat.pow_succ] at this
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_pk; omega
          have hsub_leaf : Peak.SubsetOf ⟨0, pos + i⟩ b₀ := by
            dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl, Peak.size] at hcont₀ ⊢; omega
          rw [hsalt_eq, hget₀, hs₀_eq]
          exact deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨height, start⟩ b₀ ⟨0, pos + i⟩ sRoot
            hP hal_b₀ (Nat.zero_le _) hb₀_h_le hsub_leaf hsub_pk
        · exact ih (pos + c) seeds hashes (entries.drop c) tail
            (by omega) (by dsimp at hhi; omega) hrec idx r salt htail_r

private theorem buildSlicedRuns_and_parseRuns
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (height start : Nat) (hP : 2 ^ height ∣ start)
    (t : EvalTree Hash height start)
    (recorded : List (Peak × Hash)) (hrec_eq : recorded = (feedBlocksTracked ops.hashNode [] [] t.blocks).2)
    (revealedIn : List (Nat × DigestRef × Seed))
    (hpw : revealedIn.Pairwise (fun a b => a.1 < b.1))
    (hrev_in_blocks : ∀ idx r salt, (idx, r, salt) ∈ revealedIn → (⟨0, idx⟩, ops.hashLeaf (resolve r) salt) ∈ t.blocks)
    (wideRootOut : Option Seed)
    (coverSeeds : List (Peak × Seed))
    (hcover_aligned : ∀ bs ∈ coverSeeds, bs.1.Aligned)
    (hcover_salt : ∀ idx r salt, (idx, r, salt) ∈ revealedIn →
      ∀ b s, (b, s) ∈ coverSeeds → b.ContainsIndex idx →
        deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p s 0 idx = salt)
    (hwide_salt : ∀ sRoot, wideRootOut = some sRoot →
      ∀ idx r salt, (idx, r, salt) ∈ revealedIn →
        deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot 0 idx = salt)
    (outRuns : List (Bool × Nat)) (pos : Nat) (entriesOut : List DigestRef)
    (hbounds : start ≤ pos ∧ pos + outRuns.foldr (fun rc acc => rc.2 + acc) 0 ≤ start + 2 ^ height)
    (hstep3 : ∀ (x c : Nat),
      (∀ i, x ≤ i → i < x + c → segKindAt pos i outRuns = some true) →
      (x = pos ∨ segKindAt pos (x - 1) outRuns = some false) →
      (x + c = pos + outRuns.foldr (fun rc acc => rc.2 + acc) 0 ∨ segKindAt pos (x + c) outRuns = some false) →
      start ≤ x → x + c ≤ start + 2 ^ height →
      ∀ target ∈ cover x c, ∃ h, lookupRecordedHash recorded target = some h)
    (hstep4 : ∀ (x c : Nat), 1 ≤ c →
      (∀ i, x ≤ i → i < x + c → segKindAt pos i outRuns = some false) →
      wideRootOut = none →
      ∀ target ∈ cover x c, ∃ s, deriveSeedFromCover ops.ggmLeft ops.ggmRight coverSeeds target = some s)
    (hpos_out : ∀ r ∈ outRuns, 1 ≤ r.2)
    (halt_out : ∀ (a b : Bool × Nat) (l₁ l₂ : List (Bool × Nat)),
      outRuns = l₁ ++ a :: b :: l₂ → a.1 ≠ b.1)
    (hentries_match :
      let revInRange := revealedIn.filter (fun tr =>
        decide (pos ≤ tr.1 ∧ tr.1 < pos + outRuns.foldr (fun rc acc => rc.2 + acc) 0) &&
        (segKindAt pos tr.1 outRuns == some false))
      entriesOut = revInRange.map (fun tr => tr.2.1) ∧
      ∀ idx, segKindAt pos idx outRuns = some false →
        ∃ r salt, (idx, r, salt) ∈ revInRange) :
    ∃ hashesOut seedsOut revBlks,
      buildSlicedRuns ops.ggmLeft ops.ggmRight recorded coverSeeds wideRootOut.isNone pos outRuns =
        some (hashesOut, seedsOut, revBlks) ∧
      ∃ parsedOut,
        parseRuns ops resolve height start wideRootOut pos outRuns
          (if wideRootOut.isSome then [] else seedsOut) hashesOut entriesOut = some parsedOut ∧
        parsedOut.remSeeds = [] ∧
        parsedOut.remHashes = [] ∧
        parsedOut.remEntries = [] ∧
        (∀ bh ∈ parsedOut.blocks, t.Subtree ops.hashNode bh.1 bh.2) ∧
        parsedOut.revealed = revealedIn.filter (fun tr =>
          decide (pos ≤ tr.1 ∧ tr.1 < pos + outRuns.foldr (fun rc acc => rc.2 + acc) 0) &&
          (segKindAt pos tr.1 outRuns == some false)) := by
  have mapM_of_forall : ∀ {α β : Type} (f : α → Option β) (xs : List α),
      (∀ a ∈ xs, ∃ b, f a = some b) →
      ∃ ys, ∃ hlen : ys.length = xs.length, xs.mapM f = some ys ∧
        ∀ i (hi : i < xs.length), f xs[i] = some (ys[i]'(by rw [hlen]; exact hi)) := by
    intro α β f xs hfa
    induction xs with
    | nil => exact ⟨[], rfl, rfl, fun _ h => by cases h⟩
    | cons a as iha =>
      rcases hfa a (List.mem_cons_self ..) with ⟨b, hb⟩
      rcases iha (fun x hx => hfa x (List.mem_cons_of_mem _ hx)) with ⟨bs, hlen, hbs, hget⟩
      refine ⟨b :: bs, by simp [hlen], ?_, ?_⟩
      · simp [List.mapM_cons, hb, hbs]
      · intro i hi
        cases i with
        | zero => exact hb
        | succ j => exact hget j (by simp at hi; omega)
  have block_subtree : ∀ bh ∈ t.blocks, t.Subtree ops.hashNode bh.1 bh.2 := by
    clear hP hrec_eq hrev_in_blocks hstep3 hstep4 hentries_match hbounds hwide_salt
    induction t with
    | cut _ _ _ => intro bh hbh; simp [EvalTree.blocks] at hbh; rcases hbh with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | node l r ihl ihr =>
      intro bh hbh
      simp [EvalTree.blocks] at hbh
      rcases hbh with h1 | h2
      · exact Or.inr (Or.inl (ihl bh h1))
      · exact Or.inr (Or.inr (ihr bh h2))
  induction outRuns generalizing pos entriesOut with
  | nil =>
    have hfilt_nil : revealedIn.filter (fun tr =>
        decide (pos ≤ tr.1 ∧ tr.1 < pos + ([] : List (Bool × Nat)).foldr (fun rc acc => rc.2 + acc) 0) &&
        (segKindAt pos tr.1 [] == some false)) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro tr _; simp [segKindAt]
    have hent_nil : entriesOut = [] := by rw [hentries_match.1, hfilt_nil]; rfl
    subst hent_nil
    refine ⟨[], [], [], rfl, ⟨[], [], [], [], []⟩, ?_, rfl, rfl, rfl,
      (by intro _ h; cases h), hfilt_nil.symm⟩
    cases wideRootOut <;> rfl
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    have hc : 1 ≤ c := hpos_out (isHid, c) (List.mem_cons_self ..)
    have hpos_rest : ∀ r ∈ rest, 1 ≤ r.2 := fun r hr => hpos_out r (List.mem_cons_of_mem _ hr)
    have halt_rest : ∀ (a b : Bool × Nat) (l₁ l₂ : List (Bool × Nat)),
        rest = l₁ ++ a :: b :: l₂ → a.1 ≠ b.1 := fun a b l₁ l₂ heq =>
      halt_out a b ((isHid, c) :: l₁) l₂ (by simp [heq])
    have htot_eq : ((isHid, c) :: rest).foldr (fun rc acc => rc.2 + acc) 0 =
        c + rest.foldr (fun rc acc => rc.2 + acc) 0 := rfl
    have hstep4_rest : ∀ (x c' : Nat), 1 ≤ c' →
        (∀ i, x ≤ i → i < x + c' → segKindAt (pos + c) i rest = some false) →
        wideRootOut = none →
        ∀ target ∈ cover x c', ∃ s, deriveSeedFromCover ops.ggmLeft ops.ggmRight coverSeeds target = some s := by
      intro x c' hc' hsk hwn target htar
      have hge_posc := (segKindAt_bounds (pos + c) x rest false (hsk x (Nat.le_refl _) (by omega))).1
      apply hstep4 x c' hc' _ hwn target htar
      intro i hi₁ hi₂
      dsimp [segKindAt]
      have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
      simp [hnot, hsk i hi₁ hi₂]
    cases isHid with
    | true =>
      have hcur_hidden : ∀ i, pos ≤ i → i < pos + c → segKindAt pos i ((true, c) :: rest) = some true := by
        intro i hi₁ hi₂; dsimp [segKindAt]; simp [hi₁, hi₂]
      have hright_bnd :
          pos + c = pos + ((true, c) :: rest).foldr (fun rc acc => rc.2 + acc) 0 ∨
          segKindAt pos (pos + c) ((true, c) :: rest) = some false := by
        cases rest with
        | nil => left; simp
        | cons r₂ rest₂ =>
          right
          have hne : true ≠ r₂.1 := halt_out (true, c) r₂ [] rest₂ rfl
          have hr2_f : r₂.1 = false := by cases hr : r₂.1 <;> simp_all
          have hr2_pos : 1 ≤ r₂.2 := hpos_rest r₂ (List.mem_cons_self ..)
          dsimp [segKindAt]
          have h1 : ¬ (pos ≤ pos + c ∧ pos + c < pos + c) := by omega
          have h2 : pos + c ≤ pos + c ∧ pos + c < pos + c + r₂.2 := by omega
          simp [h2, hr2_f]
      rcases mapM_of_forall (lookupRecordedHash recorded) (cover pos c)
          (hstep3 pos c hcur_hidden (Or.inl rfl) hright_bnd hbounds.1 (by rw [htot_eq] at hbounds; omega)) with
        ⟨curH, hcurH_len, hcurH_map, hcurH_get⟩
      have hstep3_rest : ∀ (x c' : Nat),
          (∀ i, x ≤ i → i < x + c' → segKindAt (pos + c) i rest = some true) →
          (x = pos + c ∨ segKindAt (pos + c) (x - 1) rest = some false) →
          (x + c' = pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0 ∨ segKindAt (pos + c) (x + c') rest = some false) →
          start ≤ x → x + c' ≤ start + 2 ^ height →
          ∀ target ∈ cover x c', ∃ h, lookupRecordedHash recorded target = some h := by
        intro x c' hsk hlb hrb hlo_x hhi_x target htar
        by_cases hcz : c' = 0
        · subst hcz; rw [cover.eq_def] at htar; simp at htar
        · have hge_posc := (segKindAt_bounds (pos + c) x rest true (hsk x (Nat.le_refl _) (by omega))).1
          have hlb' : x = pos ∨ segKindAt pos (x - 1) ((true, c) :: rest) = some false := by
            rcases hlb with rfl | hf
            · -- Impossible: `rest` starts with `(false, _)` because `(true, c) :: rest` alternates!
              exfalso
              have hx_true := hsk (pos + c) (Nat.le_refl _) (by omega)
              cases rest with
              | nil => cases hx_true
              | cons r₂ rest₂ =>
                have hne : true ≠ r₂.1 := halt_out (true, c) r₂ [] rest₂ rfl
                have hr2_f : r₂.1 = false := by cases hr : r₂.1 <;> simp_all
                have hr2_pos : 1 ≤ r₂.2 := hpos_rest r₂ (List.mem_cons_self ..)
                dsimp [segKindAt] at hx_true
                have h2 : pos + c ≤ pos + c ∧ pos + c < pos + c + r₂.2 := by omega
                simp [h2, hr2_f] at hx_true
            · right
              have hge_xm1 := (segKindAt_bounds (pos + c) (x - 1) rest false hf).1
              dsimp [segKindAt]
              have hnot : ¬ (pos ≤ x - 1 ∧ x - 1 < pos + c) := by omega
              simp [hnot, hf]
          have hrb' : x + c' = pos + ((true, c) :: rest).foldr (fun rc acc => rc.2 + acc) 0 ∨
              segKindAt pos (x + c') ((true, c) :: rest) = some false := by
            rcases hrb with heq | hf
            · left; rw [htot_eq]; omega
            · right; dsimp [segKindAt]; have hnot : ¬ (pos ≤ x + c' ∧ x + c' < pos + c) := by omega
              simp [hnot, hf]
          apply hstep3 x c' _ hlb' hrb' hlo_x hhi_x target htar
          intro i hi₁ hi₂
          dsimp [segKindAt]
          have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
          simp [hnot, hsk i hi₁ hi₂]
      have hfilt_eq :
          revealedIn.filter (fun tr =>
            decide (pos + c ≤ tr.1 ∧ tr.1 < pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0) &&
            (segKindAt (pos + c) tr.1 rest == some false)) =
          revealedIn.filter (fun tr =>
            decide (pos ≤ tr.1 ∧ tr.1 < pos + ((true, c) :: rest).foldr (fun rc acc => rc.2 + acc) 0) &&
            (segKindAt pos tr.1 ((true, c) :: rest) == some false)) := by
        apply List.filter_congr
        intro tr _
        dsimp [segKindAt]
        by_cases h1 : pos ≤ tr.1 ∧ tr.1 < pos + c
        · have hnot : ¬ (pos + c ≤ tr.1 ∧ tr.1 < pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0) := by omega
          simp [h1, hnot]
        · have hiff : (pos + c ≤ tr.1 ∧ tr.1 < pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0) ↔
              (pos ≤ tr.1 ∧ tr.1 < pos + (c + rest.foldr (fun rc acc => rc.2 + acc) 0)) := by
            constructor <;> intro h <;> omega
          simp only [h1, ↓reduceIte]
          congr 1
          exact decide_eq_decide.mpr hiff
      have hent_rest :
          let revInRest := revealedIn.filter (fun tr =>
            decide (pos + c ≤ tr.1 ∧ tr.1 < pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0) &&
            (segKindAt (pos + c) tr.1 rest == some false))
          entriesOut = revInRest.map (fun tr => tr.2.1) ∧
          ∀ idx, segKindAt (pos + c) idx rest = some false →
            ∃ r salt, (idx, r, salt) ∈ revInRest := by
        refine ⟨by rw [hfilt_eq]; exact hentries_match.1, ?_⟩
        intro idx hsf
        rw [hfilt_eq]
        have hge_posc := (segKindAt_bounds (pos + c) idx rest false hsf).1
        apply hentries_match.2 idx
        dsimp [segKindAt]
        have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by omega
        simp [hnot, hsf]
      rcases ih (pos + c) entriesOut ⟨by omega, by rw [htot_eq] at hbounds; omega⟩
          hstep3_rest hstep4_rest hpos_rest halt_rest hent_rest with
        ⟨tailH, tailS, tailB, hbuild_t, parsedT, hparse_t, hremS, hremH, hremE, hsub_t, hrev_t⟩
      refine ⟨curH ++ tailH, tailS, tailB, ?_, ⟨(cover pos c).zip curH ++ parsedT.blocks,
        parsedT.revealed, parsedT.remSeeds, parsedT.remHashes, parsedT.remEntries⟩, ?_,
        hremS, hremH, hremE, ?_, by rw [hrev_t, hfilt_eq]⟩
      · dsimp [buildSlicedRuns]; rw [hcurH_map, hbuild_t]
      · dsimp [parseRuns]
        have hnot_lt : ¬ ((curH ++ tailH).length < (cover pos c).length) := by
          rw [List.length_append, hcurH_len]; omega
        simp only [hnot_lt, ↓reduceIte]
        have htake : (curH ++ tailH).take (cover pos c).length = curH := by
          rw [← hcurH_len]; exact List.take_left
        have hdrop : (curH ++ tailH).drop (cover pos c).length = tailH := by
          rw [← hcurH_len]; exact List.drop_left
        rw [htake, hdrop, hparse_t]
      · intro bh hbh
        rw [List.mem_append] at hbh
        rcases hbh with hcur | htail_b
        · rcases List.getElem_of_mem hcur with ⟨j, hj, hpair⟩
          simp only [List.getElem_zip] at hpair
          have hj_cov : j < (cover pos c).length := by simp [hcurH_len] at hj; exact hj
          have hlook := hcurH_get j hj_cov
          unfold lookupRecordedHash at hlook
          cases hfind : recorded.find? (fun p => p.1 == (cover pos c)[j]) with
          | none => simp [hfind] at hlook
          | some found =>
            simp only [hfind, Option.some.injEq] at hlook
            have hmem_rec := List.mem_of_find?_eq_some hfind
            have hpred := List.find?_some hfind
            simp only [beq_iff_eq] at hpred
            rw [← hpair, ← hlook, ← hpred]
            rw [hrec_eq] at hmem_rec
            exact feedBlocksTracked_only_subtrees ops.hashNode t hmem_rec
        · exact hsub_t bh htail_b
    | false =>
      have hcur_rev : ∀ i, pos ≤ i → i < pos + c → segKindAt pos i ((false, c) :: rest) = some false := by
        intro i hi₁ hi₂; dsimp [segKindAt]; simp [hi₁, hi₂]
      have hstep3_rest : ∀ (x c' : Nat),
          (∀ i, x ≤ i → i < x + c' → segKindAt (pos + c) i rest = some true) →
          (x = pos + c ∨ segKindAt (pos + c) (x - 1) rest = some false) →
          (x + c' = pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0 ∨ segKindAt (pos + c) (x + c') rest = some false) →
          start ≤ x → x + c' ≤ start + 2 ^ height →
          ∀ target ∈ cover x c', ∃ h, lookupRecordedHash recorded target = some h := by
        intro x c' hsk hlb hrb hlo_x hhi_x target htar
        by_cases hcz : c' = 0
        · subst hcz; rw [cover.eq_def] at htar; simp at htar
        · have hge_posc := (segKindAt_bounds (pos + c) x rest true (hsk x (Nat.le_refl _) (by omega))).1
          have hlb' : x = pos ∨ segKindAt pos (x - 1) ((false, c) :: rest) = some false := by
            right
            rcases hlb with rfl | hf
            · dsimp [segKindAt]
              have h1 : pos ≤ pos + c - 1 ∧ pos + c - 1 < pos + c := by omega
              simp [h1]
            · have hge_xm1 := (segKindAt_bounds (pos + c) (x - 1) rest false hf).1
              dsimp [segKindAt]
              have hnot : ¬ (pos ≤ x - 1 ∧ x - 1 < pos + c) := by omega
              simp [hnot, hf]
          have hrb' : x + c' = pos + ((false, c) :: rest).foldr (fun rc acc => rc.2 + acc) 0 ∨
              segKindAt pos (x + c') ((false, c) :: rest) = some false := by
            rcases hrb with heq | hf
            · left; rw [htot_eq]; omega
            · right; dsimp [segKindAt]; have hnot : ¬ (pos ≤ x + c' ∧ x + c' < pos + c) := by omega
              simp [hnot, hf]
          apply hstep3 x c' _ hlb' hrb' hlo_x hhi_x target htar
          intro i hi₁ hi₂
          dsimp [segKindAt]
          have hnot : ¬ (pos ≤ i ∧ i < pos + c) := by omega
          simp [hnot, hsk i hi₁ hi₂]
      have hcur_seeds_ex : ∃ curS,
          (if wideRootOut.isNone then
            (cover pos c).mapM (deriveSeedFromCover ops.ggmLeft ops.ggmRight coverSeeds)
          else some []) = some curS ∧
          (wideRootOut = none → ∃ hlen : curS.length = (cover pos c).length,
            ∀ i (hi : i < (cover pos c).length),
              deriveSeedFromCover ops.ggmLeft ops.ggmRight coverSeeds (cover pos c)[i] =
                some (curS[i]'(hlen ▸ hi))) := by
        cases hwr : wideRootOut with
        | some sRoot => exact ⟨[], rfl, fun h => by cases h⟩
        | none =>
          rcases mapM_of_forall (deriveSeedFromCover ops.ggmLeft ops.ggmRight coverSeeds)
              (cover pos c) (hstep4 pos c hc hcur_rev hwr) with ⟨curS, hl, hm, hg⟩
          exact ⟨curS, hm, fun _ => ⟨hl, hg⟩⟩
      rcases hcur_seeds_ex with ⟨curS, hcurS_eq, hcurS_props⟩
      let pCur : (Nat × DigestRef × Seed) → Bool := fun tr => decide (pos ≤ tr.1 ∧ tr.1 < pos + c)
      let pRest : (Nat × DigestRef × Seed) → Bool := fun tr =>
        decide (pos + c ≤ tr.1 ∧ tr.1 < pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0) &&
        (segKindAt (pos + c) tr.1 rest == some false)
      have hfilt_or :
          revealedIn.filter (fun tr =>
            decide (pos ≤ tr.1 ∧ tr.1 < pos + ((false, c) :: rest).foldr (fun rc acc => rc.2 + acc) 0) &&
            (segKindAt pos tr.1 ((false, c) :: rest) == some false)) =
          revealedIn.filter (fun tr => pCur tr || pRest tr) := by
        apply List.filter_congr
        intro tr _
        dsimp [pCur, pRest, segKindAt]
        by_cases h1 : pos ≤ tr.1 ∧ tr.1 < pos + c
        · have h1' : pos ≤ tr.1 ∧ tr.1 < pos + (c + rest.foldr (fun rc acc => rc.2 + acc) 0) := by omega
          simp [h1, h1']
        · have hiff : (pos + c ≤ tr.1 ∧ tr.1 < pos + c + rest.foldr (fun rc acc => rc.2 + acc) 0) ↔
              (pos ≤ tr.1 ∧ tr.1 < pos + (c + rest.foldr (fun rc acc => rc.2 + acc) 0)) := by
            constructor <;> intro h <;> omega
          simp only [h1, ↓reduceIte, decide_false, Bool.false_or]
          congr 1
          exact (decide_eq_decide.mpr hiff).symm
      have hsplit : revealedIn.filter (fun tr => pCur tr || pRest tr) =
          revealedIn.filter pCur ++ revealedIn.filter pRest :=
        pairwise_filter_split Prod.fst (pos + c) pCur pRest revealedIn hpw
          (fun x _ hpx => by dsimp [pCur] at hpx; simp at hpx; exact hpx.2)
          (fun x _ hqx => by dsimp [pRest] at hqx; simp at hqx; exact hqx.1.1)
      let revCur := revealedIn.filter pCur
      let revRest := revealedIn.filter pRest
      have hrevCur_fst : revCur.map Prod.fst = (List.range c).map (fun i => pos + i) := by
        apply pairwise_exact_range Prod.fst pos c revCur (hpw.filter pCur)
        · intro a ha
          have hp_a := (List.mem_filter.mp ha).2
          dsimp [pCur] at hp_a; simp at hp_a; exact hp_a
        · intro i hi
          rcases hentries_match.2 (pos + i) (hcur_rev (pos + i) (by omega) (by omega)) with ⟨r, salt, hm⟩
          have hm_in := (List.mem_filter.mp hm).1
          refine ⟨(pos + i, r, salt), List.mem_filter.mpr ⟨hm_in, ?_⟩, rfl⟩
          dsimp [pCur]; simp; omega
      have hrevCur_len : revCur.length = c := by
        have := congrArg List.length hrevCur_fst; simp at this; exact this
      have hent_split : entriesOut = revCur.map (fun tr => tr.2.1) ++ revRest.map (fun tr => tr.2.1) := by
        rw [hentries_match.1, hfilt_or, hsplit, List.map_append]
      have hent_rest :
          entriesOut.drop c = revRest.map (fun tr => tr.2.1) ∧
          ∀ idx, segKindAt (pos + c) idx rest = some false →
            ∃ r salt, (idx, r, salt) ∈ revRest := by
        refine ⟨?_, ?_⟩
        · rw [hent_split, List.drop_append_of_le_length (by simp [hrevCur_len])]
          simp [hrevCur_len]
        · intro idx hsf
          have hge_posc := (segKindAt_bounds (pos + c) idx rest false hsf).1
          have hnot : ¬ (pos ≤ idx ∧ idx < pos + c) := by omega
          rcases hentries_match.2 idx (by dsimp [segKindAt]; simp [hnot, hsf]) with ⟨r, salt, hm⟩
          rw [hfilt_or, hsplit, List.mem_append] at hm
          rcases hm with h1 | h2
          · have hp1 := (List.mem_filter.mp h1).2
            dsimp [pCur] at hp1; simp at hp1; omega
          · exact ⟨r, salt, h2⟩
      rcases ih (pos + c) (entriesOut.drop c) ⟨by omega, by rw [htot_eq] at hbounds; omega⟩
          hstep3_rest hstep4_rest hpos_rest halt_rest hent_rest with
        ⟨tailH, tailS, tailB, hbuild_t, parsedT, hparse_t, hremS, hremH, hremE, hsub_t, hrev_t⟩
      have hobs_res : ∃ bSeeds, ∃ hbLen : bSeeds.length = (cover pos c).length,
          obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRootOut (cover pos c)
            (if wideRootOut.isSome then [] else curS ++ tailS) =
              some (bSeeds, if wideRootOut.isSome then [] else tailS) ∧
          ∀ j (hj : j < (cover pos c).length) (i : Nat),
            i < c → (cover pos c)[j].ContainsIndex (pos + i) →
              ∀ r salt, (pos + i, r, salt) ∈ revealedIn →
                deriveSubseed ops.ggmLeft ops.ggmRight (cover pos c)[j].h (cover pos c)[j].p
                  (bSeeds[j]'(hbLen ▸ hj)) 0 (pos + i) = salt := by
        cases hwr : wideRootOut with
        | some sRoot =>
          let bSeeds := (cover pos c).map (fun b =>
            deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot b.h b.p)
          refine ⟨bSeeds, List.length_map .., rfl, ?_⟩
          intro j hj i hi hcont r salt hrm
          dsimp [bSeeds]
          rw [List.getElem_map]
          have hb_mem : (cover pos c)[j] ∈ cover pos c := List.getElem_mem hj
          rcases (cover_validTiling pos c).mem_bounds hb_mem with ⟨hal_b, hlo_b, hhi_b⟩
          have hsub_pk : Peak.SubsetOf (cover pos c)[j] ⟨height, start⟩ := by
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hlo_b hhi_b ⊢
            have hb1 := hbounds.1
            have hb2 := hbounds.2
            rw [htot_eq] at hb2
            omega
          have hbh_le : (cover pos c)[j].h ≤ height := by
            refine Classical.byContradiction fun hgt => ?_
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : height + 1 ≤ (cover pos c)[j].h)
            rw [Nat.pow_succ] at this
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_pk; omega
          have hsub_leaf : Peak.SubsetOf ⟨0, pos + i⟩ (cover pos c)[j] := by
            dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl, Peak.size] at hcont ⊢; omega
          rw [deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨height, start⟩ (cover pos c)[j]
            ⟨0, pos + i⟩ sRoot hP hal_b (Nat.zero_le _) hbh_le hsub_leaf hsub_pk]
          exact hwide_salt sRoot hwr (pos + i) r salt hrm
        | none =>
          rcases hcurS_props hwr with ⟨hcurS_len, hcurS_get⟩
          refine ⟨curS, hcurS_len, ?_, ?_⟩
          · dsimp [obtainBlockSeeds]
            have hnot : ¬ ((curS ++ tailS).length < (cover pos c).length) := by
              rw [List.length_append, hcurS_len]; omega
            simp only [hnot, ↓reduceIte]
            have ht : (curS ++ tailS).take (cover pos c).length = curS := by
              rw [← hcurS_len]; exact List.take_left
            have hd : (curS ++ tailS).drop (cover pos c).length = tailS := by
              rw [← hcurS_len]; exact List.drop_left
            rw [ht, hd]
          · intro j hj i hi hcont r salt hrm
            have hder := hcurS_get j hj
            dsimp only [deriveSeedFromCover] at hder
            split at hder
            · cases hder
            · next anc sAnc hfind =>
              injection hder with hder_eq
              have hanc_mem := List.mem_of_find?_eq_some hfind
              have hanc_al := hcover_aligned (anc, sAnc) hanc_mem
              have hpred := List.find?_some hfind
              simp only [decide_eq_true_eq] at hpred
              have hb_mem : (cover pos c)[j] ∈ cover pos c := List.getElem_mem hj
              have hal_b := (cover_validTiling pos c).mem_bounds hb_mem |>.1
              have hsub_anc : Peak.SubsetOf (cover pos c)[j] anc := hpred
              have hbh_le : (cover pos c)[j].h ≤ anc.h := by
                refine Classical.byContradiction fun hgt => ?_
                have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : anc.h + 1 ≤ (cover pos c)[j].h)
                rw [Nat.pow_succ] at this
                have hsz := anc.size_pos
                dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_anc hsz; omega
              have hsub_leaf : Peak.SubsetOf ⟨0, pos + i⟩ (cover pos c)[j] := by
                dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl, Peak.size] at hcont ⊢; omega
              have hanc_cont : anc.ContainsIndex (pos + i) := by
                dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl] at hcont hsub_anc ⊢; omega
              rw [← hder_eq, deriveSubseed_trans ops.ggmLeft ops.ggmRight anc (cover pos c)[j]
                ⟨0, pos + i⟩ sAnc hanc_al hal_b (Nat.zero_le _) hbh_le hsub_leaf hsub_anc]
              exact hcover_salt (pos + i) r salt hrm anc sAnc hanc_mem hanc_cont
      rcases hobs_res with ⟨bSeeds, hbSeeds_len, hobs_eq, hbSeeds_salt⟩
      let curEntries := entriesOut.take c
      have hcurE_eq : curEntries = revCur.map (fun tr => tr.2.1) := by
        dsimp [curEntries]; rw [hent_split, List.take_append_of_le_length (by simp [hrevCur_len])]
        rw [List.take_of_length_le (by simp [hrevCur_len])]
      let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)
      have hsalts_len : salts.length = c :=
        expandBlockSeeds_length _ _ pos c (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len
      have hcurRev_eq :
          (unitBlocks pos (curEntries.zip salts)).map (fun x => (x.1.p, x.2.1, x.2.2)) = revCur := by
        apply List.ext_getElem
        · simp [unitBlocks_length, hcurE_eq, hrevCur_len, hsalts_len]
        · intro i hi₁ hi₂
          have hi_c : i < c := by omega
          have hpair_len : (curEntries.zip salts).length = c := by simp [hcurE_eq, hrevCur_len, hsalts_len]
          simp only [List.getElem_map]
          rw [unitBlocks_getElem pos (curEntries.zip salts) i (by omega)]
          simp only [List.getElem_zip]
          have hfst_i : revCur[i].1 = pos + i := by
            have h := congrArg (fun l => l[i]?) hrevCur_fst
            simp [hi₂, hi_c] at h; exact h
          have hmem_in : revCur[i] ∈ revealedIn := (List.mem_filter.mp (List.getElem_mem hi₂)).1
          rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight pos c
            (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len i hi_c with
            ⟨b₀, s₀, hb₀_mem, hcont₀, hget₀⟩
          rcases List.getElem_of_mem hb₀_mem with ⟨j, hj, hpair_j⟩
          simp only [List.getElem_zip, Prod.mk.injEq] at hpair_j
          rcases hpair_j with ⟨hb_j, hs_j⟩
          have hj_cov : j < (cover pos c).length := by simp [hbSeeds_len] at hj; exact hj
          have hsalt_match : salts[i]'(by omega) = revCur[i].2.2 := by
            dsimp [salts]
            rw [hget₀, ← hb_j, ← hs_j]
            have htri : (pos + i, revCur[i].2.1, revCur[i].2.2) ∈ revealedIn := by
              rw [← hfst_i]; exact hmem_in
            exact hbSeeds_salt j hj_cov i hi_c (hb_j ▸ hcont₀) revCur[i].2.1 revCur[i].2.2 htri
          have href_match : curEntries[i]'(by simp [hcurE_eq, hrevCur_len]; exact hi_c) = revCur[i].2.1 := by
            simp [hcurE_eq]
          cases htr : revCur[i] with
          | mk idx' rest' =>
            cases rest' with
            | mk ref' salt' =>
              simp only [htr] at hfst_i href_match hsalt_match
              simp only [Prod.mk.injEq]
              exact ⟨hfst_i.symm, href_match, hsalt_match⟩
      refine ⟨tailH, curS ++ tailS, cover pos c ++ tailB, ?_,
        ⟨unitBlocks pos ((curEntries.zip salts).map (fun rs => ops.hashLeaf (resolve rs.1) rs.2)) ++ parsedT.blocks,
          (unitBlocks pos (curEntries.zip salts)).map (fun x => (x.1.p, x.2.1, x.2.2)) ++ parsedT.revealed,
          parsedT.remSeeds, parsedT.remHashes, parsedT.remEntries⟩, ?_,
        hremS, hremH, hremE, ?_, ?_⟩
      · dsimp [buildSlicedRuns]; rw [hcurS_eq, hbuild_t]
      · dsimp [parseRuns]
        rw [hobs_eq]
        have hnot_lt : ¬ (entriesOut.length < c) := by rw [hent_split]; simp [hrevCur_len]
        simp only [hnot_lt, ↓reduceIte]
        rw [hparse_t]
      · intro bh hbh
        rw [List.mem_append] at hbh
        rcases hbh with hcur | htail_b
        · rcases bh with ⟨b_blk, b_hash⟩
          rw [unitBlocks_mem_iff] at hcur
          rcases hcur with ⟨i, hi, rfl, hval⟩
          have hi_c : i < c := by simp [hcurE_eq, hrevCur_len, hsalts_len] at hi; exact hi
          have hpair_eq : (curEntries.zip salts)[i]'(by simp [hcurE_eq, hrevCur_len, hsalts_len]; exact hi_c) =
              (revCur[i]'(by omega) |>.2) := by
            have hulen : (unitBlocks pos (curEntries.zip salts)).length = c := by
              rw [unitBlocks_length]; simp [hcurE_eq, hrevCur_len, hsalts_len]
            have hget_map := congrArg (fun l => l[i]?) hcurRev_eq
            rw [List.getElem?_eq_getElem (by rw [List.length_map, hulen]; exact hi_c),
                List.getElem?_eq_getElem (by rw [hrevCur_len]; exact hi_c)] at hget_map
            injection hget_map with hval_eq
            rw [List.getElem_map,
                unitBlocks_getElem pos (curEntries.zip salts) i (by simp [hcurE_eq, hrevCur_len, hsalts_len]; exact hi_c)] at hval_eq
            rcases htr : revCur[i]'(by omega) with ⟨idx', ref', salt'⟩
            rw [htr] at hval_eq
            simp only [Prod.mk.injEq] at hval_eq
            rcases hval_eq with ⟨_, h1, h2⟩
            exact Prod.ext h1 h2
          have hfst_i : (revCur[i]'(by omega)).1 = pos + i := by
            have h := congrArg (fun l => l[i]?) hrevCur_fst
            simp [hrevCur_len, hi_c] at h; exact h
          have hmem_in : (pos + i, (revCur[i]'(by omega)).2.1, (revCur[i]'(by omega)).2.2) ∈ revealedIn := by
            rw [← hfst_i]; exact (List.mem_filter.mp (List.getElem_mem (by omega : i < revCur.length))).1
          have hblk_in := hrev_in_blocks (pos + i) _ _ hmem_in
          simp only [List.getElem_map] at hval
          rw [hpair_eq] at hval
          rw [hval]
          exact block_subtree _ hblk_in
        · exact hsub_t bh htail_b
      · rw [hcurRev_eq, hrev_t, hfilt_or, hsplit]

/-- **End-to-End Slicing Completeness Theorem (§8.1):**
    For *any* verified `PeakProof` (whether full, loose, boundary-sliced, or already redacted)
    and *any* predicate `keepIdx` retaining at least one revealed leaf, `sliceProof` ALWAYS
    succeeds in `O(|entries| + |hashes| + height)`, and the resulting sliced proof passes
    `verifyProofDetail` with the **exact same Merkle root** and the exact filtered revealed
    triples! -/
theorem sliceProof_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hv : verifyProofDetail ops domain proof resolve = some (root, revealed))
    (keepIdx : Nat → Bool) (redact : Bool)
    (hnonempty : (revealed.filter (fun tr => keepIdx tr.1)).isEmpty = false) :
    ∃ out revBlocks,
      sliceProof ops proof resolve keepIdx redact = some (out, revBlocks) ∧
      verifyProofDetail ops domain out resolve = some (root, revealed.filter (fun tr => keepIdx tr.1)) := by
  unfold verifyProofDetail at hv
  split at hv; · cases hv
  next hnot_hdr =>
  have hhdr : headerChecksOk ops proof = true := by
    cases hb : headerChecksOk ops proof <;> simp [hb] at hnot_hdr <;> rfl
  rcases headerChecksOk_unpack ops proof hhdr with ⟨hpub_ok, hh_lt, hdvd, hub, hsum⟩
  have hrun_props : !proof.runLengths.isEmpty = true ∧ ∀ c ∈ proof.runLengths, 1 ≤ c := by
    unfold headerChecksOk at hhdr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hhdr
    exact ⟨hhdr.1.1.1.2, hhdr.1.1.2⟩
  dsimp only at hv
  split at hv; · cases hv
  next _ wideRoot initSeeds hopt =>
    let inRuns := expandRuns proof.firstHidden proof.runLengths
    cases hp : parseRuns ops resolve proof.height proof.start wideRoot
        proof.start inRuns initSeeds proof.hashes proof.entries with
    | none =>
      dsimp only [inRuns] at hp
      rw [hp] at hv; cases hv
    | some parsed =>
      dsimp only [inRuns] at hp
      rw [hp] at hv
      dsimp only at hv
      split at hv; · cases hv
      have hvt_in := (parseRuns_validTiling ops resolve proof.height proof.start wideRoot
        proof.start inRuns initSeeds proof.hashes proof.entries parsed hp).1
      have hrev_in_blks := (parseRuns_validTiling ops resolve proof.height proof.start wideRoot
        proof.start inRuns initSeeds proof.hashes proof.entries parsed hp).2
      rw [sumLengths_expandRuns, hsum] at hvt_in
      rcases validTiling_exists_evalTree proof.height proof.start hdvd parsed.blocks hvt_in with ⟨t, ht_eq⟩
      have hfeed_eq : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) =
          [(proof.height, t.root ops.hashNode)] := by
        rw [← ht_eq, (t.tilingEval ops.hashNode).feedBlocks_eq ops.hashNode [] (by intro _ h; cases h)]
        rfl
      simp only [hfeed_eq] at hv
      by_cases hsig_check : (proof.height == proof.height &&
          ops.verify proof.author
            (ops.hashSign domain (t.root ops.hashNode) proof.seqId proof.height proof.start)
            proof.signature) = true
      rotate_left
      · simp only [hsig_check] at hv; cases hv
      simp only [hsig_check, ↓reduceIte] at hv
      injection hv with hpair
      rcases Prod.mk.inj hpair with ⟨hroot_eq, hrev_eq⟩
      subst hroot_eq hrev_eq
      simp only [Bool.and_eq_true, beq_iff_eq] at hsig_check
      have hsig_ok := hsig_check.2
      have hpos_inRuns : ∀ r ∈ inRuns, 1 ≤ r.2 := by
        have hgo : ∀ (b : Bool) (ls : List Nat), (∀ c ∈ ls, 1 ≤ c) → ∀ r ∈ expandRuns b ls, 1 ≤ r.2 := by
          intro b ls hls
          induction ls generalizing b with
          | nil => intro _ h; cases h
          | cons c cs ih =>
            intro r hr; simp only [expandRuns, List.mem_cons] at hr
            rcases hr with rfl | ht
            · exact hls c (List.mem_cons_self ..)
            · exact ih (!b) (fun x hx => hls x (List.mem_cons_of_mem _ hx)) r ht
        exact hgo proof.firstHidden proof.runLengths hrun_props.2
      rcases sliceRunsRaw_of_parseRuns ops resolve proof.height proof.start wideRoot
          keepIdx proof.start inRuns initSeeds proof.hashes proof.entries parsed hpos_inRuns hp with
        ⟨rawSegs, entries', hraw, hseg_tot, hseg_pos, hseg_ne, hent_eq, hblks_in, hfalse_in, hrevk_in⟩
      have hinRuns_ne : inRuns ≠ [] := by
        cases hl : proof.runLengths with
        | nil => rw [hl] at hrun_props; simp at hrun_props
        | cons _ _ => simp [inRuns, hl, expandRuns]
      rcases coalesceSegments_spec rawSegs (hseg_ne hinRuns_ne) hseg_pos with
        ⟨firstHidden', runLengths', hcoal, hrl_ne, hrl_pos, hrl_sum, hkind_eq⟩
      have hent_ne : entries'.isEmpty = false := by
        rw [hent_eq]; cases hf : parsed.revealed.filter (fun tr => keepIdx tr.1) with
        | nil => rw [hf] at hnonempty; simp at hnonempty
        | cons _ _ => rfl
      let outRuns := expandRuns firstHidden' runLengths'
      let wideSeeds' := !redact && proof.wideSeeds
      let wideRootOut : Option Seed := if wideSeeds' then wideRoot else none
      let coverSeeds : List (Peak × Seed) :=
        wideRoot.elim
          (collectProofSeeds ops.ggmLeft ops.ggmRight proof.height proof.start none
            proof.start inRuns initSeeds)
          (fun sRoot => [(⟨proof.height, proof.start⟩, sRoot)])
      have hpw_in := (parseRuns_revealed_pairwise ops resolve proof.height proof.start wideRoot
        proof.start inRuns initSeeds proof.hashes proof.entries parsed hp).1
      have hbnd_in := (parseRuns_revealed_pairwise ops resolve proof.height proof.start wideRoot
        proof.start inRuns initSeeds proof.hashes proof.entries parsed hp).2
      rw [sumLengths_expandRuns, hsum] at hbnd_in
      have hout_tot : outRuns.foldr (fun rc acc => rc.2 + acc) 0 = 2 ^ proof.height := by
        dsimp [outRuns]; rw [sumLengths_expandRuns, hrl_sum, hseg_tot, sumLengths_expandRuns, hsum]
      have hpos_out : ∀ r ∈ outRuns, 1 ≤ r.2 := by
        have hgo : ∀ (b : Bool) (ls : List Nat), (∀ c ∈ ls, 1 ≤ c) → ∀ r ∈ expandRuns b ls, 1 ≤ r.2 := by
          intro b ls hls
          induction ls generalizing b with
          | nil => intro _ h; cases h
          | cons c cs ih =>
            intro r hr; simp only [expandRuns, List.mem_cons] at hr
            rcases hr with rfl | ht
            · exact hls c (List.mem_cons_self ..)
            · exact ih (!b) (fun x hx => hls x (List.mem_cons_of_mem _ hx)) r ht
        exact hgo firstHidden' runLengths' hrl_pos
      have halt_out : ∀ (a b : Bool × Nat) (l₁ l₂ : List (Bool × Nat)),
          outRuns = l₁ ++ a :: b :: l₂ → a.1 ≠ b.1 := by
        have hgo : ∀ (fh : Bool) (ls : List Nat) (a b : Bool × Nat) (l₁ l₂ : List (Bool × Nat)),
            expandRuns fh ls = l₁ ++ a :: b :: l₂ → a.1 ≠ b.1 := by
          intro fh ls
          induction ls generalizing fh with
          | nil => intro _ _ l₁ _ h; cases l₁ <;> simp [expandRuns] at h
          | cons c cs ih =>
            intro a b l₁ l₂ h
            cases l₁ with
            | nil =>
              cases cs with
              | nil => simp [expandRuns] at h
              | cons c₂ cs₂ =>
                simp [expandRuns] at h
                rcases h with ⟨rfl, rfl, _⟩
                cases fh <;> simp
            | cons x l₁' =>
              simp [expandRuns] at h
              exact ih (!fh) a b l₁' l₂ h.2
        exact hgo firstHidden' runLengths'
      have hcover_al : ∀ bs ∈ coverSeeds, bs.1.Aligned := by
        dsimp [coverSeeds]
        cases hwr : wideRoot with
        | some sRoot => intro bs hbs; simp at hbs; rw [hbs]; exact hdvd
        | none =>
          rw [hwr] at hp
          exact (collectProofSeeds_sound ops resolve proof.height proof.start none proof.start
            proof.firstHidden proof.runLengths hrun_props.2 initSeeds proof.hashes proof.entries parsed hp).1
      have hcover_salt : ∀ idx r salt, (idx, r, salt) ∈ parsed.revealed →
          ∀ b s, (b, s) ∈ coverSeeds → b.ContainsIndex idx →
            deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p s 0 idx = salt := by
        dsimp [coverSeeds]
        cases hwr : wideRoot with
        | some sRoot =>
          rw [hwr] at hp
          intro idx r salt hrm b s hbs _
          simp at hbs; rcases hbs with ⟨rfl, rfl⟩
          exact (parseRuns_wideRoot_salt ops resolve proof.height proof.start hdvd s
            proof.start inRuns initSeeds proof.hashes proof.entries parsed
            (Nat.le_refl _) (by rw [sumLengths_expandRuns, hsum]; exact Nat.le_refl _) hp idx r salt hrm).symm
        | none =>
          rw [hwr] at hp
          exact (collectProofSeeds_sound ops resolve proof.height proof.start none proof.start
            proof.firstHidden proof.runLengths hrun_props.2 initSeeds proof.hashes proof.entries parsed hp).2.2
      have hwide_salt : ∀ sRoot, wideRootOut = some sRoot →
          ∀ idx r salt, (idx, r, salt) ∈ parsed.revealed →
            deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sRoot 0 idx = salt := by
        intro sRoot hwr idx r salt hrm
        have hwr_in : wideRoot = some sRoot := by
          dsimp [wideRootOut] at hwr; split at hwr; exact hwr; cases hwr
        rw [hwr_in] at hp
        exact (parseRuns_wideRoot_salt ops resolve proof.height proof.start hdvd sRoot
          proof.start inRuns initSeeds proof.hashes proof.entries parsed
          (Nat.le_refl _) (by rw [sumLengths_expandRuns, hsum]; exact Nat.le_refl _) hp idx r salt hrm).symm
      have hstep3 : ∀ (x c : Nat),
          (∀ i, x ≤ i → i < x + c → segKindAt proof.start i outRuns = some true) →
          (x = proof.start ∨ segKindAt proof.start (x - 1) outRuns = some false) →
          (x + c = proof.start + outRuns.foldr (fun rc acc => rc.2 + acc) 0 ∨
            segKindAt proof.start (x + c) outRuns = some false) →
          proof.start ≤ x → x + c ≤ proof.start + 2 ^ proof.height →
          ∀ target ∈ cover x c, ∃ h, lookupRecordedHash (feedBlocksTracked ops.hashNode [] [] t.blocks).2 target = some h := by
        intro x c _ hlb hrb hlo_x hhi_x target htar
        rw [ht_eq]
        apply step3_lookup_always_succeeds ops.hashNode proof.height proof.start hdvd
          parsed.blocks hvt_in x c ⟨hlo_x, hhi_x⟩ _ target htar
        intro bh hbh hov₁ hov₂
        rcases hblks_in bh hbh with ⟨hh0, _, _, _⟩ | hall_hid
        · dsimp [Peak.endExcl, Peak.size] at hov₂ ⊢; rw [hh0] at hov₂ ⊢; simp at hov₂ ⊢; omega
        · have hbnd_bh := hvt_in.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hbh)
          constructor
          · refine Classical.byContradiction fun hlt => ?_
            rcases hlb with rfl | hxm1
            · omega
            · have hcont : bh.1.ContainsIndex (x - 1) := by
                dsimp [Peak.ContainsIndex]; omega
              have htrue := hall_hid (x - 1) hcont
              rw [hkind_eq proof.start (x - 1)] at hxm1
              rw [htrue] at hxm1; cases hxm1
          · refine Classical.byContradiction fun hgt => ?_
            rcases hrb with heq | hxc
            · rw [hout_tot] at heq; omega
            · have hcont : bh.1.ContainsIndex (x + c) := by
                dsimp [Peak.ContainsIndex]; omega
              have htrue := hall_hid (x + c) hcont
              rw [hkind_eq proof.start (x + c)] at hxc
              rw [htrue] at hxc; cases hxc
      have hstep4 : ∀ (x c : Nat), 1 ≤ c →
          (∀ i, x ≤ i → i < x + c → segKindAt proof.start i outRuns = some false) →
          wideRootOut = none →
          ∀ target ∈ cover x c, ∃ s, deriveSeedFromCover ops.ggmLeft ops.ggmRight coverSeeds target = some s := by
        intro x c hc hsk _ target htar
        have hrev_all : ∀ i, x ≤ i → i < x + c → ∃ r salt, (i, r, salt) ∈ parsed.revealed := by
          intro i hi₁ hi₂
          have hsf := hsk i hi₁ hi₂
          rw [hkind_eq proof.start i] at hsf
          rcases hfalse_in i hsf with ⟨r, salt, hrm, _⟩
          exact ⟨r, salt, hrm⟩
        dsimp [coverSeeds]
        cases hwr : wideRoot with
        | some sRoot =>
          have hlo_x := (segKindAt_bounds proof.start x outRuns false (hsk x (Nat.le_refl _) (by omega))).1
          have hhi_x : x + c ≤ proof.start + 2 ^ proof.height := by
            have := (segKindAt_bounds proof.start (x + c - 1) outRuns false (hsk (x + c - 1) (by omega) (by omega))).2
            have htot_seg : segTotal outRuns = 2 ^ proof.height := by
              have hst : ∀ (rs : List (Bool × Nat)), segTotal rs = rs.foldr (fun rc acc => rc.2 + acc) 0 := by
                intro rs; induction rs with | nil => rfl | cons _ _ ihr => simp [segTotal, ihr]
              rw [hst, hout_tot]
            omega
          have hcov_pk : cover proof.start (2 ^ proof.height) = [⟨proof.height, proof.start⟩] :=
            cover_aligned_block ⟨proof.height, proof.start⟩ hdvd
          exact deriveSeedFromCover_always_succeeds ops.ggmLeft ops.ggmRight
            [(⟨proof.height, proof.start⟩, sRoot)] proof.start (2 ^ proof.height) x c
            hlo_x hhi_x (by rw [hcov_pk]; intro b hb; simp at hb; subst hb; exact ⟨sRoot, List.mem_singleton.mpr rfl⟩)
            target htar
        | none =>
          rw [hwr] at hp
          rcases (collectProofSeeds_sound ops resolve proof.height proof.start none proof.start
            proof.firstHidden proof.runLengths hrun_props.2 initSeeds proof.hashes proof.entries parsed hp).2.1
            x c hc hrev_all with ⟨xIn, cIn, hsub_in, hcov_in⟩
          exact deriveSeedFromCover_always_succeeds ops.ggmLeft ops.ggmRight _ xIn cIn x c
            hsub_in.1 hsub_in.2 hcov_in target htar
      have hfilt_keep :
          parsed.revealed.filter (fun tr =>
            decide (proof.start ≤ tr.1 ∧ tr.1 < proof.start + outRuns.foldr (fun rc acc => rc.2 + acc) 0) &&
            (segKindAt proof.start tr.1 outRuns == some false)) =
          parsed.revealed.filter (fun tr => keepIdx tr.1) := by
        apply List.filter_congr
        intro tr htr
        have hb := hbnd_in tr htr
        rw [hout_tot]
        have h1 : decide (proof.start ≤ tr.1 ∧ tr.1 < proof.start + 2 ^ proof.height) = true :=
          decide_eq_true hb
        have h2 : segKindAt proof.start tr.1 outRuns = some (!keepIdx tr.1) := by
          rw [hkind_eq proof.start tr.1]
          exact hrevk_in tr.1 tr.2.1 tr.2.2 htr
        rw [h1, h2]
        cases keepIdx tr.1 <;> rfl
      have hentries_match :
          let revInRange := parsed.revealed.filter (fun tr =>
            decide (proof.start ≤ tr.1 ∧ tr.1 < proof.start + outRuns.foldr (fun rc acc => rc.2 + acc) 0) &&
            (segKindAt proof.start tr.1 outRuns == some false))
          entries' = revInRange.map (fun tr => tr.2.1) ∧
          ∀ idx, segKindAt proof.start idx outRuns = some false →
            ∃ r salt, (idx, r, salt) ∈ revInRange := by
        refine ⟨by rw [hfilt_keep, hent_eq], ?_⟩
        intro idx hsf
        rw [hfilt_keep]
        rw [hkind_eq proof.start idx] at hsf
        rcases hfalse_in idx hsf with ⟨r, salt, hrm, hkeep⟩
        exact ⟨r, salt, List.mem_filter.mpr ⟨hrm, hkeep⟩⟩
      have hwide_isNone : wideRootOut.isNone = !wideSeeds' := by
        dsimp [wideRootOut, wideSeeds']
        cases redact
        · by_cases hws : proof.wideSeeds = true
          · simp only [hws, ↓reduceIte] at hopt ⊢
            cases hsd : proof.seeds with
            | nil => rw [hsd] at hopt; cases hopt
            | cons s0 ts =>
              cases ts with
              | cons _ _ => rw [hsd] at hopt; cases hopt
              | nil =>
                rw [hsd] at hopt; injection hopt with hp_eq
                rcases Prod.mk.inj hp_eq with ⟨rfl, _⟩; rfl
          · have hwsf : proof.wideSeeds = false := by cases hb : proof.wideSeeds <;> simp_all
            simp [hwsf]
        · simp
      rcases buildSlicedRuns_and_parseRuns ops resolve proof.height proof.start hdvd t
          (feedBlocksTracked ops.hashNode [] [] t.blocks).2 rfl
          parsed.revealed hpw_in (fun idx r salt hrm => ht_eq ▸ hrev_in_blks idx r salt hrm)
          wideRootOut coverSeeds hcover_al hcover_salt hwide_salt
          outRuns proof.start entries' ⟨Nat.le_refl _, by rw [hout_tot]; exact Nat.le_refl _⟩
          hstep3 hstep4 hpos_out halt_out hentries_match with
        ⟨hashes', subSeeds, revBlks, hbuild, parsedOut, hparseOut, hremS, hremH, hremE, hsub_out, hrev_out⟩
      let seeds' := if wideSeeds' then proof.seeds else subSeeds
      let out : PeakProof PubKey SeqId Seed Hash DigestRef Sig := {
        author      := proof.author
        seqId       := proof.seqId
        height      := proof.height
        start       := proof.start
        firstHidden := firstHidden'
        runLengths  := runLengths'
        wideSeeds   := wideSeeds'
        seeds       := seeds'
        hashes      := hashes'
        entries     := entries'
        signature   := proof.signature
      }
      refine ⟨out, revBlks, ?_, ?_⟩
      · unfold sliceProof
        dsimp only
        have hopt_slice : (if proof.wideSeeds then
            match proof.seeds with | [sRoot] => some (some sRoot, ([] : List Seed)) | _ => none
          else some (none, proof.seeds)) = some (wideRoot, initSeeds) := by
          by_cases hws : proof.wideSeeds = true
          · simp only [hws, ↓reduceIte] at hopt ⊢
            cases hsd : proof.seeds with
            | nil => rw [hsd] at hopt; cases hopt
            | cons s0 ts =>
              cases ts with
              | cons _ _ => rw [hsd] at hopt; cases hopt
              | nil => rw [hsd] at hopt; exact hopt
          · have hwsf : proof.wideSeeds = false := by cases hb : proof.wideSeeds <;> simp_all
            simp only [hwsf, Bool.false_eq_true, ↓reduceIte] at hopt ⊢
            exact hopt
        split
        · next hnone => rw [hopt_slice] at hnone; cases hnone
        · next _ wr' is' hsome =>
          rw [hopt_slice] at hsome
          injection hsome with hpair_wi
          rcases Prod.mk.inj hpair_wi with ⟨rfl, rfl⟩
          rw [hp]; dsimp only
          rw [← ht_eq, hraw]; dsimp only
          rw [hent_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hcoal]; dsimp only
          dsimp only [outRuns, wideSeeds', coverSeeds] at hbuild hwide_isNone ⊢
          rw [← hwide_isNone]
          cases wideRoot <;> (dsimp only [Option.elim] at hbuild; rw [hbuild])
      · unfold verifyProofDetail
        have hhdr_out : headerChecksOk ops out = true := by
          unfold headerChecksOk
          have hmod : proof.start % (2 ^ proof.height) = 0 := Nat.mod_eq_zero_of_dvd hdvd
          have hub' : proof.start + 2 ^ proof.height < maxLeafBound := by rw [maxLeafBound_eq]; exact hub
          have hne_rl : (!runLengths'.isEmpty) = true := by cases runLengths' <;> simp at hrl_ne ⊢
          have hall_rl : runLengths'.all (fun c => decide (1 ≤ c)) = true :=
            List.all_eq_true.mpr (fun c hc => decide_eq_true (hrl_pos c hc))
          have hsum_rl : sumLengths runLengths' = 2 ^ proof.height := by
            rw [hrl_sum, hseg_tot, sumLengths_expandRuns, hsum]
          dsimp only [out]
          simp only [hpub_ok, hh_lt, decide_true, hmod, beq_self_eq_true, hub', hne_rl, hall_rl,
            hsum_rl, hent_ne, Bool.not_false, Bool.and_self]
        rw [hhdr_out]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · next _ hnone =>
          exfalso
          dsimp only [out, seeds', wideSeeds'] at hnone
          cases redact
          · by_cases hws : proof.wideSeeds = true
            · simp only [hws, ↓reduceIte] at hopt hnone
              cases hsd : proof.seeds with
              | nil => rw [hsd] at hopt; cases hopt
              | cons s0 ts =>
                cases ts with
                | cons _ _ => rw [hsd] at hopt; cases hopt
                | nil => rw [hsd] at hnone; cases hnone
            · have hwsf : proof.wideSeeds = false := by cases hb : proof.wideSeeds <;> simp_all
              simp [hwsf] at hnone
          · simp at hnone
        · next _ wro' iso' hsome =>
          have hpair_wo : wro' = wideRootOut ∧ iso' = (if wideRootOut.isSome then [] else subSeeds) := by
            dsimp only [out, seeds', wideRootOut, wideSeeds'] at hsome ⊢
            cases redact
            · by_cases hws : proof.wideSeeds = true
              · simp only [hws, ↓reduceIte] at hopt hsome ⊢
                cases hsd : proof.seeds with
                | nil => rw [hsd] at hopt; cases hopt
                | cons s0 ts =>
                  cases ts with
                  | cons _ _ => rw [hsd] at hopt; cases hopt
                  | nil =>
                    rw [hsd] at hopt hsome
                    injection hopt with hp1; rcases Prod.mk.inj hp1 with ⟨rfl, _⟩
                    injection hsome with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                    exact ⟨rfl, rfl⟩
              · have hwsf : proof.wideSeeds = false := by cases hb : proof.wideSeeds <;> simp_all
                simp only [hwsf, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hsome ⊢
                injection hsome with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
                exact ⟨rfl, rfl⟩
            · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
              injection hsome with hp2; rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl⟩
          rcases hpair_wo with ⟨rfl, rfl⟩
          dsimp only [out]
          rw [hparseOut]
          simp only [hremS, hremH, hremE, List.isEmpty_nil, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte]
          have hvt_out := (parseRuns_validTiling ops resolve proof.height proof.start wideRootOut
            proof.start outRuns (if wideRootOut.isSome then [] else subSeeds) hashes' entries'
            parsedOut hparseOut).1
          rw [hout_tot] at hvt_out
          have hev_out := tilingEval_of_subtrees ops.hashNode t hdvd hvt_out hsub_out
          rw [hev_out.feedBlocks_eq ops.hashNode [] (by intro _ h; cases h)]
          dsimp [pushAndMerge]
          simp only [beq_self_eq_true, Bool.true_and, hsig_ok, ↓reduceIte, hrev_out, hfilt_keep]

end TwinPeaks

