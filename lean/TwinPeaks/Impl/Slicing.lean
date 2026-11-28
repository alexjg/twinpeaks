/-
  Keyless slicing of log proofs.

  Slicing never re-derives seeds or looks up interior hashes. A hidden run is
  forwarded unchanged; each revealed leaf becomes a run of its own, revealed
  (its salt as a one-leaf seed) when kept and hidden (its leaf hash) when
  excluded. The sliced opening therefore parses to exactly the same blocks as
  the input, so it has the same peak root, and slicing costs
  `O(|entries| + |hashes|)`, never `O(2^height)`.

  At the log level, leading peaks with nothing kept fold into `left`, later
  peaks with nothing kept shrink to a single hash, and the signature is kept.
-/
import TwinPeaks.Impl.Proof

namespace TwinPeaks

/-- Output of slicing a list of runs. -/
structure SliceOut (Seed Hash DigestRef : Type) where
  runs    : List (Bool × Nat)
  seeds   : List Seed
  hashes  : List Hash
  entries : List DigestRef

/-- Slice runs starting at position `pos`, keeping revealed entries that satisfy `keep`. -/
def sliceRuns {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool) (pos : Nat) :
    List (Bool × Nat) → List Seed → List Hash → List DigestRef →
      Option (SliceOut Seed Hash DigestRef)
  | [], _, _, _ => some ⟨[], [], [], []⟩
  | (true, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    if hashes.length < bs.length then none
    else
      match sliceRuns ops resolve keep (pos + c) rest seeds (hashes.drop bs.length) entries with
      | none => none
      | some t =>
        some ⟨(true, c) :: t.runs, t.seeds, hashes.take bs.length ++ t.hashes, t.entries⟩
  | (false, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    if seeds.length < bs.length then none
    else if entries.length < c then none
    else
      let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight (bs.zip (seeds.take bs.length))
      let pairs := (entries.take c).zip salts
      match sliceRuns ops resolve keep (pos + c) rest (seeds.drop bs.length) hashes
          (entries.drop c) with
      | none => none
      | some t =>
        some ⟨pairs.map (fun rs => (!keep rs.1, 1)) ++ t.runs,
          (pairs.filter (fun rs => keep rs.1)).map Prod.snd ++ t.seeds,
          (pairs.filter (fun rs => !keep rs.1)).map
            (fun rs => ops.hashLeaf (resolve rs.1) rs.2) ++ t.hashes,
          (pairs.filter (fun rs => keep rs.1)).map Prod.fst ++ t.entries⟩

/-- Slice one peak opening. -/
def sliceOpening {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool) (pk : Peak)
    (o : PeakOpening Seed Hash DigestRef) : Option (PeakOpening Seed Hash DigestRef) :=
  match sliceRuns ops resolve keep pk.p o.runs o.seeds o.hashes o.entries with
  | none => none
  | some t => some ⟨t.runs, t.seeds, t.hashes, t.entries⟩

/-- An opening that hides the whole peak behind its root. -/
def hiddenOpening {Seed Hash DigestRef : Type} (pk : Peak) (root : Hash) :
    PeakOpening Seed Hash DigestRef :=
  ⟨[(true, 2 ^ pk.h)], [], [root], []⟩

/-- Slice every opening against its peak, keeping each peak, its root, the
    sliced opening, and whether anything in it was kept. -/
def sliceOpenings {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool) :
    List Peak → List (PeakOpening Seed Hash DigestRef) →
      Option (List (Peak × Hash × PeakOpening Seed Hash DigestRef × Bool))
  | [], [] => some []
  | pk :: pks, o :: os =>
    match verifyOpening ops resolve pk o, sliceOpening ops resolve keep pk o,
        sliceOpenings ops resolve keep pks os with
    | some (root, rev), some o', some rest =>
      some ((pk, root, o', rev.any (fun t => keep t.2.1)) :: rest)
    | _, _, _ => none
  | _, _ => none

/-- The opening a sliced peak contributes: the sliced opening when something
    in it was kept, otherwise the peak hidden behind its root. -/
def chooseOpening {Seed Hash DigestRef : Type}
    (x : Peak × Hash × PeakOpening Seed Hash DigestRef × Bool) : PeakOpening Seed Hash DigestRef :=
  if x.2.2.2 then x.2.2.1 else hiddenOpening x.1 x.2.1

/-- Keyless slicing of a log proof to the revealed entries satisfying `keep`.
    Returns `none` when nothing is kept. `redact` marks the result redacted. -/
def sliceLog {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool) (redact : Bool)
    (proof : LogProof PubKey Seed Hash DigestRef Sig) :
    Option (LogProof PubKey Seed Hash DigestRef Sig) :=
  let pks := peaks proof.n
  let j := pks.length - proof.openings.length
  match sliceOpenings ops resolve keep (pks.drop j) proof.openings with
  | none => none
  | some outs =>
    if !outs.any (fun x => x.2.2.2) then none
    else
      let lead := outs.takeWhile (fun x => !x.2.2.2)
      let rest := outs.dropWhile (fun x => !x.2.2.2)
      some {
        proof with
        left := if lead.isEmpty then proof.left
          else bagFrom ops.hashBag proof.left (lead.map (fun x => x.2.1))
        openings := rest.map chooseOpening
        redacted := proof.redacted || redact
      }

/-! ### Slicing preserves the parse -/

theorem runsLen_append (r₁ r₂ : List (Bool × Nat)) :
    runsLen (r₁ ++ r₂) = runsLen r₁ + runsLen r₂ := by
  induction r₁ with
  | nil => simp [runsLen]
  | cons x xs ih => simp only [runsLen, List.cons_append, List.foldr_cons] at ih ⊢; omega

theorem runsLen_map_one {α : Type} (xs : List α) (f : α → Bool) :
    runsLen (xs.map (fun x => (f x, 1))) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [runsLen, List.map_cons, List.foldr_cons, List.length_cons] at ih ⊢; omega

/-- Parsing concatenated runs parses the first part, then continues from its
    position and leftovers. -/
theorem parseRuns_append {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pos : Nat) (r₁ r₂ : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (p₁ : ParseResult Hash DigestRef Seed)
    (h₁ : parseRuns ops resolve pos r₁ seeds hashes entries = some p₁) :
    parseRuns ops resolve pos (r₁ ++ r₂) seeds hashes entries =
      (parseRuns ops resolve (pos + runsLen r₁) r₂ p₁.remSeeds p₁.remHashes p₁.remEntries).map
        (fun p₂ => { p₂ with blocks := p₁.blocks ++ p₂.blocks,
                             revealed := p₁.revealed ++ p₂.revealed }) := by
  induction r₁ generalizing pos seeds hashes entries p₁ with
  | nil =>
    simp only [parseRuns, Option.some.injEq] at h₁
    subst h₁
    simp only [List.nil_append, runsLen, List.foldr_nil, Nat.add_zero]
    cases parseRuns ops resolve pos r₂ seeds hashes entries <;> simp
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    have hpos : pos + runsLen ((isHid, c) :: rest) = pos + c + runsLen rest := by
      simp only [runsLen, List.foldr_cons]; omega
    rw [hpos]
    cases isHid with
    | true =>
      simp only [List.cons_append, parseRuns] at h₁ ⊢
      split at h₁
      · cases h₁
      next hlen =>
      simp only [hlen, ↓reduceIte]
      cases ht : parseRuns ops resolve (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [ht] at h₁
      | some tail =>
        simp only [ht, Option.some.injEq] at h₁
        subst h₁
        rw [ih (pos + c) _ _ _ tail ht]
        cases parseRuns ops resolve (pos + c + runsLen rest) r₂ tail.remSeeds tail.remHashes
          tail.remEntries <;> simp [List.append_assoc]
    | false =>
      simp only [List.cons_append, parseRuns] at h₁ ⊢
      split at h₁
      · cases h₁
      next hseeds =>
      split at h₁
      · cases h₁
      next hent =>
      simp only [hseeds, hent, ↓reduceIte]
      cases ht : parseRuns ops resolve (pos + c) rest (seeds.drop (cover pos c).length) hashes
          (entries.drop c) with
      | none => simp [ht] at h₁
      | some tail =>
        simp only [ht, Option.some.injEq] at h₁
        subst h₁
        rw [ih (pos + c) _ _ _ tail ht]
        cases parseRuns ops resolve (pos + c + runsLen rest) r₂ tail.remSeeds tail.remHashes
          tail.remEntries <;> simp [List.append_assoc]

theorem parseRuns_pairs {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool)
    (q : Nat) (pairs : List (DigestRef × Seed))
    (S : List Seed) (H : List Hash) (E : List DigestRef) :
    parseRuns ops resolve q (pairs.map (fun rs => (!keep rs.1, 1)))
      ((pairs.filter (fun rs => keep rs.1)).map Prod.snd ++ S)
      ((pairs.filter (fun rs => !keep rs.1)).map (fun rs => ops.hashLeaf (resolve rs.1) rs.2) ++ H)
      ((pairs.filter (fun rs => keep rs.1)).map Prod.fst ++ E) =
    some { blocks := unitBlocks q (pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2))
           revealed := ((unitBlocks q pairs).map (fun x => (x.1.p, x.2.1, x.2.2))).filter
             (fun t => keep t.2.1)
           remSeeds := S, remHashes := H, remEntries := E } := by
  induction pairs generalizing q with
  | nil => simp [parseRuns, unitBlocks]
  | cons rs pairs ih =>
    cases hk : keep rs.1 <;>
      simp [hk, parseRuns, cover_one, expandBlockSeeds, streamBlockSalts, unitBlocks, ih]

theorem sliceRuns_parse {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve pos runs seeds hashes entries = some parsed)
    (S : List Seed) (H : List Hash) (E : List DigestRef) :
    ∃ out, sliceRuns ops resolve keep pos runs seeds hashes entries = some out ∧
      runsLen out.runs = runsLen runs ∧
      parseRuns ops resolve pos out.runs (out.seeds ++ S) (out.hashes ++ H) (out.entries ++ E) =
        some { blocks := parsed.blocks
               revealed := parsed.revealed.filter (fun t => keep t.2.1)
               remSeeds := S, remHashes := H, remEntries := E } := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    simp only [parseRuns, Option.some.injEq] at hp
    subst hp
    exact ⟨⟨[], [], [], []⟩, rfl, rfl, by simp [parseRuns]⟩
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      next hlen =>
      cases ht : parseRuns ops resolve (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ _ _ tail ht with ⟨t, hs, hlen_t, hpt⟩
        refine ⟨⟨(true, c) :: t.runs, t.seeds, hashes.take (cover pos c).length ++ t.hashes,
          t.entries⟩, ?_, ?_, ?_⟩
        · simp [sliceRuns, hlen, hs]
        · simp only [runsLen, List.foldr_cons] at hlen_t ⊢; omega
        · have htake : (hashes.take (cover pos c).length).length = (cover pos c).length := by
            rw [List.length_take]; omega
          simp only [parseRuns, List.append_assoc, List.length_append, htake]
          simp [List.drop_left' htake, List.take_left' htake, hpt]
    | false =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      next hseeds =>
      split at hp
      · cases hp
      next hent =>
      cases ht : parseRuns ops resolve (pos + c) rest (seeds.drop (cover pos c).length) hashes
          (entries.drop c) with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ _ _ tail ht with ⟨t, hs, hlen_t, hpt⟩
        let pairs := (entries.take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight
          ((cover pos c).zip (seeds.take (cover pos c).length)))
        have hbs : (seeds.take (cover pos c).length).length = (cover pos c).length := by
          rw [List.length_take]; omega
        have hpairs : pairs.length = c := by
          simp only [pairs, List.length_zip, List.length_take,
            expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) _
              (cover_validTiling pos c) hbs]
          omega
        refine ⟨⟨pairs.map (fun rs => (!keep rs.1, 1)) ++ t.runs,
          (pairs.filter (fun rs => keep rs.1)).map Prod.snd ++ t.seeds,
          (pairs.filter (fun rs => !keep rs.1)).map
            (fun rs => ops.hashLeaf (resolve rs.1) rs.2) ++ t.hashes,
          (pairs.filter (fun rs => keep rs.1)).map Prod.fst ++ t.entries⟩, ?_, ?_, ?_⟩
        · simp [sliceRuns, hseeds, hent, hs, pairs]
        · rw [runsLen_append, runsLen_map_one, hpairs, hlen_t]
          simp only [runsLen, List.foldr_cons]
        · have hunits := parseRuns_pairs ops resolve keep pos pairs
            (t.seeds ++ S) (t.hashes ++ H) (t.entries ++ E)
          simp only [List.append_assoc]
          rw [parseRuns_append ops resolve pos _ _ _ _ _ _ hunits, runsLen_map_one, hpairs, hpt]
          simp [List.filter_append, pairs]

theorem sliceOpening_verifies {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool)
    (pk : Peak) (o : PeakOpening Seed Hash DigestRef)
    (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyOpening ops resolve pk o = some (root, rev)) :
    ∃ o', sliceOpening ops resolve keep pk o = some o' ∧
      verifyOpening ops resolve pk o' = some (root, rev.filter (fun t => keep t.2.1)) := by
  unfold verifyOpening at hv
  split at hv
  · cases hv
  next hlen =>
  cases hp : parseRuns ops resolve pk.p o.runs o.seeds o.hashes o.entries with
  | none => simp [hp] at hv
  | some parsed =>
    simp only [hp] at hv
    split at hv
    · cases hv
    rcases sliceRuns_parse ops resolve keep pk.p o.runs o.seeds o.hashes o.entries parsed hp
      [] [] [] with ⟨t, hs, hlen_t, hpt⟩
    simp only [List.append_nil] at hpt
    refine ⟨⟨t.runs, t.seeds, t.hashes, t.entries⟩, by simp [sliceOpening, hs], ?_⟩
    unfold verifyOpening
    simp only [hlen_t, hlen, ↓reduceIte, hpt, List.isEmpty_nil, Bool.not_true, Bool.or_self,
      Bool.false_eq_true]
    split at hv
    · split at hv
      · next htop =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        simp [htop]
      · cases hv
    · cases hv

theorem hiddenOpening_verifies {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pk : Peak) (hal : pk.Aligned) (root : Hash) :
    verifyOpening ops resolve pk (hiddenOpening (Seed := Seed) (DigestRef := DigestRef) pk root) =
      some (root, []) := by
  have hcov : cover pk.p (2 ^ pk.h) = [pk] := cover_aligned_block pk hal
  simp [verifyOpening, hiddenOpening, runsLen, parseRuns, hcov, feedBlocks, pushAndMerge]

theorem mem_takeWhile_imp {α : Type} (p : α → Bool) (l : List α) (x : α)
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.takeWhile_cons] at h
    split at h
    · next hy =>
      rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact ih h
    · cases h

theorem verifyOpenings_append {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (a b : List Peak) (oa ob : List (PeakOpening Seed Hash DigestRef))
    (hlen : a.length = oa.length) (R : List Hash) (V : List (Nat × DigestRef × Seed))
    (hv : verifyOpenings ops resolve (a ++ b) (oa ++ ob) = some (R, V)) :
    ∃ Ra Va Rb Vb, verifyOpenings ops resolve a oa = some (Ra, Va) ∧
      verifyOpenings ops resolve b ob = some (Rb, Vb) ∧ R = Ra ++ Rb ∧ V = Va ++ Vb := by
  induction a generalizing oa R V with
  | nil =>
    cases oa with
    | nil => exact ⟨[], [], R, V, rfl, hv, rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons pk a ih =>
    cases oa with
    | nil => simp at hlen
    | cons o oa =>
      simp only [List.cons_append, verifyOpenings] at hv
      cases h₁ : verifyOpening ops resolve pk o with
      | none => simp [h₁] at hv
      | some x =>
        cases h₂ : verifyOpenings ops resolve (a ++ b) (oa ++ ob) with
        | none => simp [h₁, h₂] at hv
        | some y =>
          rcases x with ⟨r, rv⟩
          rcases y with ⟨rs, rvs⟩
          simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          rcases ih oa (by simpa using hlen) rs rvs h₂ with ⟨Ra, Va, Rb, Vb, hA, hB, rfl, rfl⟩
          exact ⟨r :: Ra, rv ++ Va, Rb, Vb, by simp [verifyOpenings, h₁, hA], hB, rfl,
            by simp⟩

theorem bagFrom_append {Hash : Type} (hashBag : Hash → Hash → Hash)
    (left : Option Hash) (xs ys : List Hash) (hxs : xs ≠ []) :
    bagFrom hashBag (bagFrom hashBag left xs) ys = bagFrom hashBag left (xs ++ ys) := by
  cases left <;> cases xs <;> simp_all [bagFrom, List.foldl_append]

theorem bagFrom_isSome {Hash : Type} (hashBag : Hash → Hash → Hash)
    (left : Option Hash) (xs : List Hash) (hxs : xs ≠ []) :
    (bagFrom hashBag left xs).isSome = true := by
  cases left <;> cases xs <;> simp_all [bagFrom]

/-- Slicing the openings of a verified proof succeeds; the chosen openings
    verify to the same roots and reveal exactly the kept entries. -/
theorem sliceOpenings_spec {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool)
    (pks : List Peak) (hal : ∀ pk ∈ pks, pk.Aligned)
    (os : List (PeakOpening Seed Hash DigestRef))
    (roots : List Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyOpenings ops resolve pks os = some (roots, rev)) :
    ∃ outs, sliceOpenings ops resolve keep pks os = some outs ∧
      outs.map (fun x => x.1) = pks ∧ outs.map (fun x => x.2.1) = roots ∧
      rev.any (fun t => keep t.2.1) = outs.any (fun x => x.2.2.2) ∧
      verifyOpenings ops resolve pks (outs.map chooseOpening) =
        some (roots, rev.filter (fun t => keep t.2.1)) := by
  induction pks generalizing os roots rev with
  | nil =>
    cases os with
    | nil =>
      simp only [verifyOpenings, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨[], rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp [verifyOpenings] at hv
  | cons pk pks ih =>
    cases os with
    | nil => simp [verifyOpenings] at hv
    | cons o os =>
      simp only [verifyOpenings] at hv
      cases h₁ : verifyOpening ops resolve pk o with
      | none => simp [h₁] at hv
      | some x =>
        cases h₂ : verifyOpenings ops resolve pks os with
        | none => simp [h₁, h₂] at hv
        | some y =>
          rcases x with ⟨r, rv⟩
          rcases y with ⟨rs, rvs⟩
          simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          rcases sliceOpening_verifies ops resolve keep pk o r rv h₁ with ⟨o', hso, hvo'⟩
          rcases ih (fun q hq => hal q (List.mem_cons_of_mem _ hq)) os rs rvs h₂ with
            ⟨outs, hsos, hpk, hrt, hany, hch⟩
          refine ⟨(pk, r, o', rv.any (fun t => keep t.2.1)) :: outs, ?_, ?_, ?_, ?_, ?_⟩
          · simp [sliceOpenings, h₁, hso, hsos]
          · simp [hpk]
          · simp [hrt]
          · simp [List.any_append, hany]
          · cases hk : rv.any (fun t => keep t.2.1) with
            | true =>
              simp [verifyOpenings, chooseOpening, hvo', hch, List.filter_append]
            | false =>
              have hnil : rv.filter (fun t => keep t.2.1) = [] := by
                rw [List.filter_eq_nil_iff]
                intro t ht hkt
                have := List.any_eq_false.mp hk t ht
                exact this hkt
              simp [verifyOpenings, chooseOpening,
                hiddenOpening_verifies ops resolve pk (hal pk (List.mem_cons_self ..)) r, hch,
                List.filter_append, hnil]

/-- Peaks with nothing kept, hidden behind their roots, reveal nothing. -/
theorem verifyOpenings_hidden {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (xs : List (Peak × Hash × PeakOpening Seed Hash DigestRef × Bool))
    (hal : ∀ x ∈ xs, x.1.Aligned) (hnk : ∀ x ∈ xs, x.2.2.2 = false) :
    verifyOpenings ops resolve (xs.map (fun x => x.1)) (xs.map chooseOpening) =
      some (xs.map (fun x => x.2.1), []) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := hnk x (List.mem_cons_self ..)
    have ht := ih (fun y hy => hal y (List.mem_cons_of_mem _ hy))
      (fun y hy => hnk y (List.mem_cons_of_mem _ hy))
    simp [verifyOpenings, chooseOpening, hx,
      hiddenOpening_verifies ops resolve x.1 (hal x (List.mem_cons_self ..)), ht]

/-- **Slicing Completeness:** slicing a verified log proof to a predicate that
    keeps at least one revealed entry succeeds, and the sliced proof verifies
    with the same root and exactly the kept revealed entries. -/
theorem sliceLog_verifies {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (resolve : DigestRef → Digest) (keep : DigestRef → Bool) (redact : Bool)
    (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev))
    (hkept : rev.any (fun t => keep t.2.1) = true) :
    ∃ out, sliceLog ops resolve keep redact proof = some out ∧
      out.redacted = (proof.redacted || redact) ∧
      verifyLogDetail ops domain out resolve = some (root, rev.filter (fun t => keep t.2.1)) := by
  unfold verifyLogDetail at hv
  split at hv
  · cases hv
  next hhdr =>
  dsimp only at hv
  split at hv
  · cases hv
  next hk =>
  split at hv
  · cases hv
  next hleft =>
  cases hops : verifyOpenings ops resolve ((peaks proof.n).drop
      ((peaks proof.n).length - proof.openings.length)) proof.openings with
  | none => simp [hops] at hv
  | some pair =>
  rcases pair with ⟨roots, rev'⟩
  simp only [hops] at hv
  split at hv
  · cases hv
  next hne =>
  cases hbag : bagFrom ops.hashBag proof.left roots with
  | none => simp [hbag] at hv
  | some bagRoot =>
  simp only [hbag] at hv
  split at hv
  · next hsig =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      have hk' : proof.openings.length ≤ (peaks proof.n).length := Nat.not_lt.mp hk
      have hal : ∀ pk ∈ (peaks proof.n).drop ((peaks proof.n).length - proof.openings.length),
          pk.Aligned := fun pk hpk =>
        ((cover_validTiling 0 proof.n).mem_bounds (List.mem_of_mem_drop hpk)).1
      rcases sliceOpenings_spec ops resolve keep _ hal _ _ _ hops with
        ⟨outs, hso, hpk_eq, hroots_eq, hany, hchosen⟩
      have hany' : outs.any (fun x => x.2.2.2) = true := hany ▸ hkept
      have houts := List.takeWhile_append_dropWhile (p := fun x : Peak × Hash ×
        PeakOpening Seed Hash DigestRef × Bool => !x.2.2.2) (l := outs)
      generalize hlead : outs.takeWhile (fun x => !x.2.2.2) = lead at houts
      generalize hrest : outs.dropWhile (fun x => !x.2.2.2) = rest at houts
      subst houts
      have hlead_nk : ∀ x ∈ lead, x.2.2.2 = false := fun x hx => by
        have := mem_takeWhile_imp _ _ x (hlead ▸ hx); simpa using this
      have hlead_al : ∀ x ∈ lead, x.1.Aligned := fun x hx =>
        hal x.1 (by rw [← hpk_eq]; exact List.mem_map_of_mem (List.mem_append_left _ hx))
      simp only [List.map_append] at hpk_eq hroots_eq hchosen
      rw [← hpk_eq] at hchosen
      rcases verifyOpenings_append ops resolve _ _ _ _ (by simp) _ _ hchosen with
        ⟨Ra, Va, Rb, Vb, hA, hB, hR, hV⟩
      rw [verifyOpenings_hidden ops resolve lead hlead_al hlead_nk] at hA
      simp only [Option.some.injEq, Prod.mk.injEq] at hA
      rcases hA with ⟨rfl, rfl⟩
      rw [← hroots_eq] at hR
      have hRb : Rb = rest.map (fun x => x.2.1) := (List.append_cancel_left hR).symm
      subst hRb
      simp only [List.nil_append] at hV
      subst hV
      have hlen_lr : lead.length + rest.length = proof.openings.length := by
        have := congrArg List.length hpk_eq
        simp only [List.length_append, List.length_map, List.length_drop] at this
        omega
      have hdrop : (peaks proof.n).drop ((peaks proof.n).length - rest.length) =
          rest.map (fun x => x.1) := by
        have hj : (peaks proof.n).length - rest.length =
            ((peaks proof.n).length - proof.openings.length) + lead.length := by omega
        rw [hj, ← List.drop_drop, ← hpk_eq, List.drop_left' (by simp)]
      have hfilt_ne : (List.filter (fun t => keep t.snd.fst) rev').isEmpty = false := by
        rcases List.any_eq_true.mp hkept with ⟨t, ht, hkt⟩
        cases hl : List.filter (fun t => keep t.snd.fst) rev' with
        | nil =>
          have := List.filter_eq_nil_iff.mp hl t ht
          exact absurd hkt this
        | cons _ _ => rfl
      refine ⟨{ proof with
        left := if lead.isEmpty then proof.left
          else bagFrom ops.hashBag proof.left (lead.map (fun x => x.2.1))
        openings := rest.map chooseOpening
        redacted := proof.redacted || redact }, ?_, rfl, ?_⟩
      · unfold sliceLog
        simp [hso, hany', hlead, hrest]
      · unfold verifyLogDetail
        have hhdr' : (!ops.validPub proof.author || !decide (proof.n < maxLeafBound)) = false := by
          simpa using hhdr
        have hlt : ((peaks proof.n).length < rest.length) = False := by
          apply eq_false; omega
        simp only [List.length_map, hhdr', hlt, Bool.false_eq_true, ↓reduceIte, hdrop, hB,
          hfilt_ne]
        cases lead with
        | nil =>
          simp only [List.length_nil, Nat.zero_add] at hlen_lr
          simp only [List.map_nil, List.nil_append] at hroots_eq
          have hleft' : (proof.left.isSome != decide (0 < (peaks proof.n).length - rest.length))
              = false := by
            rw [hlen_lr]; simpa using hleft
          simp [hleft', hroots_eq, hbag, hsig]
        | cons x xs =>
          have hsome := bagFrom_isSome ops.hashBag proof.left
            (List.map (fun x => x.snd.fst) (x :: xs)) (by simp)
          have hpos : decide (0 < (peaks proof.n).length - rest.length) = true := by
            simp only [List.length_cons] at hlen_lr
            simp only [decide_eq_true_eq]
            omega
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          rw [bagFrom_append ops.hashBag proof.left (List.map (fun x => x.snd.fst) (x :: xs))
            (List.map (fun x => x.snd.fst) rest) (by simp), hroots_eq, hbag]
          simp only [List.map_cons] at hsome
          simp [hpos, hsig, Option.isSome_iff_ne_none.mp hsome]
  · cases hv

/-- Slicing a verified log proof to a predicate that keeps nothing fails. -/
theorem sliceLog_none {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (resolve : DigestRef → Digest) (keep : DigestRef → Bool) (redact : Bool)
    (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev))
    (hnone : rev.any (fun t => keep t.2.1) = false) :
    sliceLog ops resolve keep redact proof = none := by
  unfold verifyLogDetail at hv
  split at hv
  · cases hv
  dsimp only at hv
  split at hv
  · cases hv
  split at hv
  · cases hv
  cases hops : verifyOpenings ops resolve ((peaks proof.n).drop
      ((peaks proof.n).length - proof.openings.length)) proof.openings with
  | none => simp [hops] at hv
  | some pair =>
  rcases pair with ⟨roots, rev'⟩
  have hrev : rev' = rev := by
    simp only [hops] at hv
    split at hv
    · cases hv
    cases hb : bagFrom ops.hashBag proof.left roots with
    | none => simp [hb] at hv
    | some _ =>
      simp only [hb] at hv
      split at hv
      · simp only [Option.some.injEq, Prod.mk.injEq] at hv; exact hv.2
      · cases hv
  subst hrev
  have hal : ∀ pk ∈ (peaks proof.n).drop ((peaks proof.n).length - proof.openings.length),
      pk.Aligned := fun pk hpk =>
    ((cover_validTiling 0 proof.n).mem_bounds (List.mem_of_mem_drop hpk)).1
  rcases sliceOpenings_spec ops resolve keep _ hal _ _ _ hops with ⟨outs, hso, _, _, hany, _⟩
  rw [hnone] at hany
  unfold sliceLog
  simp [hso, ← hany]

/-- Every successful slice carries the input's redaction mark, or-ed with `redact`. -/
theorem sliceLog_redacted {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (keep : DigestRef → Bool) (redact : Bool)
    (proof out : LogProof PubKey Seed Hash DigestRef Sig)
    (h : sliceLog ops resolve keep redact proof = some out) :
    out.redacted = (proof.redacted || redact) := by
  unfold sliceLog at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

end TwinPeaks
