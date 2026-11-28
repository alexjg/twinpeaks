/-
  What a verified log proof reveals, independent of any cryptographic
  assumption:
  - revealed positions are strictly increasing and below `n`;
  - every seed it carries derives salts only for positions it reveals;
  - a compact proof (no left fold, no hashes) reveals every position, and its
    root is the honest root of the leaves it reveals.
-/
import TwinPeaks.Impl.Proof

namespace TwinPeaks

/-! ### Unpacking verification -/

theorem verifyLogDetail_unpack {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev)) :
    ops.validPub proof.author = true ∧ proof.n < 2 ^ 64 ∧
      proof.openings.length ≤ (peaks proof.n).length ∧
      proof.left.isSome = decide (0 < (peaks proof.n).length - proof.openings.length) ∧
      ∃ roots, verifyOpenings ops resolve ((peaks proof.n).drop
          ((peaks proof.n).length - proof.openings.length)) proof.openings = some (roots, rev) ∧
        bagFrom ops.hashBag proof.left roots = some root ∧
        ops.verify proof.author (ops.hashSign domain root proof.n) proof.signature = true ∧
        rev ≠ [] := by
  unfold verifyLogDetail at hv
  split at hv
  · cases hv
  next hhdr =>
  have hhdr' : ops.validPub proof.author = true ∧ proof.n < 2 ^ 64 := by
    rw [← maxLeafBound_eq]; simpa using hhdr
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
    refine ⟨hhdr'.1, hhdr'.2, Nat.not_lt.mp hk, by simpa [bne_iff_ne] using hleft, roots, rfl,
      hbag, hsig, ?_⟩
    intro hnil
    simp [hnil] at hne
  · cases hv

/-! ### Unit blocks -/

theorem unitBlocks_append {α : Type} (q : Nat) (xs ys : List α) :
    unitBlocks q (xs ++ ys) = unitBlocks q xs ++ unitBlocks (q + xs.length) ys := by
  induction xs generalizing q with
  | nil => simp [unitBlocks]
  | cons x xs ih =>
    simp only [List.cons_append, unitBlocks, ih (q + 1), List.length_cons]
    have heq : q + 1 + xs.length = q + (xs.length + 1) := by omega
    rw [heq]

theorem unitBlocks_bounds {α : Type} (q : Nat) (xs : List α) :
    ∀ x ∈ unitBlocks q xs, q ≤ x.1.p ∧ x.1.p < q + xs.length := by
  intro x hx
  rcases x with ⟨b, v⟩
  rcases (unitBlocks_mem_iff q xs b v).mp hx with ⟨i, hi, rfl, _⟩
  simp only
  omega

theorem unitBlocks_pairwise {α : Type} (q : Nat) (xs : List α) :
    (unitBlocks q xs).Pairwise (fun a b => a.1.p < b.1.p) := by
  induction xs generalizing q with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    simp only [unitBlocks]
    refine List.Pairwise.cons (fun b hb => ?_) (ih (q + 1))
    have := (unitBlocks_bounds (q + 1) xs b hb).1
    simp only
    omega

theorem unitBlocks_positions {α : Type} (q : Nat) (xs : List α) :
    (unitBlocks q xs).map (fun x => x.1.p) = span q xs.length := by
  induction xs generalizing q with
  | nil => simp [unitBlocks, span]
  | cons x xs ih => simp [unitBlocks, ih, span_succ]

theorem unitBlocks_map_snd {α β : Type} (q : Nat) (xs : List α) (f : α → β) :
    (unitBlocks q xs).map (fun x => f x.2) = xs.map f := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simp [unitBlocks, ih]

/-! ### Parse-level facts -/

theorem parseRuns_revealed_ordered {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve pos runs seeds hashes entries = some parsed) :
    parsed.revealed.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ t ∈ parsed.revealed, pos ≤ t.1 ∧ t.1 < pos + runsLen runs := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    simp only [parseRuns, Option.some.injEq] at hp
    subst hp
    exact ⟨List.Pairwise.nil, by intro _ h; cases h⟩
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    have hlen : runsLen ((isHid, c) :: rest) = c + runsLen rest := by simp [runsLen]
    rw [hlen]
    cases isHid with
    | true =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      cases ht : parseRuns ops resolve (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ _ _ tail ht with ⟨hpw, hb⟩
        refine ⟨hpw, fun t htm => ?_⟩
        have := hb t htm
        omega
    | false =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      split at hp
      · cases hp
      cases ht : parseRuns ops resolve (pos + c) rest (seeds.drop (cover pos c).length) hashes
          (entries.drop c) with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ _ _ tail ht with ⟨hpw, hb⟩
        let pairs := (entries.take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight
          ((cover pos c).zip (seeds.take (cover pos c).length)))
        have hplen : pairs.length ≤ c := by
          simp only [pairs, List.length_zip, List.length_take]; omega
        have hcur : ∀ t ∈ (unitBlocks pos pairs).map (fun x => (x.1.p, x.2.1, x.2.2)),
            pos ≤ t.1 ∧ t.1 < pos + c := by
          intro t ht'
          rcases List.mem_map.mp ht' with ⟨x, hx, rfl⟩
          have := unitBlocks_bounds pos pairs x hx
          simp only
          omega
        refine ⟨List.pairwise_append.mpr ⟨?_, hpw, fun a ha b hb' => ?_⟩, fun t htm => ?_⟩
        · exact List.pairwise_map.mpr (unitBlocks_pairwise pos pairs)
        · have h1 := hcur a ha
          have h2 := hb b hb'
          omega
        · rcases List.mem_append.mp htm with h | h
          · have := hcur t h; omega
          · have := hb t h; omega

/-- Salts streamed from a tiling's block seeds: for every block and every
    position in it, the salt at that position comes from the block's seed. -/
theorem expandBlockSeeds_block {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (pos rem : Nat) (bs : List Peak) (bSeeds : List Seed)
    (ht : ValidTiling pos rem bs) (hlen : bSeeds.length = bs.length)
    (b : Peak) (x : Seed) (hbx : (b, x) ∈ bs.zip bSeeds) (k : Nat) (hk : b.ContainsIndex k) :
    ∃ i, ∃ hi : i < (expandBlockSeeds ggmLeft ggmRight (bs.zip bSeeds)).length,
      pos + i = k ∧
      (expandBlockSeeds ggmLeft ggmRight (bs.zip bSeeds))[i] =
        deriveSubseed ggmLeft ggmRight b.h b.p x 0 k := by
  induction ht generalizing bSeeds with
  | nil _ => cases hbx
  | @cons p r b₀ rest hp _ hle htail ih =>
    cases bSeeds with
    | nil => simp at hlen
    | cons s₀ sRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons] at hbx
      have hhead : (streamBlockSalts ggmLeft ggmRight b₀.h b₀.p s₀).length = 2 ^ b₀.h :=
        streamBlockSalts_length ..
      rcases hbx with heq | hmem
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size] at hk
        have hi : k - p < 2 ^ b.h := by omega
        refine ⟨k - p, ?_, by omega, ?_⟩
        · simp only [List.zip_cons_cons, expandBlockSeeds, List.length_append, hhead]; omega
        · simp only [List.zip_cons_cons, expandBlockSeeds]
          rw [List.getElem_append_left (by rw [hhead]; exact hi),
            streamBlockSalts_getElem ggmLeft ggmRight b.h b.p x (k - p) hi]
          congr 1
          omega
      · rcases ih sRest hlen hmem with ⟨i, hi, hpos, hget⟩
        refine ⟨b₀.size + i, ?_, ?_, ?_⟩
        · simp only [List.zip_cons_cons, expandBlockSeeds, List.length_append, hhead]
          dsimp [Peak.size]; omega
        · omega
        · simp only [List.zip_cons_cons, expandBlockSeeds]
          rw [List.getElem_append_right (by rw [hhead]; dsimp [Peak.size]; omega)]
          simp only [hhead]
          have hidx : b₀.size + i - 2 ^ b₀.h = i := by dsimp [Peak.size]; omega
          simp only [hidx]
          exact hget

theorem parseRuns_seed_blocks {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve pos runs seeds hashes entries = some parsed) :
    ∃ used, seeds = used ++ parsed.remSeeds ∧
      ∀ x ∈ used, ∃ b : Peak, b.Aligned ∧ pos ≤ b.p ∧ b.endExcl ≤ pos + runsLen runs ∧
        ∀ k, b.ContainsIndex k → ∃ ref,
          (k, ref, deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p x 0 k) ∈ parsed.revealed := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    simp only [parseRuns, Option.some.injEq] at hp
    subst hp
    exact ⟨[], rfl, by intro _ h; cases h⟩
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    have hlen : runsLen ((isHid, c) :: rest) = c + runsLen rest := by simp [runsLen]
    rw [hlen]
    cases isHid with
    | true =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      cases ht : parseRuns ops resolve (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ _ _ tail ht with ⟨used, hseeds, hused⟩
        refine ⟨used, hseeds, fun x hx => ?_⟩
        rcases hused x hx with ⟨b, hal, hlo, hhi, hrev⟩
        exact ⟨b, hal, by omega, by omega, hrev⟩
    | false =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      next hseeds_ok =>
      split at hp
      · cases hp
      next hent_ok =>
      cases ht : parseRuns ops resolve (pos + c) rest (seeds.drop (cover pos c).length) hashes
          (entries.drop c) with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ _ _ tail ht with ⟨used, hseeds, hused⟩
        refine ⟨seeds.take (cover pos c).length ++ used, ?_, fun x hx => ?_⟩
        · rw [List.append_assoc, ← hseeds, List.take_append_drop]
        rcases List.mem_append.mp hx with hx | hx
        · have hbs : (seeds.take (cover pos c).length).length = (cover pos c).length := by
            rw [List.length_take]; omega
          rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
          have hjb : j < (cover pos c).length := by omega
          let b := (cover pos c)[j]
          have hbmem : b ∈ cover pos c := List.getElem_mem hjb
          have hzip : (b, (seeds.take (cover pos c).length)[j]) ∈
              (cover pos c).zip (seeds.take (cover pos c).length) := by
            rw [List.mem_iff_getElem]
            exact ⟨j, by simp [List.length_zip]; omega, by simp [b]⟩
          rcases (cover_validTiling pos c).mem_bounds hbmem with ⟨hal, hlo, hhi⟩
          refine ⟨b, hal, hlo, by omega, fun k hk => ?_⟩
          rcases expandBlockSeeds_block ops.ggmLeft ops.ggmRight pos c (cover pos c) _
            (cover_validTiling pos c) hbs b _ hzip k hk with ⟨i, hi, hpos, hget⟩
          have hsalts := expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) _
            (cover_validTiling pos c) hbs
          have hic : i < c := by omega
          have hte : i < (entries.take c).length := by rw [List.length_take]; omega
          refine ⟨(entries.take c)[i], List.mem_append_left _ ?_⟩
          rw [List.mem_map]
          refine ⟨(⟨0, pos + i⟩, ((entries.take c)[i], (expandBlockSeeds ops.ggmLeft ops.ggmRight
            ((cover pos c).zip (seeds.take (cover pos c).length)))[i])), ?_, ?_⟩
          · rw [unitBlocks_mem_iff]
            exact ⟨i, by simp [List.length_zip]; omega, rfl, by simp⟩
          · simp only [hpos, hget]
        · rcases hused x hx with ⟨b, hal, hlo, hhi, hrev⟩
          refine ⟨b, hal, by omega, by omega, fun k hk => ?_⟩
          rcases hrev k hk with ⟨ref, hm⟩
          exact ⟨ref, List.mem_append_right _ hm⟩

theorem cover_eq_nil {pos c : Nat} (h : cover pos c = []) : c = 0 := by
  have ht := cover_validTiling pos c
  rw [h] at ht
  cases ht
  rfl

theorem parseRuns_nohash {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve pos runs seeds [] entries = some parsed) :
    parsed.revealed.map (fun t => t.1) = span pos (runsLen runs) ∧
      parsed.blocks = unitBlocks pos
        (parsed.revealed.map (fun t => ops.hashLeaf (resolve t.2.1) t.2.2)) := by
  induction runs generalizing pos seeds entries parsed with
  | nil =>
    simp only [parseRuns, Option.some.injEq] at hp
    subst hp
    simp [span, unitBlocks, runsLen]
  | cons hd rest ih =>
    rcases hd with ⟨isHid, c⟩
    have hlen : runsLen ((isHid, c) :: rest) = c + runsLen rest := by simp [runsLen]
    rw [hlen]
    cases isHid with
    | true =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      next hcov =>
      have hcl : (cover pos c).length = 0 := by
        simp only [List.length_nil, Nat.not_lt, Nat.le_zero] at hcov; exact hcov
      have hc : c = 0 := cover_eq_nil (List.eq_nil_of_length_eq_zero hcl)
      subst hc
      simp only [Nat.add_zero, List.drop_nil] at hp
      cases ht : parseRuns ops resolve pos rest seeds [] entries with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih pos _ _ tail ht with ⟨hpos, hblk⟩
        refine ⟨by simpa using hpos, ?_⟩
        have hnil : cover pos 0 = [] := List.eq_nil_of_length_eq_zero hcl
        simp [hblk, hnil]
    | false =>
      simp only [parseRuns] at hp
      split at hp
      · cases hp
      next hseeds_ok =>
      split at hp
      · cases hp
      next hent_ok =>
      cases ht : parseRuns ops resolve (pos + c) rest (seeds.drop (cover pos c).length) []
          (entries.drop c) with
      | none => simp [ht] at hp
      | some tail =>
        simp only [ht, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ _ tail ht with ⟨hpos, hblk⟩
        let pairs := (entries.take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight
          ((cover pos c).zip (seeds.take (cover pos c).length)))
        have hbs : (seeds.take (cover pos c).length).length = (cover pos c).length := by
          rw [List.length_take]; omega
        have hplen : pairs.length = c := by
          simp only [pairs, List.length_zip, List.length_take,
            expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) _
              (cover_validTiling pos c) hbs]
          omega
        refine ⟨?_, ?_⟩
        · simp only [List.map_append, List.map_map]
          rw [hpos, span_add]
          congr 1
          have := unitBlocks_positions pos pairs
          simp only [hplen] at this
          rw [← this]
          rfl
        · simp only [List.map_append, List.map_map]
          rw [unitBlocks_append, hblk]
          have hcur : (unitBlocks pos pairs).map ((fun t : Nat × DigestRef × Seed =>
              ops.hashLeaf (resolve t.2.1) t.2.2) ∘ (fun x => (x.1.p, x.2.1, x.2.2))) =
              pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2) :=
            unitBlocks_map_snd pos pairs (fun rs => ops.hashLeaf (resolve rs.1) rs.2)
          rw [hcur]
          simp [hplen, pairs]

/-! ### Opening-level facts -/

theorem verifyOpening_unpack {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pk : Peak) (o : PeakOpening Seed Hash DigestRef)
    (r : Hash) (rv : List (Nat × DigestRef × Seed))
    (hv : verifyOpening ops resolve pk o = some (r, rv)) :
    runsLen o.runs = 2 ^ pk.h ∧ ∃ parsed,
      parseRuns ops resolve pk.p o.runs o.seeds o.hashes o.entries = some parsed ∧
      parsed.remSeeds = [] ∧ parsed.revealed = rv ∧
      feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) = [(pk.h, r)] := by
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
    next hrem =>
    split at hv
    · next topH root hfeed =>
      split at hv
      · next htop =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hv
        rcases hv with ⟨rfl, rfl⟩
        have hrem' : parsed.remSeeds = [] := by simp at hrem; exact hrem.1.1
        refine ⟨by simpa [bne_iff_ne] using hlen, parsed, rfl, hrem', rfl, ?_⟩
        rw [hfeed]
        simp only [beq_iff_eq] at htop
        rw [htop]
      · cases hv
    · cases hv

theorem validTiling_drop {pos rem : Nat} {bs : List Peak} (ht : ValidTiling pos rem bs) (j : Nat) :
    ∃ pos' rem', ValidTiling pos' rem' (bs.drop j) ∧ pos ≤ pos' ∧ pos' + rem' = pos + rem := by
  induction ht generalizing j with
  | nil p => exact ⟨p, 0, by simpa using ValidTiling.nil p, Nat.le_refl _, rfl⟩
  | @cons p r b rest hp hal hle htail ih =>
    cases j with
    | zero => exact ⟨p, r, by simpa using ValidTiling.cons b hp hal hle htail, Nat.le_refl _, rfl⟩
    | succ j =>
      rcases ih j with ⟨p', r', ht', hlo, hsum⟩
      refine ⟨p', r', by simpa using ht', by omega, by omega⟩

/-- Openings verified against consecutive peaks reveal increasing positions
    inside those peaks, and their seeds derive only revealed salts. -/
theorem verifyOpenings_facts {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) {pos rem : Nat} {pks : List Peak}
    (ht : ValidTiling pos rem pks) (os : List (PeakOpening Seed Hash DigestRef))
    (roots : List Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyOpenings ops resolve pks os = some (roots, rev)) :
    (rev.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ rev, pos ≤ t.1 ∧ t.1 < pos + rem) ∧
    (∀ x ∈ os.flatMap (fun o => o.seeds), ∃ b : Peak,
      b.Aligned ∧ b.endExcl ≤ pos + rem ∧
      ∀ k, b.ContainsIndex k → ∃ ref,
        (k, ref, deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p x 0 k) ∈ rev) ∧
    ((∀ o ∈ os, o.hashes = []) →
      rev.map (fun t => t.1) = span pos rem ∧
      ∀ f : Nat → Digest × Seed, (∀ t ∈ rev, f t.1 = (resolve t.2.1, t.2.2)) →
        roots = pks.map (peakRoot ops f)) := by
  induction ht generalizing os roots rev with
  | nil p =>
    cases os with
    | nil =>
      simp only [verifyOpenings, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨⟨List.Pairwise.nil, by simp⟩, by simp, fun _ => ⟨by simp [span], fun _ _ => rfl⟩⟩
    | cons _ _ => simp [verifyOpenings] at hv
  | @cons p r b rest hp hal hle htail ih =>
    cases os with
    | nil => simp [verifyOpenings] at hv
    | cons o os =>
      simp only [verifyOpenings] at hv
      cases h₁ : verifyOpening ops resolve b o with
      | none => simp [h₁] at hv
      | some x =>
        cases h₂ : verifyOpenings ops resolve rest os with
        | none => simp [h₁, h₂] at hv
        | some y =>
          rcases x with ⟨r₀, rv⟩
          rcases y with ⟨rs, rvs⟩
          simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          rcases verifyOpening_unpack ops resolve b o r₀ rv h₁ with
            ⟨hlen, parsed, hp', hrem, rfl, hfeed⟩
          rcases ih os rs rvs h₂ with ⟨⟨hpw, hbd⟩, hseeds, hnh⟩
          have hsz : b.size = 2 ^ b.h := rfl
          rcases parseRuns_revealed_ordered ops resolve b.p o.runs o.seeds o.hashes o.entries
            parsed hp' with ⟨hpw₀, hbd₀⟩
          rw [hlen, hp] at hbd₀
          refine ⟨⟨List.pairwise_append.mpr ⟨hpw₀, hpw, fun a ha c hc => ?_⟩, fun t htm => ?_⟩,
            fun x hx => ?_, fun hnoh => ?_⟩
          · have h1 := hbd₀ a ha; have h2 := hbd c hc; omega
          · rcases List.mem_append.mp htm with h | h
            · have := hbd₀ t h; omega
            · have := hbd t h; omega
          · simp only [List.flatMap_cons, List.mem_append] at hx
            rcases hx with hx | hx
            · rcases parseRuns_seed_blocks ops resolve b.p o.runs o.seeds o.hashes o.entries
                parsed hp' with ⟨used, hused_eq, hused⟩
              rw [hrem, List.append_nil] at hused_eq
              rw [hused_eq] at hx
              rcases hused x hx with ⟨b', hal', _, hhi', hrev'⟩
              rw [hlen, hp] at hhi'
              refine ⟨b', hal', by omega, fun k hk => ?_⟩
              rcases hrev' k hk with ⟨ref, hm⟩
              exact ⟨ref, List.mem_append_left _ hm⟩
            · rcases hseeds x hx with ⟨b', hal', hhi', hrev'⟩
              refine ⟨b', hal', by omega, fun k hk => ?_⟩
              rcases hrev' k hk with ⟨ref, hm⟩
              exact ⟨ref, List.mem_append_right _ hm⟩
          · have hoh : o.hashes = [] := hnoh o (List.mem_cons_self ..)
            rw [hoh] at hp'
            rcases parseRuns_nohash ops resolve b.p o.runs o.seeds o.entries parsed hp' with
              ⟨hpos₀, hblk₀⟩
            rcases hnh (fun o' ho' => hnoh o' (List.mem_cons_of_mem _ ho')) with ⟨hpos, hroots⟩
            rw [hlen, hp] at hpos₀
            refine ⟨?_, fun f hf => ?_⟩
            · have hsplit : r = 2 ^ b.h + (r - 2 ^ b.h) := by omega
              rw [List.map_append, hpos₀, hpos, hsplit, span_add]
              congr 2 <;> omega
            · rw [List.map_cons, ← hroots f (fun t ht' => hf t (List.mem_append_right _ ht'))]
              congr 1
              have hlh : parsed.revealed.map (fun t => ops.hashLeaf (resolve t.2.1) t.2.2) =
                  (List.range (2 ^ b.h)).map (fun i =>
                    let ds := f (b.p + i)
                    ops.hashLeaf ds.1 ds.2) := by
                have : parsed.revealed.map (fun t => ops.hashLeaf (resolve t.2.1) t.2.2) =
                    (parsed.revealed.map (fun t => t.1)).map
                      (fun i => ops.hashLeaf (f i).1 (f i).2) := by
                  rw [List.map_map]
                  apply List.map_congr_left
                  intro t ht'
                  simp [hf t (List.mem_append_left _ ht')]
                rw [this, hpos₀, ← hp]
                simp [span, List.map_map, Function.comp]
              rw [hblk₀, hlh] at hfeed
              rw [feedBlocks_decomp_nil (fun ds : Digest × Seed => ops.hashLeaf ds.1 ds.2)
                ops.hashNode (unitBlocks_decomp_buildTree ops.hashLeaf ops.hashNode f b.h b.p)]
                at hfeed
              simp only [List.cons.injEq, Prod.mk.injEq, and_true, true_and] at hfeed
              rw [← hfeed]
              rfl

/-! ### Log-level facts -/

/-- Revealed positions of a verified proof are strictly increasing and below `n`. -/
theorem verifyLog_ordered {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev)) :
    rev.Pairwise (fun a b => a.1 < b.1) ∧ ∀ t ∈ rev, t.1 < proof.n := by
  rcases verifyLogDetail_unpack ops domain proof resolve root rev hv with
    ⟨_, _, _, _, roots, hops, _, _, _⟩
  rcases validTiling_drop (cover_validTiling 0 proof.n)
    ((peaks proof.n).length - proof.openings.length) with ⟨p', r', ht, _, hsum⟩
  rcases verifyOpenings_facts ops resolve ht _ _ _ hops with ⟨⟨hpw, hbd⟩, _, _⟩
  exact ⟨hpw, fun t htm => by have := hbd t htm; omega⟩

/-- Every seed a verified proof carries is the seed of an aligned block below
    `n`, and every salt it derives in that block is revealed by the proof. -/
theorem verifyLog_seeds {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev)) :
    ∀ x ∈ proof.openings.flatMap (fun o => o.seeds), ∃ b : Peak,
      b.Aligned ∧ b.endExcl ≤ proof.n ∧
      ∀ k, b.ContainsIndex k → ∃ ref,
        (k, ref, deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p x 0 k) ∈ rev := by
  rcases verifyLogDetail_unpack ops domain proof resolve root rev hv with
    ⟨_, _, _, _, roots, hops, _, _, _⟩
  rcases validTiling_drop (cover_validTiling 0 proof.n)
    ((peaks proof.n).length - proof.openings.length) with ⟨p', r', ht, _, hsum⟩
  rcases verifyOpenings_facts ops resolve ht _ _ _ hops with ⟨_, hseeds, _⟩
  intro x hx
  rcases hseeds x hx with ⟨b, hal, hhi, hrev⟩
  exact ⟨b, hal, by omega, hrev⟩

/-- A verified compact proof (no left fold, no hashes) reveals every position
    below `n`, and its root is the honest root of the leaves it reveals. -/
theorem verifyLog_compact {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev))
    (hleft : proof.left = none) (hnohash : ∀ o ∈ proof.openings, o.hashes = []) :
    rev.map (fun t => t.1) = span 0 proof.n ∧
      ∀ f : Nat → Digest × Seed, (∀ t ∈ rev, f t.1 = (resolve t.2.1, t.2.2)) →
        logRoot ops f proof.n = some root := by
  rcases verifyLogDetail_unpack ops domain proof resolve root rev hv with
    ⟨_, _, hk, hlsome, roots, hops, hbag, _, _⟩
  rw [hleft] at hlsome hbag
  have hj : (peaks proof.n).length - proof.openings.length = 0 := by simp at hlsome; omega
  rw [hj, List.drop_zero] at hops
  rcases verifyOpenings_facts ops resolve (cover_validTiling 0 proof.n) _ _ _ hops with
    ⟨_, _, hnh⟩
  rcases hnh hnohash with ⟨hpos, hroots⟩
  refine ⟨by simpa using hpos, fun f hf => ?_⟩
  unfold logRoot
  rw [show peaks proof.n = cover 0 proof.n from rfl, ← hroots f hf]
  exact hbag

end TwinPeaks
