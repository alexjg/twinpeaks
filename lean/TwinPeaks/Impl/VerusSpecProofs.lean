/-
  Proofs that the transcribed Verus verifier specification (`Impl/VerusSpec.lean`) and the Lean
  verifier (`Impl/Verifier.lean`) are the same function.

  The statements to read are the theorems of the last section, "Results". Everything before it
  is supporting lemmas.
-/
import TwinPeaks.Impl.VerusSpec
import TwinPeaks.Impl.Proof

namespace TwinPeaks.VerusSpec

variable {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
variable [Inhabited Digest] [Inhabited Hash] [Inhabited Seed]

-- Many lemmas need only some of the `Inhabited` instances above.
set_option linter.unusedSectionVars false

/-! ## Machine-integer round trips -/

theorem u8_rt {h : Nat} (hh : h ≤ 63) : (UInt8.ofNat h).toNat = h := by
  rw [UInt8.toNat_ofNat']; omega

theorem u64_rt {p : Nat} (hp : p < 2 ^ 64) : (UInt64.ofNat p).toNat = p := by
  rw [UInt64.toNat_ofNat']; omega

theorem u64_one (a : UInt64) : a = 1 ↔ a.toNat = 1 := by
  rw [← UInt64.toNat_inj]; rfl

/-! ## Blocks -/

theorem pow2_eq (h : Nat) : pow2 h = 2 ^ h := by
  induction h with
  | zero => rw [pow2]; simp
  | succ k ih => rw [pow2]; simp [ih, Nat.pow_succ, Nat.mul_comm]

theorem spec_step_height_eq : ∀ (rem pos : Nat), spec_step_height pos rem = stepHeight pos rem := by
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
    intro pos
    rw [spec_step_height, stepHeight]
    by_cases h : rem < 2
    · simp [h]
    · by_cases h2 : pos % 2 = 0
      · simp [h, h2, ih (rem / 2) (by omega)]
      · simp [h, h2]

theorem spec_tree_height_eq : ∀ n : Nat, spec_tree_height n = treeHeight n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [spec_tree_height, treeHeight]
    by_cases h : n ≤ 1
    · simp [h]
    · simp [h, ih ((n + 1) / 2) (by omega)]

/-- A Lean block as a Verus block. -/
def toBlock (b : Peak) : Block := { height := UInt8.ofNat b.h, start := UInt64.ofNat b.p }

/-- A block that lies inside `[0, 2^63)`: its height and start survive the casts. -/
def Fits (b : Peak) : Prop := b.h ≤ 63 ∧ b.p + 2 ^ b.h ≤ 2 ^ 63

theorem Fits.height {b : Peak} (hb : Fits b) : (toBlock b).height.toNat = b.h := u8_rt hb.1

theorem Fits.start {b : Peak} (hb : Fits b) : (toBlock b).start.toNat = b.p := by
  have := Nat.two_pow_pos b.h
  exact u64_rt (by have := hb.2; omega)

theorem spec_cover_eq : ∀ (rem pos : Nat), spec_cover pos rem = (cover pos rem).map toBlock := by
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
    intro pos
    rw [spec_cover, cover]
    by_cases h0 : rem = 0
    · simp [h0]
    · have hle := stepHeight_pow_le pos rem (by omega)
      have hpos := Nat.two_pow_pos (stepHeight pos rem)
      simp only [h0, ite_false, spec_step_height_eq, pow2_eq]
      rw [dite_eq_right (by omega)]
      simp [ih (rem - 2 ^ stepHeight pos rem) (by omega), toBlock]

theorem pow_le_63 {h : Nat} (hle : 2 ^ h ≤ 2 ^ 63) : h ≤ 63 :=
  (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

theorem cover_fits {pos rem : Nat} (hle : pos + rem ≤ 2 ^ 63) {b : Peak} (hb : b ∈ cover pos rem) :
    Fits b := by
  have hm := (cover_validTiling pos rem).mem_bounds hb
  have h1 : b.p + 2 ^ b.h ≤ 2 ^ 63 := by
    have := hm.2.2; dsimp [Peak.endExcl, Peak.size] at this; omega
  exact ⟨pow_le_63 (by omega), h1⟩

theorem stepBlock_fits {n : Nat} (hn : 1 ≤ n) (hle : n ≤ 2 ^ 63) : Fits (stepBlock n) := by
  have h := stepHeight_pow_le n n hn
  have h1 : (stepBlock n).p + 2 ^ (stepBlock n).h ≤ 2 ^ 63 := by
    dsimp [stepBlock]; omega
  exact ⟨pow_le_63 (by omega), h1⟩

theorem spec_step_block_eq (n : Nat) : spec_step_block n = toBlock (stepBlock n) := by
  simp [spec_step_block, stepBlock, toBlock, spec_step_height_eq, pow2_eq]

theorem block_subset_iff {t b : Peak} (ht : Fits t) (hb : Fits b) :
    ((toBlock t).height ≤ (toBlock b).height ∧ block_subset (toBlock t) (toBlock b) = true)
      ↔ (t.h ≤ b.h ∧ b.p ≤ t.p ∧ t.endExcl ≤ b.endExcl) := by
  simp only [block_subset, block_end_excl, block_size, UInt8.le_iff_toNat_le, ht.height, hb.height,
    ht.start, hb.start, pow2_eq, Bool.and_eq_true, decide_eq_true_eq, Peak.endExcl, Peak.size]

/-! ## `Seq::new` as `map` and `zip` -/

theorem range_map_getElem! {α β : Type} [Inhabited α] (f : α → β) (xs : List α) :
    (List.range xs.length).map (fun i => f xs[i]!) = xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1 h2
    simp [h1]

theorem range_map_zip {α β γ : Type} [Inhabited α] [Inhabited β] (f : α → β → γ)
    (xs : List α) (ys : List β) (hlen : xs.length ≤ ys.length) :
    (List.range xs.length).map (fun i => f xs[i]! ys[i]!) = (xs.zip ys).map (fun p => f p.1 p.2) := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp at h1 h2
    have h3 : i < ys.length := by omega
    simp [h1, h3]

theorem range_all_getElem! {α : Type} [Inhabited α] (p : α → Bool) (xs : List α) :
    (List.range xs.length).all (fun i => p xs[i]!) = xs.all p := by
  have := congrArg (fun l => List.all l id) (range_map_getElem! p xs)
  simpa [List.all_map] using this

/-! ## Seed derivation -/

section Ops

variable (V : VerusOps Domain Digest Hash Seed SeqId PubKey Sig)

/-- The Lean `ggmLeft` that corresponds to the Verus one. -/
abbrev gL : Seed → SeqId → Nat → Nat → Seed :=
  fun s sid h p => V.spec_ggm_left s sid (UInt8.ofNat h) (UInt64.ofNat p)

/-- The Lean `ggmRight` that corresponds to the Verus one. -/
abbrev gR : Seed → SeqId → Nat → Nat → Seed :=
  fun s sid h p => V.spec_ggm_right s sid (UInt8.ofNat h) (UInt64.ofNat p)

theorem spec_derive_subseed_eq (sid : SeqId) (hs ps : Nat) : ∀ (ha pa : Nat) (sa : Seed),
    spec_derive_subseed V sid ha pa sa hs ps = deriveSubseed (gL V) (gR V) sid ha pa sa hs ps := by
  intro ha
  induction ha with
  | zero => intro pa sa; rw [spec_derive_subseed, deriveSubseed]; simp
  | succ k ih =>
    intro pa sa
    rw [spec_derive_subseed, deriveSubseed]
    by_cases h1 : k + 1 ≤ hs
    · simp [h1]
    · simp only [h1, ite_false, Nat.add_sub_cancel, pow2_eq, ih]

theorem spec_stream_block_salts_eq (sid : SeqId) : ∀ (h p : Nat) (s : Seed),
    spec_stream_block_salts V sid h p s = streamBlockSalts (gL V) (gR V) sid h p s := by
  intro h
  induction h with
  | zero => intro p s; rw [spec_stream_block_salts]; simp [streamBlockSalts]
  | succ k ih =>
    intro p s
    rw [spec_stream_block_salts]
    simp [streamBlockSalts, pow2_eq, ih, -UInt64.ofNat_add]

/-! ## Covering seeds -/

theorem spec_derive_from_cover_eq (sid : SeqId) (t : Peak) (ht : Fits t) :
    ∀ (bs : List Peak) (ss : List Seed), (∀ b ∈ bs, Fits b) →
      spec_derive_from_cover V sid (bs.map toBlock) ss (toBlock t)
        = deriveFromCover (gL V) (gR V) sid (bs.zip ss) t := by
  intro bs
  induction bs with
  | nil => intro ss _; rw [spec_derive_from_cover]; simp [deriveFromCover]
  | cons b bs ih =>
    intro ss hbs
    cases ss with
    | nil => rw [spec_derive_from_cover]; simp [deriveFromCover]
    | cons s ss =>
      have hb : Fits b := hbs b (by simp)
      rw [spec_derive_from_cover]
      simp only [List.map_cons, List.length_cons, Nat.add_one_ne_zero, or_self, ite_false,
        List.drop_one, List.tail_cons, List.getElem!_cons_zero]
      rw [ih ss (fun b hb => hbs b (by simp [hb]))]
      simp only [block_subset_iff ht hb, hb.height, hb.start, ht.height, ht.start,
        spec_derive_subseed_eq]
      unfold deriveFromCover
      rw [List.zip_cons_cons, List.find?_cons]
      by_cases hc : (t.h ≤ b.h ∧ b.p ≤ t.p ∧ t.endExcl ≤ b.endExcl)
      · simp [hc]
      · simp [hc]

/-- Covering seeds, Verus form: parallel sequences of blocks and seeds. -/
def wcV (wc : Option (List Peak × List Seed)) : Option (List Block × List Seed) :=
  wc.map fun p => (p.1.map toBlock, p.2)

/-- Covering seeds, Lean form: a list of pairs. -/
def wcL (wc : Option (List Peak × List Seed)) : Option (List (Peak × Seed)) :=
  wc.map fun p => p.1.zip p.2

def WcFits (wc : Option (List Peak × List Seed)) : Prop :=
  ∀ p, wc = some p → ∀ b ∈ p.1, Fits b

theorem spec_block_salts_for_cover_eq (sid : SeqId) (wc : Option (List Peak × List Seed))
    (hwc : WcFits wc) :
    ∀ (bs : List Peak) (seeds : List Seed), (∀ b ∈ bs, Fits b) →
      spec_block_salts_for_cover V sid (wcV wc) (bs.map toBlock) seeds
        = (obtainBlockSeeds (gL V) (gR V) sid (wcL wc) bs seeds).map
            (fun r => (expandBlockSeeds (gL V) (gR V) sid (bs.zip r.1), r.2)) := by
  intro bs
  induction bs with
  | nil =>
    intro seeds _
    rw [spec_block_salts_for_cover]
    cases wc <;> simp [obtainBlockSeeds, wcL, mapOption, expandBlockSeeds]
  | cons b bs ih =>
    intro seeds hbs
    have hb := hbs b (by simp)
    have ih' := fun seeds => ih seeds (fun b hb => hbs b (by simp [hb]))
    rw [spec_block_salts_for_cover]
    cases wc with
    | none =>
      cases seeds with
      | nil => simp [wcV, wcL, obtainBlockSeeds]
      | cons s ss =>
        simp only [wcV, Option.map_none, List.map_cons, List.length_cons, Nat.add_one_ne_zero,
          ite_false, List.drop_one, List.tail_cons, List.getElem!_cons_zero]
        rw [show (none : Option (List Block × List Seed)) = wcV none from rfl, ih' ss]
        simp only [obtainBlockSeeds, wcL, Option.map_none]
        by_cases hlt : ss.length < bs.length
        · simp [hlt]
        · simp [hlt, expandBlockSeeds, hb.height, hb.start, spec_stream_block_salts_eq]
    | some p =>
      obtain ⟨cb, cs⟩ := p
      simp only [wcV, Option.map_some, List.map_cons, List.length_cons, Nat.add_one_ne_zero,
          ite_false, List.drop_one, List.tail_cons, List.getElem!_cons_zero]
      rw [spec_derive_from_cover_eq V sid b hb cb cs (hwc _ rfl)]
      rw [show some (cb.map toBlock, cs) = wcV (some (cb, cs)) from rfl, ih' seeds]
      simp only [obtainBlockSeeds, wcL, Option.map_some, mapOption]
      cases deriveFromCover (gL V) (gR V) sid (cb.zip cs) b <;>
        cases mapOption (deriveFromCover (gL V) (gR V) sid (cb.zip cs)) bs <;>
        simp [expandBlockSeeds, hb.height, hb.start, spec_stream_block_salts_eq]

/-! ## Runs -/

theorem spec_sum_runs_nil : spec_sum_runs [] = 0 := by rw [spec_sum_runs]; simp

theorem spec_sum_runs_cons (c : UInt64) (cs : List UInt64) :
    spec_sum_runs (c :: cs) = c.toNat + spec_sum_runs cs := by rw [spec_sum_runs]; simp

theorem spec_sum_runs_eq (rl : List UInt64) : spec_sum_runs rl = sumLengths (rl.map (·.toNat)) := by
  induction rl with
  | nil => simp [spec_sum_runs_nil, sumLengths]
  | cons c cs ih => simp [spec_sum_runs_cons, sumLengths, ih]

theorem spec_revealed_total_nil (isHid : Bool) : spec_revealed_total isHid [] = 0 := by
  rw [spec_revealed_total]; simp

theorem spec_revealed_total_cons (isHid : Bool) (c : UInt64) (cs : List UInt64) :
    spec_revealed_total isHid (c :: cs)
      = (if isHid then 0 else c.toNat) + spec_revealed_total (!isHid) cs := by
  rw [spec_revealed_total]; simp

theorem unitBlocks_heights {α : Type} (pos : Nat) (xs : List α) :
    (unitBlocks pos xs).map (fun bh => (UInt8.ofNat bh.1.h, bh.2)) = xs.map (fun x => ((0 : UInt8), x)) := by
  induction xs generalizing pos with
  | nil => rfl
  | cons x xs ih => simp [unitBlocks, ih]

theorem spec_hidden_blocks_eq (bs : List Peak) (hs : List Hash) (h : bs.length ≤ hs.length) :
    spec_hidden_blocks (bs.map toBlock) hs = (bs.zip hs).map (fun bh => (UInt8.ofNat bh.1.h, bh.2)) := by
  unfold spec_hidden_blocks
  rw [range_map_zip (fun (b : Block) (x : Hash) => (b.height, x)) (bs.map toBlock) hs (by simpa using h)]
  simp [List.zip_map_left, toBlock]

theorem spec_leaf_blocks_eq (sid : SeqId) (ds : List Digest) (salts : List Seed)
    (h : ds.length ≤ salts.length) :
    spec_leaf_blocks V sid ds salts
      = (ds.zip salts).map (fun p => ((0 : UInt8), V.spec_hash_leaf p.1 p.2 sid)) :=
  range_map_zip (fun d s => ((0 : UInt8), V.spec_hash_leaf d s sid)) ds salts h

variable {PrivKey : Type} (hashPad : Seed → Nat → Seed) (hashSeq : Seed → SeqId)
  (pubOf : PrivKey → PubKey) (sign : PrivKey → Hash → Sig)

theorem toCryptoOps_ggmLeft : (toCryptoOps V hashPad hashSeq pubOf sign).ggmLeft = gL V := rfl
theorem toCryptoOps_ggmRight : (toCryptoOps V hashPad hashSeq pubOf sign).ggmRight = gR V := rfl

theorem spec_unwritten_blocks_eq (pad : Option Seed) (n u : Nat) :
    spec_unwritten_blocks V pad ((cover n u).map toBlock)
      = (unwrittenBlocks (toCryptoOps V hashPad hashSeq pubOf sign) pad n u).map
          (fun bh => (UInt8.ofNat bh.1.h, bh.2)) := by
  cases pad with
  | none => simp [spec_unwritten_blocks, unwrittenBlocks]
  | some p =>
    unfold spec_unwritten_blocks
    simp only
    rw [range_map_getElem! (fun (b : Block) => (b.height, V.spec_hash_unwritten p b.height b.start))]
    simp [unwrittenBlocks, toBlock, toCryptoOps]

theorem spec_parse_runs_eq (sid : SeqId) (wc : Option (List Peak × List Seed)) (hwc : WcFits wc) :
    ∀ (rl : List UInt64) (pos : Nat) (isHid : Bool) (seeds : List Seed) (hashes : List Hash)
      (digests : List Digest), pos + spec_sum_runs rl ≤ 2 ^ 63 →
      spec_parse_runs V sid (wcV wc) pos isHid rl seeds hashes digests
        = (parseRuns (toCryptoOps V hashPad hashSeq pubOf sign) sid id (wcL wc) pos
            (expandRuns isHid (rl.map (·.toNat))) seeds hashes digests).map
          (fun r => (r.blocks.map (fun bh => (UInt8.ofNat bh.1.h, bh.2)),
            r.remSeeds, r.remHashes, r.remEntries)) := by
  intro rl
  induction rl with
  | nil =>
    intro pos isHid seeds hashes digests _
    rw [spec_parse_runs]; simp [expandRuns, parseRuns]
  | cons c cs ih =>
    intro pos isHid seeds hashes digests hle
    rw [spec_sum_runs_cons] at hle
    have ih' := fun isHid seeds hashes digests =>
      ih (pos + c.toNat) isHid seeds hashes digests (by omega)
    rw [spec_parse_runs]
    simp only [List.length_cons, Nat.add_one_ne_zero, ite_false, List.drop_one, List.tail_cons,
      List.getElem!_cons_zero, spec_cover_eq, List.length_map, ih', List.map_cons, expandRuns]
    cases isHid with
    | true =>
      simp only [parseRuns, ite_true]
      by_cases hlt : hashes.length < (cover pos c.toNat).length
      · simp [hlt]
      · simp only [hlt, ite_false]
        rw [spec_hidden_blocks_eq _ _ (by simp; omega)]
        cases parseRuns (toCryptoOps V hashPad hashSeq pubOf sign) sid id (wcL wc) (pos + c.toNat)
          (expandRuns (!true) (cs.map (·.toNat))) seeds
          (hashes.drop (cover pos c.toNat).length) digests <;> simp
    | false =>
      rw [spec_block_salts_for_cover_eq V sid wc hwc _ _ (fun b hb => cover_fits (by omega) hb)]
      simp only [parseRuns, toCryptoOps_ggmLeft, toCryptoOps_ggmRight]
      cases hob : obtainBlockSeeds (gL V) (gR V) sid (wcL wc) (cover pos c.toNat) seeds with
      | none => simp
      | some r =>
        obtain ⟨bSeeds, remSeeds⟩ := r
        have hlen := obtainBlockSeeds_length _ _ _ _ _ _ _ _ hob
        have hsl := expandBlockSeeds_length (gL V) (gR V) sid pos c.toNat _ bSeeds
          (cover_validTiling _ _) hlen
        simp only [Option.map_some, hsl, ne_eq, not_true, or_false]
        by_cases hd : digests.length < c.toNat
        · simp [hd]
        · simp only [hd, ite_false]
          rw [spec_leaf_blocks_eq V sid _ _ (by simp [hsl]; omega)]
          cases parseRuns (toCryptoOps V hashPad hashSeq pubOf sign) sid id (wcL wc) (pos + c.toNat)
            (expandRuns (!false) (cs.map (·.toNat))) remSeeds hashes
            (digests.drop c.toNat) <;> simp [unitBlocks_heights, List.map_map, toCryptoOps]

/-! ## The Merkle stack -/

/-- A Lean stack (top first, `Nat` heights) as a Verus stack (top last, `u8` heights). -/
def stV (st : List (Nat × Hash)) : List (UInt8 × Hash) :=
  (st.map fun p => (UInt8.ofNat p.1, p.2)).reverse

theorem stV_cons (t : Nat) (l : Hash) (st : List (Nat × Hash)) :
    stV ((t, l) :: st) = stV st ++ [(UInt8.ofNat t, l)] := by simp [stV]

theorem spec_push_and_merge_eq : ∀ (st : List (Nat × Hash)) (h : Nat) (x : Hash),
    (∀ p ∈ st, p.1 ≤ 63) → h ≤ 63 →
    spec_push_and_merge V (stV st) (UInt8.ofNat h) x = stV (pushAndMerge V.spec_hash_node st h x)
      ∧ ∀ p ∈ pushAndMerge V.spec_hash_node st h x, p.1 ≤ 63 := by
  intro st
  induction st with
  | nil => intro h x _ hh; rw [spec_push_and_merge]; simp [stV, pushAndMerge, hh]
  | cons e st ih =>
    intro h x hst hh
    obtain ⟨t, l⟩ := e
    have ht : t ≤ 63 := hst (t, l) (by simp)
    have hst' : ∀ p ∈ st, p.1 ≤ 63 := fun p hp => hst p (by simp [hp])
    rw [spec_push_and_merge, stV_cons]
    have hcond : ((UInt8.ofNat t = UInt8.ofNat h ∧ UInt8.ofNat h < 63) ↔ (t = h ∧ h < 63)) := by
      rw [← UInt8.toNat_inj, UInt8.lt_iff_toNat_lt, u8_rt ht, u8_rt hh]; rfl
    simp only [List.length_append, List.length_singleton, Nat.add_one_ne_zero, ite_false,
      List.getLast!_eq_getLast?_getD, List.getLast?_concat, Option.getD_some,
      List.dropLast_concat, hcond, u8_rt hh]
    rw [pushAndMerge]
    by_cases hc : t = h ∧ h < 63
    · have := ih (h + 1) (V.spec_hash_node l x) hst' (by omega)
      simpa [hc] using this
    · have hc' : (t == h && decide (h < 63)) = false := by simpa using hc
      simp only [hc, hc', ite_false, Bool.false_eq_true]
      exact ⟨by simp [stV], fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hh
        · exact hst p hp⟩

theorem spec_feed_blocks_eq : ∀ (bl st : List (Nat × Hash)),
    (∀ p ∈ st, p.1 ≤ 63) → (∀ p ∈ bl, p.1 ≤ 63) →
    spec_feed_blocks V (stV st) (bl.map fun p => (UInt8.ofNat p.1, p.2))
        = stV (feedBlocks V.spec_hash_node st bl)
      ∧ ∀ p ∈ feedBlocks V.spec_hash_node st bl, p.1 ≤ 63 := by
  intro bl
  induction bl with
  | nil => intro st hst _; rw [spec_feed_blocks]; simpa [feedBlocks] using hst
  | cons e bl ih =>
    intro st hst hbl
    obtain ⟨h, x⟩ := e
    rw [spec_feed_blocks]
    simp only [List.map_cons, List.length_cons, Nat.add_one_ne_zero, ite_false, List.drop_one,
      List.tail_cons, List.getElem!_cons_zero, feedBlocks]
    obtain ⟨h1, h2⟩ := spec_push_and_merge_eq V st h x hst (hbl (h, x) (by simp))
    rw [h1]
    exact ih _ h2 (fun p hp => hbl p (by simp [hp]))

/-! ## The header -/

/-- The seed-mode conjunct of `spec_header_valid`. -/
def modeV (P : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) (n : Nat) : Bool :=
  match P.seed_mode with
  | .revealed => true
  | .prefix => P.seeds.length == (spec_peaks n).length
  | .looseStep =>
    P.seeds.length == 1
    && P.digests.length == 1
    && if n = 1 then
        !P.first_hidden
          && P.run_lengths.length == 1
          && P.run_lengths[0]! == 1
          && P.hashes.length == 0
      else
        P.first_hidden
          && P.run_lengths.length == 2
          && decide ((P.run_lengths[0]!.toNat : Int) = (n : Int) - 1)
          && P.run_lengths[1]! == 1

theorem spec_header_valid_iff (P : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) :
    spec_header_valid V P = true ↔
      (headerChecksOk (toCryptoOps V hashPad hashSeq pubOf sign) (toLean P) = true
        ∧ P.digests.length = spec_revealed_total P.first_hidden P.run_lengths
        ∧ modeV P (2 ^ P.height.toNat - P.unwritten.toNat) = true) := by
  have hn : spec_leaf_span P.height P.unwritten = 2 ^ P.height.toNat - P.unwritten.toNat := by
    simp [spec_leaf_span, pow2_eq]
  have hmode : spec_header_valid V P =
      (V.valid_public_key P.author
        && spec_tree_bounds P.height P.unwritten
        && P.height.toNat == spec_tree_height (spec_leaf_span P.height P.unwritten)
        && (P.pad.isSome == decide (P.unwritten > 0))
        && (decide (P.run_lengths.length ≥ 1)
          && ((List.range P.run_lengths.length).all fun i => decide (P.run_lengths[i]! ≥ 1))
          && spec_sum_runs P.run_lengths == spec_leaf_span P.height P.unwritten
          && decide (P.digests.length ≥ 1)
          && P.digests.length == spec_revealed_total P.first_hidden P.run_lengths
          && modeV P (spec_leaf_span P.height P.unwritten))) := rfl
  rw [hmode, hn, range_all_getElem! (fun c : UInt64 => decide (c ≥ 1))]
  simp only [headerChecksOk, toLean, toCryptoOps, spec_tree_bounds, pow2_eq, spec_tree_height_eq,
    spec_sum_runs_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have e1 : P.height < 64 ↔ P.height.toNat < 64 := UInt8.lt_iff_toNat_lt
  have e2 : decide (P.unwritten > 0) = (P.unwritten.toNat != 0) := by
    have : P.unwritten > 0 ↔ P.unwritten.toNat ≠ 0 := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; simp; omega
    by_cases h0 : P.unwritten.toNat = 0 <;> simp [this, h0]
  have e3 : (P.run_lengths.all fun c => decide (c ≥ 1))
      = ((P.run_lengths.map (·.toNat)).all fun c => decide (1 ≤ c)) := by
    rw [List.all_map]; rfl
  have e4 : ∀ {α : Type} (l : List α), l.length ≥ 1 ↔ (!l.isEmpty) = true := by
    intro α l; cases l <;> simp
  simp only [e1, e2, e3, e4, List.isEmpty_map, and_assoc]
  constructor
  · rintro ⟨a, b, c, d, e, f, g, h, i, j, k⟩; exact ⟨a, decide_eq_true b, decide_eq_true c, d, f, g, h, i, e, j, k⟩
  · rintro ⟨a, b, c, d, f, g, h, i, e, j, k⟩; exact ⟨a, of_decide_eq_true b, of_decide_eq_true c, d, e, f, g, h, i, j, k⟩

theorem mode_iff (P : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig)
    (hn1 : 1 ≤ 2 ^ P.height.toNat - P.unwritten.toNat) :
    modeV P (2 ^ P.height.toNat - P.unwritten.toNat) = true
      ↔ (wideCoverForProof (toLean P)).isSome = true := by
  obtain ⟨author, seq_id, height, unwritten, pad, fh, rl, mode, seeds, hashes, digests, sig⟩ := P
  unfold modeV wideCoverForProof
  simp only [toLean] at hn1 ⊢
  cases mode with
  | revealed => simp
  | «prefix» =>
    simp only [spec_peaks, peaks, spec_cover_eq, List.length_map]
    by_cases h : (seeds.length == (cover 0 (2 ^ height.toNat - unwritten.toNat)).length) = true <;>
      simp [h]
  | looseStep =>
    rcases seeds with _ | ⟨s, _ | ⟨s2, ss⟩⟩
    · simp
    · rcases rl with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;>
        by_cases hn : 2 ^ height.toNat - unwritten.toNat = 1 <;> simp [hn]
      · intro _ _ _; exact u64_one a
      · intro _
        have : ((a.toNat : Int) = ↑(2 ^ height.toNat - unwritten.toNat) - 1)
            ↔ a.toNat = 2 ^ height.toNat - unwritten.toNat - 1 := by omega
        rw [u64_one, this, and_assoc]
    · simp

theorem ite_some_none_eq {α : Type} {c : Prop} [Decidable c] {a b : α}
    (h : (if c then some a else none) = some b) : a = b := by
  by_cases hc : c
  · simpa [hc] using h
  · simp [hc] at h

theorem rem_nonempty_iff (a : List Seed) (b : List Hash) (c : List Digest) :
    (!a.isEmpty || !b.isEmpty || !c.isEmpty) = true ↔ (a.length ≠ 0 ∨ b.length ≠ 0 ∨ c.length ≠ 0) := by
  cases a <;> cases b <;> cases c <;> simp

theorem unwrittenBlocks_heights (pad : Option Seed) (n u : Nat) (hle : n + u ≤ 2 ^ 63) :
    ∀ bh ∈ unwrittenBlocks (toCryptoOps V hashPad hashSeq pubOf sign) pad n u, bh.1.h ≤ 63 := by
  intro bh hbh
  cases pad with
  | none => simp [unwrittenBlocks] at hbh
  | some s =>
    simp only [unwrittenBlocks, List.mem_map] at hbh
    obtain ⟨b, hb, rfl⟩ := hbh
    exact (cover_fits hle hb).1

theorem mode_wc (P : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig)
    (hn1 : 1 ≤ 2 ^ P.height.toNat - P.unwritten.toNat)
    (hn63 : 2 ^ P.height.toNat - P.unwritten.toNat ≤ 2 ^ 63)
    (w : Option (List (Peak × Seed))) (i : List Seed)
    (h : wideCoverForProof (toLean P) = some (w, i)) :
    ∃ wc, WcFits wc ∧ w = wcL wc ∧ spec_covering_seeds P = wcV wc ∧
      i = (match P.seed_mode with
        | .revealed => P.seeds
        | .prefix | .looseStep => []) := by
  obtain ⟨author, seq_id, height, unwritten, pad, fh, rl, mode, seeds, hashes, digests, sig⟩ := P
  unfold wideCoverForProof at h
  simp only [toLean] at hn1 hn63 h ⊢
  cases mode with
  | revealed =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨none, fun p hp => (by cases hp), rfl, by simp [spec_covering_seeds, wcV], rfl⟩
  | «prefix» =>
    have h := ite_some_none_eq h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨some (peaks (2 ^ height.toNat - unwritten.toNat), seeds), ?_, rfl, ?_, rfl⟩
      · intro p hp b hb
        cases hp
        exact cover_fits (pos := 0) (by omega) hb
      · simp [spec_covering_seeds, wcV, spec_peaks, peaks, spec_cover_eq, spec_leaf_span, pow2_eq]
  | looseStep =>
    rcases seeds with _ | ⟨s, _ | ⟨s2, ss⟩⟩
    · simp at h
    · have h := ite_some_none_eq h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨some ([stepBlock (2 ^ height.toNat - unwritten.toNat)], [s]), ?_, rfl, ?_, rfl⟩
        · intro p hp b hb
          cases hp
          rw [List.mem_singleton] at hb
          subst hb
          exact stepBlock_fits hn1 hn63
        · simp [spec_covering_seeds, wcV, spec_step_block_eq, spec_leaf_span, pow2_eq]
    · simp at h

/-! ## The final stack check -/

theorem finish_eq (domain : Domain) (P : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig)
    (blocks : List (Nat × Hash)) (hbl : ∀ p ∈ blocks, p.1 ≤ 63) {R : Type} (rev : R) :
    (let final_stack := spec_feed_blocks V [] (blocks.map fun p => (UInt8.ofNat p.1, p.2))
     if final_stack.length = 1 ∧ final_stack[0]!.1 = P.height then
       if V.valid_signature P.author
           (V.spec_hash_sign domain final_stack[0]!.2 P.seq_id P.height) P.signature then
         some final_stack[0]!.2
       else none
     else none)
    = (match feedBlocks V.spec_hash_node [] blocks with
       | [(topH, root)] =>
         if topH == P.height.toNat &&
             V.valid_signature P.author
               (V.spec_hash_sign domain root P.seq_id (UInt8.ofNat P.height.toNat)) P.signature then
           some (root, rev)
         else none
       | _ => none).map Prod.fst := by
  obtain ⟨h1, h2⟩ := spec_feed_blocks_eq V blocks [] (by simp) hbl
  have h1' : spec_feed_blocks V [] (blocks.map fun p => (UInt8.ofNat p.1, p.2))
      = stV (feedBlocks V.spec_hash_node [] blocks) := h1
  simp only [h1']
  generalize feedBlocks V.spec_hash_node [] blocks = fs at h2 ⊢
  rcases fs with _ | ⟨⟨t, r⟩, _ | ⟨e2, rest⟩⟩
  · simp [stV]
  · have ht : t ≤ 63 := h2 (t, r) (by simp)
    have hc : UInt8.ofNat t = P.height ↔ t = P.height.toNat := by
      constructor
      · intro h; rw [← h, u8_rt ht]
      · intro h; rw [h, UInt8.ofNat_toNat]
    by_cases hth : t = P.height.toNat <;>
      by_cases hsig : V.valid_signature P.author
        (V.spec_hash_sign domain r P.seq_id P.height) P.signature = true <;>
      simp [stV, hc, hth, hsig, UInt8.ofNat_toNat]
  · simp [stV]

end Ops

/-! ## Facts about the Lean verifier under any hash functions -/

section Generic

variable {DigestRef : Type} (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)

omit [Inhabited Digest] [Inhabited Hash] [Inhabited Seed]

theorem le_sumLengths {c : Nat} {rl : List Nat} (hc : c ∈ rl) : c ≤ sumLengths rl := by
  induction rl with
  | nil => cases hc
  | cons d ds ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · simp [sumLengths]
    · have := ih hc; simp [sumLengths]; omega

theorem headerChecksOk_bounds (p : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (h : headerChecksOk ops p = true) :
    p.height < 64 ∧ p.unwritten < 2 ^ 63 ∧ 1 ≤ 2 ^ p.height - p.unwritten ∧
      2 ^ p.height - p.unwritten ≤ 2 ^ 63 ∧ ∀ c ∈ p.runLengths, c ≤ 2 ^ 63 := by
  rcases headerChecksOk_unpack ops p h with ⟨_, hh, hu, _, _, hsum, _⟩
  have hpow : 2 ^ p.height ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨hh, by omega, by omega, by omega, fun c hc => ?_⟩
  have := le_sumLengths hc
  omega

theorem verifyProofDetail_some (domain : Domain) (p : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (h : verifyProofDetail ops domain p resolve = some (root, revealed)) :
    headerChecksOk ops p = true ∧ ∃ wc init parsed, wideCoverForProof p = some (wc, init) ∧
      parseRuns ops p.seqId resolve wc 0 (expandRuns p.firstHidden p.runLengths) init p.hashes
        p.entries = some parsed ∧ parsed.revealed = revealed := by
  unfold verifyProofDetail at h
  cases hhdr : headerChecksOk ops p with
  | false => simp [hhdr] at h
  | true =>
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hwc : wideCoverForProof p with
    | none => simp [hwc] at h
    | some wcPair =>
      rcases wcPair with ⟨wc, init⟩
      simp only [hwc] at h
      cases hpr : parseRuns ops p.seqId resolve wc 0
          (expandRuns p.firstHidden p.runLengths) init p.hashes p.entries with
      | none => simp [hpr] at h
      | some parsed =>
        simp only [hpr] at h
        refine ⟨rfl, wc, init, parsed, rfl, hpr, ?_⟩
        split at h
        · cases h
        · split at h
          · split at h
            · injection h with h; injection h
            · cases h
          · cases h

theorem parseRuns_heights (sid : SeqId) (resolve : DigestRef → Digest)
    (wc : Option (List (Peak × Seed))) (pos : Nat) (isHid : Bool) (rl : List Nat)
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (r : ParseResult Hash DigestRef Seed)
    (h : parseRuns ops sid resolve wc pos (expandRuns isHid rl) seeds hashes entries = some r)
    (hle : pos + sumLengths rl ≤ 2 ^ 63) : ∀ bh ∈ r.blocks, bh.1.h ≤ 63 := by
  intro bh hbh
  have hvt := (parseRuns_validTiling ops sid resolve wc pos _ seeds hashes entries r h).1
  rw [sumLengths_expandRuns] at hvt
  have hm := hvt.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hbh)
  have := hm.2.2
  dsimp [Peak.endExcl, Peak.size] at this
  exact pow_le_63 (by omega)

theorem parseRuns_entries_length (sid : SeqId) (resolve : DigestRef → Digest)
    (wc : Option (List (Peak × Seed))) :
    ∀ (rl : List UInt64) (pos : Nat) (isHid : Bool) (seeds : List Seed) (hashes : List Hash)
      (entries : List DigestRef) (r : ParseResult Hash DigestRef Seed),
      parseRuns ops sid resolve wc pos (expandRuns isHid (rl.map (·.toNat))) seeds hashes entries
        = some r →
      entries.length = spec_revealed_total isHid rl + r.remEntries.length := by
  intro rl
  induction rl with
  | nil =>
    intro pos isHid seeds hashes entries r h
    simp only [List.map_nil, expandRuns, parseRuns, Option.some.injEq] at h
    subst h
    simp [spec_revealed_total_nil]
  | cons c cs ih =>
    intro pos isHid seeds hashes entries r h
    rw [spec_revealed_total_cons]
    cases isHid with
    | true =>
      simp only [List.map_cons, expandRuns, parseRuns] at h
      split at h
      · cases h
      · split at h
        · cases h
        · next tail htail =>
          injection h with h; subst h
          have := ih _ _ _ _ _ _ htail
          simpa using this
    | false =>
      simp only [List.map_cons, expandRuns, parseRuns] at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · next tail htail =>
            injection h with h; subst h
            have := ih _ _ _ _ _ _ htail
            simp at this ⊢
            omega

theorem unitBlocks_map {α β : Type} (f : α → β) (pos : Nat) (xs : List α) :
    unitBlocks pos (xs.map f) = (unitBlocks pos xs).map (fun x => (x.1, f x.2)) := by
  induction xs generalizing pos with
  | nil => rfl
  | cons x xs ih => simp [unitBlocks, ih]

theorem parseRuns_resolve (sid : SeqId) (resolve : DigestRef → Digest)
    (wc : Option (List (Peak × Seed))) :
    ∀ (runs : List (Bool × Nat)) (pos : Nat) (seeds : List Seed) (hashes : List Hash)
      (entries : List DigestRef),
      parseRuns ops sid id wc pos runs seeds hashes (entries.map resolve)
        = (parseRuns ops sid resolve wc pos runs seeds hashes entries).map
            (fun r => ⟨r.blocks, r.revealed.map (fun t => (t.1, resolve t.2.1, t.2.2)),
              r.revealedCover, r.remSeeds, r.remHashes, r.remEntries.map resolve⟩) := by
  intro runs
  induction runs with
  | nil => intro pos seeds hashes entries; simp [parseRuns]
  | cons run runs ih =>
    intro pos seeds hashes entries
    obtain ⟨isHid, c⟩ := run
    cases isHid with
    | true =>
      simp only [parseRuns, ih]
      split
      · rfl
      · cases parseRuns ops sid resolve wc (pos + c) runs seeds
          (hashes.drop (cover pos c).length) entries <;> simp
    | false =>
      simp only [parseRuns, List.length_map, ← List.map_take, ← List.map_drop, ih]
      cases obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wc (cover pos c) seeds with
      | none => rfl
      | some r =>
        obtain ⟨bSeeds, remSeeds⟩ := r
        simp only
        split
        · rfl
        · cases parseRuns ops sid resolve wc (pos + c) runs remSeeds hashes (entries.drop c) <;>
            simp [-List.map_take, List.zip_map_left, unitBlocks_map, List.map_map,
              Function.comp_def]

theorem spec_revealed_pairs_nil {R : Type} [Inhabited R] (pos : Nat) (isHid : Bool)
    (entries : List R) : spec_revealed_pairs pos isHid [] entries = [] := by
  rw [spec_revealed_pairs]; simp

theorem spec_revealed_pairs_cons {R : Type} [Inhabited R] (pos : Nat) (isHid : Bool)
    (c : UInt64) (cs : List UInt64) (entries : List R) :
    spec_revealed_pairs pos isHid (c :: cs) entries
      = if isHid then spec_revealed_pairs (pos + c.toNat) (!isHid) cs entries
        else ((List.range c.toNat).map fun i => (UInt64.ofNat (pos + i), entries[i]!))
          ++ spec_revealed_pairs (pos + c.toNat) (!isHid) cs (entries.drop c.toNat) := by
  rw [spec_revealed_pairs]; simp

theorem unitBlocks_revealed {R : Type} [Inhabited R] :
    ∀ (c pos : Nat) (es : List R) (salts : List Seed), c ≤ es.length → salts.length = c →
      ((unitBlocks pos ((es.take c).zip salts)).map (fun x => (x.1.p, x.2.1, x.2.2))).map
          (fun t => (UInt64.ofNat t.1, t.2.1))
        = (List.range c).map fun i => (UInt64.ofNat (pos + i), es[i]!) := by
  intro c
  induction c with
  | zero => intro pos es salts _ hs; simp [unitBlocks]
  | succ c ih =>
    intro pos es salts hc hs
    cases es with
    | nil => simp at hc
    | cons e es =>
      cases salts with
      | nil => simp at hs
      | cons s salts =>
        have := ih (pos + 1) es salts (by simpa using hc) (by simpa using hs)
        simp only [List.take_succ_cons, List.zip_cons_cons, unitBlocks, List.map_cons, this,
          List.range_succ_eq_map, List.map_map]
        simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1, -UInt64.ofNat_add]

theorem parseRuns_revealed_pairs [Inhabited DigestRef] (sid : SeqId) (resolve : DigestRef → Digest)
    (wc : Option (List (Peak × Seed))) :
    ∀ (rl : List Nat) (pos : Nat) (isHid : Bool) (seeds : List Seed) (hashes : List Hash)
      (entries : List DigestRef) (r : ParseResult Hash DigestRef Seed),
      (∀ c ∈ rl, c < 2 ^ 64) →
      parseRuns ops sid resolve wc pos (expandRuns isHid rl) seeds hashes entries = some r →
      r.revealed.map (fun t => (UInt64.ofNat t.1, t.2.1))
        = spec_revealed_pairs pos isHid (rl.map UInt64.ofNat) entries := by
  intro rl
  induction rl with
  | nil =>
    intro pos isHid seeds hashes entries r _ h
    simp only [expandRuns, parseRuns, Option.some.injEq] at h
    subst h
    simp [spec_revealed_pairs_nil]
  | cons c cs ih =>
    intro pos isHid seeds hashes entries r hfit h
    have hc : (UInt64.ofNat c).toNat = c := u64_rt (hfit c (by simp))
    have hfit' : ∀ c ∈ cs, c < 2 ^ 64 := fun d hd => hfit d (by simp [hd])
    rw [List.map_cons, spec_revealed_pairs_cons, hc]
    cases isHid with
    | true =>
      simp only [expandRuns, parseRuns] at h
      split at h
      · cases h
      · split at h
        · cases h
        · next tail htail =>
          injection h with h; subst h
          have := ih _ _ _ _ _ _ hfit' htail
          simpa using this
    | false =>
      simp only [expandRuns, parseRuns] at h
      split at h
      · cases h
      · next bSeeds remSeeds hob =>
        split at h
        · cases h
        · next hlen =>
          split at h
          · cases h
          · next tail htail =>
            injection h with h; subst h
            have hbl := obtainBlockSeeds_length _ _ _ _ _ _ _ _ hob
            have hsl := expandBlockSeeds_length ops.ggmLeft ops.ggmRight sid pos c _ bSeeds
              (cover_validTiling _ _) hbl
            have := ih _ _ _ _ _ _ hfit' htail
            simp only [List.map_append, this, Bool.false_eq_true, ite_false]
            rw [unitBlocks_revealed c pos entries _ (by omega) hsl]

end Generic

/-! ## Results -/

/-- **The two verifiers agree.** For every Verus proof value `P`, the Lean verifier run on the
    corresponding Lean proof, with the corresponding hash functions, accepts exactly when the
    transcribed Verus specification accepts `P`, and computes the same root. -/
theorem spec_verify_proof_eq
    (V : VerusOps Domain Digest Hash Seed SeqId PubKey Sig)
    (hashPad : Seed → Nat → Seed) (hashSeq : Seed → SeqId)
    (pubOf : PrivKey → PubKey) (sign : PrivKey → Hash → Sig)
    (domain : Domain) (P : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) :
    (verifyProofDetail (toCryptoOps V hashPad hashSeq pubOf sign) domain (toLean P) id).map Prod.fst
      = spec_verify_proof V domain P := by
  by_cases hv : spec_header_valid V P = true
  · obtain ⟨hhdr, htot, hmode⟩ := (spec_header_valid_iff V hashPad hashSeq pubOf sign P).mp hv
    have hb := headerChecksOk_bounds _ _ hhdr
    have hu := (headerChecksOk_unpack _ _ hhdr).2.2.1
    simp only [toLean] at hb hu
    have hsum : spec_sum_runs P.run_lengths = 2 ^ P.height.toNat - P.unwritten.toNat := by
      rw [spec_sum_runs_eq]
      exact (headerChecksOk_unpack _ _ hhdr).2.2.2.2.2.1
    have hn : spec_leaf_span P.height P.unwritten = 2 ^ P.height.toNat - P.unwritten.toNat := by
      simp [spec_leaf_span, pow2_eq]
    have hpow : 2 ^ P.height.toNat ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) (by omega)
    have hsome := (mode_iff P hb.2.2.1).mp hmode
    cases hwc : wideCoverForProof (toLean P) with
    | none => simp [hwc] at hsome
    | some wi =>
      obtain ⟨w, i⟩ := wi
      obtain ⟨wc, hfit, rfl, hcs, rfl⟩ := mode_wc P hb.2.2.1 hb.2.2.2.1 w i hwc
      unfold spec_verify_proof verifyProofDetail
      simp only [hv, hhdr, hwc, hcs, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [spec_parse_runs_eq V hashPad hashSeq pubOf sign P.seq_id wc hfit P.run_lengths 0 _ _ _ _
        (by omega)]
      simp only [toLean, rem_nonempty_iff]
      generalize hpr : parseRuns _ _ _ _ _ _ _ _ _ = pr
      cases pr with
      | none => rfl
      | some parsed =>
        have hh := parseRuns_heights _ _ _ _ _ _ _ _ _ _ _ hpr
          (by rw [← spec_sum_runs_eq]; omega)
        simp only [Option.map_some]
        by_cases hrem : parsed.remSeeds.length ≠ 0 ∨ parsed.remHashes.length ≠ 0
            ∨ parsed.remEntries.length ≠ 0
        · simp only [hrem, ite_true]; rfl
        · simp only [hrem, ite_false]
          rw [hn, spec_cover_eq, spec_unwritten_blocks_eq V hashPad hashSeq pubOf sign,
            ← List.map_append]
          have hall : ∀ p ∈ (parsed.blocks ++ unwrittenBlocks (toCryptoOps V hashPad hashSeq pubOf sign)
              P.pad (2 ^ P.height.toNat - P.unwritten.toNat) P.unwritten.toNat).map
              (fun bh => (bh.1.h, bh.2)), p.1 ≤ 63 := by
            intro p hp
            simp only [List.mem_map, List.mem_append] at hp
            obtain ⟨bh, hbh | hbh, rfl⟩ := hp
            · exact hh bh hbh
            · exact unwrittenBlocks_heights V hashPad hashSeq pubOf sign _ _ _ (by omega) bh hbh
          have := finish_eq V domain P _ hall parsed.revealed
          rw [List.map_map] at this
          exact this.symm
  · have hV : spec_verify_proof V domain P = none := by unfold spec_verify_proof; simp [hv]
    rw [hV]
    unfold verifyProofDetail
    cases hhdr : headerChecksOk (toCryptoOps V hashPad hashSeq pubOf sign) (toLean P) with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases hwc : wideCoverForProof (toLean P) with
      | none => simp
      | some wi =>
        obtain ⟨w, i⟩ := wi
        simp only
        cases hpr : parseRuns (toCryptoOps V hashPad hashSeq pubOf sign) (toLean P).seqId id w 0
            (expandRuns (toLean P).firstHidden (toLean P).runLengths) i (toLean P).hashes
            (toLean P).entries with
        | none => simp
        | some parsed =>
          by_cases hre : parsed.remEntries = []
          · exfalso; apply hv
            have hb := headerChecksOk_bounds _ _ hhdr
            refine (spec_header_valid_iff V hashPad hashSeq pubOf sign P).mpr
              ⟨hhdr, ?_, (mode_iff P hb.2.2.1).mpr (by simp [hwc])⟩
            have := parseRuns_entries_length _ _ _ _ P.run_lengths _ _ _ _ _ _ hpr
            simpa [hre, toLean] using this
          · simp [hre]

/-- The Boolean forms agree. -/
theorem peak_proof_accepted_eq
    (V : VerusOps Domain Digest Hash Seed SeqId PubKey Sig)
    (hashPad : Seed → Nat → Seed) (hashSeq : Seed → SeqId)
    (pubOf : PrivKey → PubKey) (sign : PrivKey → Hash → Sig)
    (domain : Domain) (P : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) :
    verifyProof (toCryptoOps V hashPad hashSeq pubOf sign) domain (toLean P) id
      = peak_proof_accepted V domain P := by
  simp [verifyProof, peak_proof_accepted, ← spec_verify_proof_eq V hashPad hashSeq pubOf sign]

/-- **Nothing is lost by comparing on Verus values only.** A proof the Lean verifier accepts,
    under any hash functions, has numbers that fit the Verus field types. -/
theorem verifyProofDetail_fits {DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (p : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (h : (verifyProofDetail ops domain p resolve).isSome = true) :
    p.height < 64 ∧ p.unwritten < 2 ^ 63 ∧ ∀ c ∈ p.runLengths, c ≤ 2 ^ 63 := by
  cases hv : verifyProofDetail ops domain p resolve with
  | none => simp [hv] at h
  | some res =>
    obtain ⟨root, revealed⟩ := res
    have hb := headerChecksOk_bounds ops p (verifyProofDetail_some ops domain p resolve root revealed hv).1
    exact ⟨hb.1, hb.2.1, hb.2.2.2.2⟩

/-- A Lean proof whose numbers fit the Verus field types is the image of a Verus proof. -/
theorem toLean_ofLean (p : PeakProof PubKey SeqId Seed Hash Digest Sig)
    (hh : p.height < 2 ^ 8) (hu : p.unwritten < 2 ^ 64) (hr : ∀ c ∈ p.runLengths, c < 2 ^ 64) :
    toLean (ofLean p) = p := by
  have h8 : (UInt8.ofNat p.height).toNat = p.height := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt hh
  have hm : List.map (fun x => x.toNat) (List.map UInt64.ofNat p.runLengths) = p.runLengths := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id p.runLengths]
    exact List.map_congr_left (fun c hc => u64_rt (hr c hc))
  cases p
  simp only [toLean, ofLean] at h8 hm ⊢
  rw [h8, hm, u64_rt hu]

/-- **Resolving entries first changes nothing.** The Lean verifier applies `resolve` to each
    entry as it hashes it; Verus resolves all entries before the specification runs. -/
theorem verifyProofDetail_resolve {DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (p : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) :
    (verifyProofDetail ops domain p resolve).map Prod.fst
      = (verifyProofDetail ops domain { p with entries := p.entries.map resolve } id).map Prod.fst := by
  unfold verifyProofDetail
  have hhdr : headerChecksOk ops { p with entries := p.entries.map resolve } = headerChecksOk ops p := by
    simp [headerChecksOk]
  have hwc : wideCoverForProof { p with entries := p.entries.map resolve } = wideCoverForProof p := by
    simp [wideCoverForProof]
  rw [hhdr, hwc]
  split
  · rfl
  · cases wideCoverForProof p with
    | none => rfl
    | some wcPair =>
      obtain ⟨wc, init⟩ := wcPair
      simp only [parseRuns_resolve]
      cases parseRuns ops p.seqId resolve wc 0 (expandRuns p.firstHidden p.runLengths) init
          p.hashes p.entries with
      | none => rfl
      | some parsed =>
        simp only [Option.map_some, List.isEmpty_map]
        split
        · rfl
        · split
          · split <;> rfl
          · rfl

/-- **The revealed leaves agree.** When the Lean verifier accepts, the `(index, entry)` pairs it
    returns are the Verus `spec_proof_revealed_pairs` of the proof. -/
theorem revealed_eq_spec_revealed_pairs {DigestRef : Type} [Inhabited DigestRef]
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (p : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (h : verifyProofDetail ops domain p resolve = some (root, revealed)) :
    revealed.map (fun t => (UInt64.ofNat t.1, t.2.1))
      = spec_revealed_pairs 0 p.firstHidden (p.runLengths.map UInt64.ofNat) p.entries := by
  obtain ⟨hhdr, wc, init, parsed, _, hpr, rfl⟩ := verifyProofDetail_some ops domain p resolve root _ h
  have hb := headerChecksOk_bounds ops p hhdr
  exact parseRuns_revealed_pairs ops p.seqId resolve wc p.runLengths 0 p.firstHidden init p.hashes
    p.entries parsed (fun c hc => by have := hb.2.2.2.2 c hc; omega) hpr

end TwinPeaks.VerusSpec
