/-
  GGM binary seed tree, `deriveSubseed`, bounded-stack block salt streaming,
  wide-seed vs. sub-block seed equivalence, and symbolic redaction secrecy (§3.2, §5, §9.2).
-/
import TwinPeaks.Impl.Blocks

namespace TwinPeaks

/-- Top-down `O(hAnc - hSub)` GGM sub-block seed derivation (§3.2 `derive_subseed`). Every
    child step binds the sequence ID `sid` (`seed || seq_id || BE1(child_h) || BE8(child_p)`). -/
def deriveSubseed {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (hAnc pAnc : Nat) (sAnc : Seed) (hSub pSub : Nat) : Seed :=
  if hAnc ≤ hSub then sAnc
  else
    let c := hAnc - 1
    let mid := pAnc + 2 ^ c
    if pSub < mid then
      deriveSubseed ggmLeft ggmRight sid c pAnc (ggmLeft sAnc sid c pAnc) hSub pSub
    else
      deriveSubseed ggmLeft ggmRight sid c mid (ggmRight sAnc sid c mid) hSub pSub
termination_by hAnc - hSub

/-- Stream all `2^h` leaf salts of block `(h, p)` left-to-right (§3.2, §5). -/
def streamBlockSalts {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId) :
    Nat → Nat → Seed → List Seed
  | 0, _, s => [s]
  | c + 1, p, s =>
    let mid := p + 2 ^ c
    streamBlockSalts ggmLeft ggmRight sid c p (ggmLeft s sid c p) ++
      streamBlockSalts ggmLeft ggmRight sid c mid (ggmRight s sid c mid)

theorem streamBlockSalts_length {Seed SeqId : Type}
    (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId) (h p : Nat) (s : Seed) :
    (streamBlockSalts ggmLeft ggmRight sid h p s).length = 2 ^ h := by
  induction h generalizing p s with
  | zero => rfl
  | succ c ih =>
    simp only [streamBlockSalts, List.length_append, ih, Nat.pow_succ]
    omega

/-- The `i`-th streamed salt of `(h, p)` (`i < 2^h`) equals `deriveSubseed ... h p s 0 (p + i)`. -/
theorem streamBlockSalts_getElem {Seed SeqId : Type}
    (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId) (h p : Nat) (s : Seed)
    (i : Nat) (hi : i < 2 ^ h) :
    (streamBlockSalts ggmLeft ggmRight sid h p s)[i]'(by rw [streamBlockSalts_length]; exact hi) =
      deriveSubseed ggmLeft ggmRight sid h p s 0 (p + i) := by
  induction h generalizing p s i with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    dsimp [streamBlockSalts]
    rw [deriveSubseed.eq_def]
    simp only [Nat.le_refl, ↓reduceIte]
    rfl
  | succ c ih =>
    simp only [streamBlockSalts]
    rw [deriveSubseed.eq_def]
    have hnot : ¬ (c + 1 ≤ 0) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hlt : i < 2 ^ c
    · have hp_lt : p + i < p + 2 ^ c := by omega
      simp only [hp_lt, ↓reduceIte]
      rw [List.getElem_append_left (by rw [streamBlockSalts_length]; exact hlt)]
      exact ih p (ggmLeft s sid c p) i hlt
    · have hp_ge : ¬ (p + i < p + 2 ^ c) := by omega
      simp only [hp_ge, ↓reduceIte]
      have hlenL : (streamBlockSalts ggmLeft ggmRight sid c p (ggmLeft s sid c p)).length = 2 ^ c :=
        streamBlockSalts_length ..
      rw [List.getElem_append_right (by rw [hlenL]; omega)]
      simp only [hlenL]
      have hi' : i - 2 ^ c < 2 ^ c := by rw [Nat.pow_succ] at hi; omega
      have heq : (p + 2 ^ c) + (i - 2 ^ c) = p + i := by omega
      rw [ih (p + 2 ^ c) (ggmRight s sid c (p + 2 ^ c)) (i - 2 ^ c) hi', heq]

/-- **Transitivity of `deriveSubseed` (Wide-Seed Equivalence):**
    For aligned nested sub-blocks `sub ⊆ mid ⊆ anc` (`sub.h ≤ mid.h ≤ anc.h`), deriving from
    `anc` to `mid` and then from `mid` to `sub` yields the exact same seed as deriving
    directly from `anc` to `sub`. -/
theorem deriveSubseed_trans {Seed SeqId : Type}
    (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (anc mid sub : Peak) (sAnc : Seed)
    (hal_anc : anc.Aligned) (hal_mid : mid.Aligned)
    (hh₁ : sub.h ≤ mid.h) (hh₂ : mid.h ≤ anc.h)
    (hsub₁ : Peak.SubsetOf sub mid) (hsub₂ : Peak.SubsetOf mid anc) :
    deriveSubseed ggmLeft ggmRight sid mid.h mid.p
        (deriveSubseed ggmLeft ggmRight sid anc.h anc.p sAnc mid.h mid.p)
        sub.h sub.p =
      deriveSubseed ggmLeft ggmRight sid anc.h anc.p sAnc sub.h sub.p := by
  by_cases h_eq : anc.h ≤ mid.h
  · have hh_eq : anc.h = mid.h := by omega
    have hsize_eq : anc.size = mid.size := by dsimp [Peak.size]; rw [hh_eq]
    have hp_eq : anc.p = mid.p := by
      dsimp [Peak.SubsetOf, Peak.endExcl] at hsub₂
      omega
    rw [hh_eq, hp_eq]
    rw [deriveSubseed.eq_def (hAnc := mid.h) (hSub := mid.h)]
    simp
  · obtain ⟨c, hc⟩ : ∃ c, anc.h = c + 1 := ⟨anc.h - 1, by omega⟩
    have hc_ge : mid.h ≤ c := by omega
    have hsub_lt : ¬ (c + 1 ≤ sub.h) := by omega
    have hmid_lt : ¬ (c + 1 ≤ mid.h) := by omega
    rw [hc]
    rw [deriveSubseed.eq_def (hAnc := c + 1) (hSub := mid.h)]
    rw [deriveSubseed.eq_def (hAnc := c + 1) (hSub := sub.h)]
    simp only [hmid_lt, hsub_lt, ↓reduceIte, Nat.add_sub_cancel]
    let leftChild : Peak := ⟨c, anc.p⟩
    have hleft_al : leftChild.Aligned :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 (show c ≤ anc.h by omega)) hal_anc
    have hsub_pos : 0 < sub.size := sub.size_pos
    have hmid_pos : 0 < mid.size := mid.size_pos
    by_cases hleft : mid.p < anc.p + 2 ^ c
    · rcases aligned_disjoint_or_subset mid leftChild hal_mid hleft_al hc_ge with
        hd1 | hd2 | hmid_in_left
      · dsimp [leftChild, Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub₂ hd1 hmid_pos
        omega
      · dsimp [leftChild, Peak.endExcl, Peak.size] at hd2; omega
      · have hsub_left : sub.p < anc.p + 2 ^ c := by
          dsimp [leftChild, Peak.SubsetOf, Peak.endExcl, Peak.size] at hmid_in_left hsub₁ hsub_pos
          omega
        simp only [hleft, hsub_left, ↓reduceIte]
        exact deriveSubseed_trans ggmLeft ggmRight sid leftChild mid sub
          (ggmLeft sAnc sid c anc.p) hleft_al hal_mid hh₁ hc_ge hsub₁ hmid_in_left
    · let rightChild : Peak := ⟨c, anc.p + 2 ^ c⟩
      have hright_al : rightChild.Aligned := by
        dsimp [rightChild, Peak.Aligned, Peak.size]
        exact Nat.dvd_add hleft_al (Nat.dvd_refl _)
      have hmid_in_right : Peak.SubsetOf mid rightChild := by
        dsimp [rightChild, Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub₂ ⊢
        rw [hc, Nat.pow_succ] at hsub₂
        omega
      have hsub_right : ¬ (sub.p < anc.p + 2 ^ c) := by
        dsimp [Peak.SubsetOf] at hsub₁
        omega
      simp only [hleft, hsub_right, ↓reduceIte]
      exact deriveSubseed_trans ggmLeft ggmRight sid rightChild mid sub
        (ggmRight sAnc sid c (anc.p + 2 ^ c)) hright_al hal_mid hh₁ hc_ge hsub₁ hmid_in_right
termination_by anc.h - mid.h

/-! ### Symbolic GGM Redaction Confidentiality (§9.2) -/

/-- Free symbolic algebra of GGM seed terms (modeling ideal PRF domain separation of
    `K_GGM_L` and `K_GGM_R`). Each child term records the sequence ID bound into its
    derivation message (§3.2). -/
inductive SymSeed (SeqId : Type) where
  | root (seqId : Nat) : SymSeed SeqId
  | left (parent : SymSeed SeqId) (seqId : SeqId) (childH childP : Nat) : SymSeed SeqId
  | right (parent : SymSeed SeqId) (seqId : SeqId) (childH childP : Nat) : SymSeed SeqId
  deriving DecidableEq, Repr

section SymbolicSeeds
variable {SeqId : Type}

/-- `IsSeedDescendant anc target` holds iff `target` is obtained from `anc` by zero or more
    applications of `K_GGM_L` / `K_GGM_R` (with arbitrary adversary-chosen parameters). -/
inductive IsSeedDescendant (anc : SymSeed SeqId) : SymSeed SeqId → Prop where
  | refl : IsSeedDescendant anc anc
  | stepL {s : SymSeed SeqId} (sid : SeqId) (h p : Nat) :
      IsSeedDescendant anc s → IsSeedDescendant anc (.left s sid h p)
  | stepR {s : SymSeed SeqId} (sid : SeqId) (h p : Nat) :
      IsSeedDescendant anc s → IsSeedDescendant anc (.right s sid h p)

theorem IsSeedDescendant.trans {a b c : SymSeed SeqId}
    (h₁ : IsSeedDescendant a b) (h₂ : IsSeedDescendant b c) :
    IsSeedDescendant a c := by
  induction h₂ with
  | refl => exact h₁
  | stepL sid h p _ ih => exact IsSeedDescendant.stepL sid h p ih
  | stepR sid h p _ ih => exact IsSeedDescendant.stepR sid h p ih

/-- All seeds derivable by an unbounded adversary given `known` revealed seeds. -/
inductive DerivableFrom (known : List (SymSeed SeqId)) : SymSeed SeqId → Prop where
  | base {s : SymSeed SeqId} : s ∈ known → DerivableFrom known s
  | left {s : SymSeed SeqId} (sid : SeqId) (h p : Nat) :
      DerivableFrom known s → DerivableFrom known (.left s sid h p)
  | right {s : SymSeed SeqId} (sid : SeqId) (h p : Nat) :
      DerivableFrom known s → DerivableFrom known (.right s sid h p)

theorem derivableFrom_iff_descendant (known : List (SymSeed SeqId)) (target : SymSeed SeqId) :
    DerivableFrom known target ↔ ∃ s ∈ known, IsSeedDescendant s target := by
  constructor
  · intro hd
    induction hd with
    | base hmem => exact ⟨_, hmem, IsSeedDescendant.refl⟩
    | left sid h p _ ih =>
      rcases ih with ⟨s, hs, hdesc⟩
      exact ⟨s, hs, IsSeedDescendant.stepL sid h p hdesc⟩
    | right sid h p _ ih =>
      rcases ih with ⟨s, hs, hdesc⟩
      exact ⟨s, hs, IsSeedDescendant.stepR sid h p hdesc⟩
  · rintro ⟨s, hs, hdesc⟩
    induction hdesc with
    | refl => exact DerivableFrom.base hs
    | stepL sid h p _ ih => exact DerivableFrom.left sid h p ih
    | stepR sid h p _ ih => exact DerivableFrom.right sid h p ih

def SymSeed.depth : SymSeed SeqId → Nat
  | .root _ => 0
  | .left s _ _ _ => s.depth + 1
  | .right s _ _ _ => s.depth + 1

def SymSeed.outerBlock : SymSeed SeqId → Option Peak
  | .root _ => none
  | .left _ _ h p => some ⟨h, p⟩
  | .right _ _ h p => some ⟨h, p⟩

theorem IsSeedDescendant.depth_le {a b : SymSeed SeqId} (h : IsSeedDescendant a b) :
    a.depth ≤ b.depth := by
  induction h with
  | refl => exact Nat.le_refl _
  | stepL _ _ _ _ ih => simp only [SymSeed.depth]; omega
  | stepR _ _ _ _ ih => simp only [SymSeed.depth]; omega

theorem IsSeedDescendant.eq_of_depth_eq {a b : SymSeed SeqId}
    (h : IsSeedDescendant a b) (hd : a.depth = b.depth) : a = b := by
  cases h with
  | refl => rfl
  | stepL _ _ _ h' =>
    have := h'.depth_le
    simp only [SymSeed.depth] at hd
    omega
  | stepR _ _ _ h' =>
    have := h'.depth_le
    simp only [SymSeed.depth] at hd
    omega

/-- Any two ancestors of the same seed term are comparable; equal depth implies equality. -/
theorem IsSeedDescendant.eq_of_common_target {x y target : SymSeed SeqId}
    (hx : IsSeedDescendant x target) (hy : IsSeedDescendant y target)
    (hd : x.depth = y.depth) : x = y := by
  induction hy with
  | refl => exact hx.eq_of_depth_eq hd
  | stepL _ _ _ hy' ih =>
    cases hx with
    | refl =>
      have := hy'.depth_le
      simp only [SymSeed.depth] at hd
      omega
    | stepL _ _ _ hx' => exact ih hx'
  | stepR _ _ _ hy' ih =>
    cases hx with
    | refl =>
      have := hy'.depth_le
      simp only [SymSeed.depth] at hd
      omega
    | stepR _ _ _ hx' => exact ih hx'

theorem deriveSubseed_isDescendant (sid : SeqId) (hAnc pAnc : Nat) (sAnc : SymSeed SeqId) (hSub pSub : Nat) :
    IsSeedDescendant sAnc (deriveSubseed SymSeed.left SymSeed.right sid hAnc pAnc sAnc hSub pSub) := by
  by_cases hle : hAnc ≤ hSub
  · rw [deriveSubseed.eq_def]
    simp only [hle, ↓reduceIte]
    exact IsSeedDescendant.refl
  · obtain ⟨c, rfl⟩ : ∃ c, hAnc = c + 1 := ⟨hAnc - 1, by omega⟩
    rw [deriveSubseed.eq_def]
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
    split
    · exact IsSeedDescendant.trans
        (IsSeedDescendant.stepL sid c pAnc IsSeedDescendant.refl)
        (deriveSubseed_isDescendant sid c pAnc (.left sAnc sid c pAnc) hSub pSub)
    · exact IsSeedDescendant.trans
        (IsSeedDescendant.stepR sid c (pAnc + 2 ^ c) IsSeedDescendant.refl)
        (deriveSubseed_isDescendant sid c (pAnc + 2 ^ c) (.right sAnc sid c (pAnc + 2 ^ c)) hSub pSub)
termination_by hAnc - hSub

theorem deriveSubseed_sym_depth_outer (sid : SeqId) (anc b : Peak) (sAnc : SymSeed SeqId)
    (hal_anc : anc.Aligned) (hal_b : b.Aligned)
    (hh : b.h < anc.h) (hsub : Peak.SubsetOf b anc) :
    (deriveSubseed SymSeed.left SymSeed.right sid anc.h anc.p sAnc b.h b.p).depth =
        sAnc.depth + (anc.h - b.h) ∧
      (deriveSubseed SymSeed.left SymSeed.right sid anc.h anc.p sAnc b.h b.p).outerBlock = some b := by
  obtain ⟨c, hc⟩ : ∃ c, anc.h = c + 1 := ⟨anc.h - 1, by omega⟩
  have hc_ge : b.h ≤ c := by omega
  have hnot : ¬ (c + 1 ≤ b.h) := by omega
  rw [hc]
  rw [deriveSubseed.eq_def]
  simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
  let leftChild : Peak := ⟨c, anc.p⟩
  have hleft_al : leftChild.Aligned :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show c ≤ anc.h by omega)) hal_anc
  have hb_pos : 0 < b.size := b.size_pos
  by_cases hlt : b.p < anc.p + 2 ^ c
  · simp only [hlt, ↓reduceIte]
    rcases aligned_disjoint_or_subset b leftChild hal_b hleft_al hc_ge with
      hd1 | hd2 | hb_in_left
    · dsimp [leftChild, Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub hd1 hb_pos
      omega
    · dsimp [leftChild, Peak.endExcl, Peak.size] at hd2; omega
    · by_cases heq : b.h = c
      · rcases b with ⟨bh, bp⟩
        dsimp at heq
        subst heq
        dsimp [leftChild, Peak.SubsetOf, Peak.endExcl, Peak.size] at hb_in_left
        have hp_eq : bp = anc.p := by omega
        subst hp_eq
        rw [deriveSubseed.eq_def]
        simp [SymSeed.depth, SymSeed.outerBlock]
      · have hres := deriveSubseed_sym_depth_outer sid leftChild b (.left sAnc sid c anc.p)
          hleft_al hal_b (by dsimp [leftChild]; omega) hb_in_left
        dsimp [leftChild, SymSeed.depth] at hres
        exact ⟨by omega, hres.2⟩
  · simp only [hlt, ↓reduceIte]
    let rightChild : Peak := ⟨c, anc.p + 2 ^ c⟩
    have hright_al : rightChild.Aligned := by
      dsimp [rightChild, Peak.Aligned, Peak.size]
      exact Nat.dvd_add hleft_al (Nat.dvd_refl _)
    have hb_in_right : Peak.SubsetOf b rightChild := by
      dsimp [rightChild, Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub ⊢
      rw [hc, Nat.pow_succ] at hsub
      omega
    by_cases heq : b.h = c
    · rcases b with ⟨bh, bp⟩
      dsimp at heq
      subst heq
      dsimp [rightChild, Peak.SubsetOf, Peak.endExcl, Peak.size] at hb_in_right
      have hp_eq : bp = anc.p + 2 ^ bh := by omega
      subst hp_eq
      rw [deriveSubseed.eq_def]
      simp [SymSeed.depth, SymSeed.outerBlock]
    · have hres := deriveSubseed_sym_depth_outer sid rightChild b
        (.right sAnc sid c (anc.p + 2 ^ c)) hright_al hal_b (by dsimp [rightChild]; omega) hb_in_right
      dsimp [rightChild, SymSeed.depth] at hres
      exact ⟨by omega, hres.2⟩
termination_by anc.h - b.h

/-- **Symbolic Redaction Confidentiality Theorem (§9.2):**
    Given a peak `pk` with root seed `sRoot` and any collection `revealedBlocks` of
    aligned sub-blocks of `pk` none of which contains a hidden index `idx ∈ pk`, the leaf
    blinding salt `salt[idx]` is **un-derivable** by any adversary holding the seeds of
    `revealedBlocks` (even with unbounded arbitrary calls to `K_GGM_L` and `K_GGM_R`). Each child term records the sequence ID bound into its
    derivation message (§3.2). -/
theorem redacted_salt_not_derivable
    (sid : SeqId) (pk : Peak) (hal_pk : pk.Aligned) (sRoot : SymSeed SeqId)
    (revealedBlocks : List Peak)
    (h_blocks_valid : ∀ b ∈ revealedBlocks, b.Aligned ∧ Peak.SubsetOf b pk)
    (idx : Nat) (hidx_in_pk : pk.ContainsIndex idx)
    (hidx_hidden : ∀ b ∈ revealedBlocks, ¬ b.ContainsIndex idx) :
    let known := revealedBlocks.map (fun b =>
      deriveSubseed SymSeed.left SymSeed.right sid pk.h pk.p sRoot b.h b.p)
    let targetSalt := deriveSubseed SymSeed.left SymSeed.right sid pk.h pk.p sRoot 0 idx
    ¬ DerivableFrom known targetSalt := by
  intro known targetSalt hderiv
  rw [derivableFrom_iff_descendant] at hderiv
  rcases hderiv with ⟨s, hs_mem, hdesc⟩
  rw [List.mem_map] at hs_mem
  rcases hs_mem with ⟨b, hb_mem, rfl⟩
  rcases h_blocks_valid b hb_mem with ⟨hal_b, hsub_b⟩
  have hnot_in_b : ¬ b.ContainsIndex idx := hidx_hidden b hb_mem
  have hbh_lt : b.h < pk.h := by
    refine Classical.byContradiction fun hge => ?_
    have hpow_ge : pk.size ≤ b.size := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [Peak.SubsetOf, Peak.ContainsIndex, Peak.endExcl] at hsub_b hidx_in_pk hnot_in_b
    omega
  let bIdx : Peak := ⟨b.h, 2 ^ b.h * (idx / 2 ^ b.h)⟩
  have hal_bIdx : bIdx.Aligned := ⟨idx / 2 ^ b.h, rfl⟩
  have hdiv : 2 ^ b.h * (idx / 2 ^ b.h) + idx % 2 ^ b.h = idx := Nat.div_add_mod idx (2 ^ b.h)
  have hmod : idx % 2 ^ b.h < 2 ^ b.h := Nat.mod_lt idx (Nat.two_pow_pos b.h)
  have hidx_in_bIdx : bIdx.ContainsIndex idx := by
    dsimp [bIdx, Peak.ContainsIndex, Peak.endExcl, Peak.size]
    omega
  have hsub_bIdx : Peak.SubsetOf bIdx pk := by
    rcases aligned_disjoint_or_subset bIdx pk hal_bIdx hal_pk
      (show bIdx.h ≤ pk.h by dsimp [bIdx]; omega) with hd1 | hd2 | hsub
    · dsimp [bIdx, Peak.ContainsIndex, Peak.endExcl, Peak.size] at hidx_in_bIdx hidx_in_pk hd1
      omega
    · dsimp [bIdx, Peak.ContainsIndex, Peak.endExcl, Peak.size] at hidx_in_bIdx hidx_in_pk hd2
      omega
    · exact hsub
  have hsub_leaf : Peak.SubsetOf ⟨0, idx⟩ bIdx := by
    dsimp [bIdx, Peak.SubsetOf, Peak.ContainsIndex, Peak.endExcl, Peak.size] at hidx_in_bIdx ⊢
    omega
  have htrans := deriveSubseed_trans SymSeed.left SymSeed.right sid
    pk bIdx ⟨0, idx⟩ sRoot hal_pk hal_bIdx
    (Nat.zero_le _) (show bIdx.h ≤ pk.h by dsimp [bIdx]; omega) hsub_leaf hsub_bIdx
  let sIdx := deriveSubseed SymSeed.left SymSeed.right sid pk.h pk.p sRoot bIdx.h bIdx.p
  have hdesc_idx : IsSeedDescendant sIdx targetSalt := by
    dsimp [targetSalt, sIdx]
    rw [← htrans]
    exact deriveSubseed_isDescendant sid bIdx.h bIdx.p _ 0 idx
  have hmeta_b := deriveSubseed_sym_depth_outer sid pk b sRoot hal_pk hal_b hbh_lt hsub_b
  have hmeta_idx := deriveSubseed_sym_depth_outer sid pk bIdx sRoot hal_pk hal_bIdx
    (show bIdx.h < pk.h by dsimp [bIdx]; exact hbh_lt) hsub_bIdx
  have heq_seeds :
      deriveSubseed SymSeed.left SymSeed.right sid pk.h pk.p sRoot b.h b.p = sIdx :=
    IsSeedDescendant.eq_of_common_target hdesc hdesc_idx (by
      dsimp [sIdx, bIdx] at hmeta_b hmeta_idx ⊢
      omega)
  have hout_eq :
      (deriveSubseed SymSeed.left SymSeed.right sid pk.h pk.p sRoot b.h b.p).outerBlock =
        sIdx.outerBlock := congrArg SymSeed.outerBlock heq_seeds
  rw [hmeta_b.2, hmeta_idx.2] at hout_eq
  injection hout_eq with hb_eq
  rw [hb_eq] at hnot_in_b
  exact hnot_in_b hidx_in_bIdx

end SymbolicSeeds

end TwinPeaks
