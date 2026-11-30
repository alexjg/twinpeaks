/-
  Dyadic peaks/blocks, greedy minimal aligned covers (`cover`), `peaks`,
  and the dyadic splitting / maximality theorems (§1, §3.2).
-/

namespace TwinPeaks

/-- An aligned dyadic interval `[p, p + 2^h)` (a "peak" or aligned block). -/
structure Peak where
  h : Nat
  p : Nat
  deriving DecidableEq, Repr

namespace Peak

def size (b : Peak) : Nat := 2 ^ b.h

def endExcl (b : Peak) : Nat := b.p + b.size

def Aligned (b : Peak) : Prop := b.size ∣ b.p

def ContainsIndex (b : Peak) (i : Nat) : Prop := b.p ≤ i ∧ i < b.endExcl

def SubsetOf (sub anc : Peak) : Prop :=
  anc.p ≤ sub.p ∧ sub.endExcl ≤ anc.endExcl

theorem size_pos (b : Peak) : 0 < b.size :=
  Nat.two_pow_pos b.h

end Peak

/-- Largest `h` such that `2^h ∣ pos` and `2^h ≤ rem` (for `rem ≥ 1`). -/
def stepHeight (pos rem : Nat) : Nat :=
  if rem < 2 then 0
  else if pos % 2 == 0 then 1 + stepHeight (pos / 2) (rem / 2)
  else 0
termination_by rem

theorem stepHeight_pow_le (pos rem : Nat) (hrem : 0 < rem) :
    2 ^ stepHeight pos rem ≤ rem := by
  unfold stepHeight
  split
  · simp; omega
  · split
    · have ih := stepHeight_pow_le (pos / 2) (rem / 2) (by omega)
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega
    · simp; omega
termination_by rem

theorem stepHeight_dvd (pos rem : Nat) :
    2 ^ stepHeight pos rem ∣ pos := by
  unfold stepHeight
  split
  · simp
  · split
    · next hmod =>
      have heven : pos % 2 = 0 := by simpa using hmod
      rcases stepHeight_dvd (pos / 2) (rem / 2) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_right_comm, ← hk]
      omega
    · simp
termination_by rem

theorem stepHeight_maximal (pos rem k : Nat) (hrem : 0 < rem)
    (hdvd : 2 ^ k ∣ pos) (hle : 2 ^ k ≤ rem) :
    k ≤ stepHeight pos rem := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k' =>
    rw [Nat.pow_succ] at hdvd hle
    unfold stepHeight
    split
    · have hkpos : 0 < 2 ^ k' := Nat.two_pow_pos k'
      omega
    · rcases hdvd with ⟨q, hq⟩
      have hmul : pos = 2 * (2 ^ k' * q) := by
        rw [hq, Nat.mul_comm (2 ^ k') 2, Nat.mul_assoc]
      have heven : pos % 2 = 0 := by omega
      have hbeq : (pos % 2 == 0) = true := by simp [heven]
      simp only [hbeq, ↓reduceIte]
      have hdvd' : 2 ^ k' ∣ pos / 2 := ⟨q, by omega⟩
      have hle' : 2 ^ k' ≤ rem / 2 := by omega
      have ih := stepHeight_maximal (pos / 2) (rem / 2) k' (by omega) hdvd' hle'
      omega
termination_by rem

/-- Minimal aligned dyadic cover of `[pos, pos + rem)` (§3.2). -/
def cover (pos rem : Nat) : List Peak :=
  if rem = 0 then []
  else
    let h := stepHeight pos rem
    ⟨h, pos⟩ :: cover (pos + 2 ^ h) (rem - 2 ^ h)
termination_by rem
decreasing_by
  exact Nat.sub_lt (by omega) (Nat.two_pow_pos _)

/-- Active peaks after `n` leaves: `peaks(n) = cover(0, n)` (§1, §3.4). -/
def peaks (n : Nat) : List Peak := cover 0 n

/-- `bs` is a sequence of aligned dyadic blocks tiling `[pos, pos + rem)` left-to-right. -/
inductive ValidTiling : Nat → Nat → List Peak → Prop where
  | nil (pos : Nat) : ValidTiling pos 0 []
  | cons {pos rem : Nat} (b : Peak) {bs : List Peak} :
      b.p = pos →
      b.Aligned →
      b.size ≤ rem →
      ValidTiling (pos + b.size) (rem - b.size) bs →
      ValidTiling pos rem (b :: bs)

theorem cover_validTiling (pos rem : Nat) : ValidTiling pos rem (cover pos rem) := by
  rw [cover.eq_def]
  split
  · next h0 => subst h0; exact ValidTiling.nil pos
  · next hne =>
    have hpos_rem : 0 < rem := by omega
    have hle : 2 ^ stepHeight pos rem ≤ rem := stepHeight_pow_le pos rem hpos_rem
    refine ValidTiling.cons ⟨stepHeight pos rem, pos⟩ rfl (stepHeight_dvd pos rem) hle ?_
    exact cover_validTiling (pos + 2 ^ stepHeight pos rem) (rem - 2 ^ stepHeight pos rem)
termination_by rem
decreasing_by
  exact Nat.sub_lt (by omega) (Nat.two_pow_pos _)

theorem ValidTiling.append {pos rem₁ rem₂ : Nat} {bs₁ bs₂ : List Peak}
    (ht₁ : ValidTiling pos rem₁ bs₁)
    (ht₂ : ValidTiling (pos + rem₁) rem₂ bs₂) :
    ValidTiling pos (rem₁ + rem₂) (bs₁ ++ bs₂) := by
  induction ht₁ with
  | nil p =>
    simp only [Nat.add_zero, Nat.zero_add, List.nil_append] at *
    exact ht₂
  | @cons p r b rest hp hal hle _ ih =>
    simp only [List.cons_append]
    refine ValidTiling.cons b hp hal (by omega) ?_
    have heq1 : p + b.size + (r - b.size) = p + r := by omega
    have heq2 : r + rem₂ - b.size = r - b.size + rem₂ := by omega
    rw [heq2]
    exact ih (heq1 ▸ ht₂)

theorem ValidTiling.mem_bounds {pos rem : Nat} {bs : List Peak}
    (ht : ValidTiling pos rem bs) {b : Peak} (hb : b ∈ bs) :
    b.Aligned ∧ pos ≤ b.p ∧ b.endExcl ≤ pos + rem := by
  induction ht with
  | nil _ => cases hb
  | @cons p r head rest hp hal hle _ ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hmem
    · refine ⟨hal, by omega, ?_⟩
      simp only [Peak.endExcl]; omega
    · rcases ih hmem with ⟨hal', hlo, hhi⟩
      exact ⟨hal', by omega, by omega⟩

/-- Every index in `[pos, pos + rem)` belongs to some block of any valid tiling. -/
theorem ValidTiling.mem_of_index {pos rem : Nat} {bs : List Peak}
    (ht : ValidTiling pos rem bs) {idx : Nat} (hlo : pos ≤ idx) (hhi : idx < pos + rem) :
    ∃ b ∈ bs, b.ContainsIndex idx := by
  induction ht with
  | nil p => omega
  | @cons p r b rest hp hal hle _ ih =>
    by_cases hlt : idx < p + b.size
    · exact ⟨b, List.mem_cons_self .., by dsimp [Peak.ContainsIndex, Peak.endExcl]; omega⟩
    · rcases ih (by omega) (by omega) with ⟨b', hb', hcont⟩
      exact ⟨b', List.mem_cons_of_mem b hb', hcont⟩

/-- A full aligned peak `(h, p)` has singleton cover `[⟨h, p⟩]`. -/
theorem cover_aligned_block (b : Peak) (hal : b.Aligned) :
    cover b.p b.size = [b] := by
  rcases b with ⟨h, p⟩
  simp only [Peak.size]
  have hpos : 0 < 2 ^ h := Nat.two_pow_pos h
  rw [cover.eq_def]
  have hne : 2 ^ h ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hge : h ≤ stepHeight p (2 ^ h) :=
    stepHeight_maximal p (2 ^ h) h hpos hal (Nat.le_refl _)
  have hle_pow : 2 ^ stepHeight p (2 ^ h) ≤ 2 ^ h :=
    stepHeight_pow_le p (2 ^ h) hpos
  have hle : stepHeight p (2 ^ h) ≤ h := by
    refine Classical.byContradiction fun hgt => ?_
    have h1 : h + 1 ≤ stepHeight p (2 ^ h) := by omega
    have h2 : 2 ^ (h + 1) ≤ 2 ^ stepHeight p (2 ^ h) :=
      Nat.pow_le_pow_right (by omega) h1
    rw [Nat.pow_succ] at h2
    omega
  have h_eq : stepHeight p (2 ^ h) = h := by omega
  simp only [h_eq, Nat.sub_self]
  rw [cover.eq_def]
  simp

/-- Two aligned dyadic blocks with `b₁.h ≤ b₂.h` are either disjoint or `b₁ ⊆ b₂`. -/
theorem aligned_disjoint_or_subset (b₁ b₂ : Peak)
    (hal₁ : b₁.Aligned) (hal₂ : b₂.Aligned) (hh : b₁.h ≤ b₂.h) :
    b₁.endExcl ≤ b₂.p ∨ b₂.endExcl ≤ b₁.p ∨ Peak.SubsetOf b₁ b₂ := by
  have hdvd_size : b₁.size ∣ b₂.size := Nat.pow_dvd_pow 2 hh
  have hdvd_p2 : b₁.size ∣ b₂.p := Nat.dvd_trans hdvd_size hal₂
  have hdvd_end2 : b₁.size ∣ b₂.endExcl := Nat.dvd_add hdvd_p2 hdvd_size
  rcases hal₁ with ⟨q₁, hq₁⟩
  rcases hdvd_p2 with ⟨q₂, hq₂⟩
  rcases hdvd_end2 with ⟨q₃, hq₃⟩
  dsimp [Peak.endExcl, Peak.SubsetOf] at hq₃ ⊢
  by_cases h1 : q₁ < q₂
  · left
    have hle : b₁.size * (q₁ + 1) ≤ b₁.size * q₂ := Nat.mul_le_mul_left b₁.size h1
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  · by_cases h2 : q₃ ≤ q₁
    · right; left
      have hle : b₁.size * q₃ ≤ b₁.size * q₁ := Nat.mul_le_mul_left b₁.size h2
      omega
    · right; right
      have hge : b₁.size * q₂ ≤ b₁.size * q₁ := Nat.mul_le_mul_left b₁.size (by omega)
      have hlt : b₁.size * (q₁ + 1) ≤ b₁.size * q₃ := Nat.mul_le_mul_left b₁.size (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hlt
      omega

private theorem split_prefix_at_mid (mid rem : Nat) (bs : List Peak)
    (hmid_le : ∀ b ∈ bs, b.p < mid → b.endExcl ≤ mid)
    (pos : Nat) (hpos : pos ≤ mid) (ht : ValidTiling pos rem bs)
    (hend : mid ≤ pos + rem) :
    ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧
      ValidTiling pos (mid - pos) bs₁ ∧
      ValidTiling mid (pos + rem - mid) bs₂ := by
  induction ht with
  | nil p =>
    have hp : p = mid := by omega
    subst hp
    refine ⟨[], [], rfl, ?_, ?_⟩ <;> (simp; exact ValidTiling.nil p)
  | @cons p r b rest hp hal hle htail ih =>
    by_cases hdone : p = mid
    · subst hdone
      refine ⟨[], b :: rest, rfl, ?_, ?_⟩
      · simp; exact ValidTiling.nil p
      · have hr : p + r - p = r := by omega
        rw [hr]
        exact ValidTiling.cons b hp hal hle htail
    · have hplt : p < mid := by omega
      have hb_in : b ∈ b :: rest := List.mem_cons_self ..
      have hbend : b.endExcl ≤ mid := hmid_le b hb_in (by omega)
      have hp_next : p + b.size ≤ mid := by
        simp only [Peak.endExcl] at hbend
        omega
      have hmid_rest : ∀ b' ∈ rest, b'.p < mid → b'.endExcl ≤ mid := fun b' hb' =>
        hmid_le b' (List.mem_cons_of_mem b hb')
      have hend_next : mid ≤ (p + b.size) + (r - b.size) := by omega
      rcases ih hmid_rest hp_next hend_next with ⟨bs₁, bs₂, heq, ht₁, ht₂⟩
      refine ⟨b :: bs₁, bs₂, by simp [heq], ?_, ?_⟩
      · have hsub : mid - p - b.size = mid - (p + b.size) := by omega
        refine ValidTiling.cons b hp hal (by omega) ?_
        rw [hsub]
        exact ht₁
      · have heq_rem : p + b.size + (r - b.size) - mid = p + r - mid := by omega
        rw [heq_rem] at ht₂
        exact ht₂

/-- **Dyadic Tiling Split Theorem:** Any aligned dyadic tiling of `[P, P + 2^(h+1))`
    (with `2^(h+1) ∣ P`) is either the single block `[⟨h + 1, P⟩]` or splits cleanly
    at the midpoint `P + 2^h` into tilings of the left and right halves. -/
theorem validTiling_split_pow2 (h P : Nat) (hP : 2 ^ (h + 1) ∣ P)
    (bs : List Peak) (ht : ValidTiling P (2 ^ (h + 1)) bs) :
    bs = [⟨h + 1, P⟩] ∨
    ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧
      ValidTiling P (2 ^ h) bs₁ ∧
      ValidTiling (P + 2 ^ h) (2 ^ h) bs₂ := by
  generalize hrem_eq : 2 ^ (h + 1) = rem_val at ht
  cases ht with
  | nil _ =>
    have hpos : 0 < 2 ^ (h + 1) := Nat.two_pow_pos (h + 1)
    omega
  | @cons _ _ b rest hp hal hle htail =>
    subst hrem_eq
    by_cases hfull : b.h ≥ h + 1
    · left
      have hpow_ge : 2 ^ (h + 1) ≤ b.size := Nat.pow_le_pow_right (by omega) hfull
      have hsize_eq : b.size = 2 ^ (h + 1) := by omega
      have hh_eq : b.h = h + 1 := by
        refine Classical.byContradiction fun hne => ?_
        have hgt : h + 2 ≤ b.h := by omega
        have hpow_gt : 2 ^ (h + 2) ≤ b.size := Nat.pow_le_pow_right (by omega) hgt
        rw [Nat.pow_succ] at hpow_gt
        omega
      have hrem0 : 2 ^ (h + 1) - b.size = 0 := by omega
      generalize hr0 : 2 ^ (h + 1) - b.size = r0 at htail
      cases htail with
      | nil _ =>
        cases b
        simp only at hp hh_eq
        subst hp hh_eq
        rfl
      | cons b' _ _ hb'_le _ =>
        have := b'.size_pos
        omega
    · right
      let leftHalf : Peak := ⟨h, P⟩
      have hleft_al : leftHalf.Aligned :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (show leftHalf.h ≤ h + 1 by dsimp [leftHalf]; omega)) hP
      have hno_cross : ∀ b' ∈ (b :: rest), b'.p < P + 2 ^ h → b'.endExcl ≤ P + 2 ^ h := by
        intro b' hb' hlt
        rcases (ValidTiling.cons b hp hal hle htail).mem_bounds hb' with ⟨hal', hlo', _⟩
        have hb'_lt_full : b'.h ≤ h := by
          refine Classical.byContradiction fun hge => ?_
          have hge' : h + 1 ≤ b'.h := by omega
          by_cases hhead : b'.p = P
          · simp only [List.mem_cons] at hb'
            rcases hb' with rfl | hmem_rest
            · omega
            · rcases htail.mem_bounds hmem_rest with ⟨_, hlo_rest, _⟩
              have hb_pos : 0 < b.size := b.size_pos
              omega
          · have hlt_full : P + 2 ^ h < P + 2 ^ (h + 1) := by
              rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
            have hdvd_b' : 2 ^ (h + 1) ∣ b'.p :=
              Nat.dvd_trans (Nat.pow_dvd_pow 2 hge') hal'
            rcases hP with ⟨q₁, hq₁⟩
            rcases hdvd_b' with ⟨q₂, hq₂⟩
            have hq_lt : q₁ < q₂ := by
              refine Classical.byContradiction fun hle_q => ?_
              have : 2 ^ (h + 1) * q₂ ≤ 2 ^ (h + 1) * q₁ :=
                Nat.mul_le_mul_left _ (by omega)
              omega
            have hq_step : 2 ^ (h + 1) * (q₁ + 1) ≤ 2 ^ (h + 1) * q₂ :=
              Nat.mul_le_mul_left _ hq_lt
            rw [Nat.mul_add, Nat.mul_one] at hq_step
            omega
        rcases aligned_disjoint_or_subset b' leftHalf hal' hleft_al hb'_lt_full with
          hbefore | hafter | hsub
        · have : leftHalf.p = P := rfl
          have hb'_pos : 0 < b'.size := b'.size_pos
          simp only [Peak.endExcl] at hbefore
          omega
        · dsimp [leftHalf, Peak.endExcl, Peak.size] at hafter
          omega
        · exact hsub.2
      have htwo : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      rcases split_prefix_at_mid (P + 2 ^ h) (2 ^ (h + 1)) (b :: rest) hno_cross
        P (by omega) (ValidTiling.cons b hp hal hle htail) (by omega) with
        ⟨bs₁, bs₂, heq, ht₁, ht₂⟩
      refine ⟨bs₁, bs₂, heq, ?_, ?_⟩
      · have h1 : P + 2 ^ h - P = 2 ^ h := by omega
        rw [h1] at ht₁
        exact ht₁
      · have h2 : P + 2 ^ (h + 1) - (P + 2 ^ h) = 2 ^ h := by omega
        rw [h2] at ht₂
        exact ht₂

/-- **Maximality of `cover`:** Every block in `cover pos rem` is maximal inside `[pos, pos + rem)`—
    no strictly taller aligned block `big` contained in `[pos, pos + rem)` can contain `b`. -/
theorem cover_block_maximal (pos rem : Nat) {b : Peak} (hb : b ∈ cover pos rem)
    (big : Peak) (hbig_al : big.Aligned)
    (hbig_lo : pos ≤ big.p) (hbig_hi : big.endExcl ≤ pos + rem)
    (hsub : Peak.SubsetOf b big) :
    big.h ≤ b.h := by
  rw [cover.eq_def] at hb
  split at hb
  · cases hb
  · next hne =>
    let h := stepHeight pos rem
    simp only [List.mem_cons] at hb
    rcases hb with rfl | htail
    · dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub hbig_hi ⊢
      have hbp : big.p = pos := by omega
      have hbig_rem : 2 ^ big.h ≤ rem := by omega
      have hdvd : 2 ^ big.h ∣ pos := by rw [← hbp]; exact hbig_al
      exact stepHeight_maximal pos rem big.h (by omega) hdvd hbig_rem
    · have hvt := cover_validTiling (pos + 2 ^ h) (rem - 2 ^ h)
      rcases hvt.mem_bounds htail with ⟨_, hb_lo, _⟩
      by_cases hbig_after : pos + 2 ^ h ≤ big.p
      · have hbig_hi' : big.endExcl ≤ (pos + 2 ^ h) + (rem - 2 ^ h) := by
          have hle := stepHeight_pow_le pos rem (by omega)
          omega
        exact cover_block_maximal (pos + 2 ^ h) (rem - 2 ^ h) htail big hbig_al hbig_after hbig_hi' hsub
      · refine Classical.byContradiction fun hlt_h => ?_
        let headBlk : Peak := ⟨h, pos⟩
        have hhead_al : headBlk.Aligned := stepHeight_dvd pos rem
        have hb_pos : 0 < b.size := b.size_pos
        have hbig_pos : 0 < big.size := big.size_pos
        by_cases hbig_le_h : big.h ≤ h
        · rcases aligned_disjoint_or_subset big headBlk hbig_al hhead_al hbig_le_h with
            hd1 | hd2 | hsub_head
          · dsimp [headBlk, Peak.endExcl, Peak.size] at hd1 hbig_pos; omega
          · dsimp [headBlk, Peak.endExcl, Peak.size] at hd2; omega
          · dsimp [headBlk, Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_head hsub hb_pos
            omega
        · have hh_le_big : h ≤ big.h := by omega
          rcases aligned_disjoint_or_subset headBlk big hhead_al hbig_al hh_le_big with
            hd1 | hd2 | hsub_big
          · dsimp [headBlk, Peak.endExcl, Peak.size] at hd1; omega
          · dsimp [headBlk, Peak.SubsetOf, Peak.endExcl, Peak.size] at hd2 hsub hb_pos; omega
          · dsimp [headBlk, Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_big hbig_hi
            have hbig_p : big.p = pos := by omega
            have hdvd : 2 ^ big.h ∣ pos := by rw [← hbig_p]; exact hbig_al
            have hbig_rem : 2 ^ big.h ≤ rem := by omega
            have := stepHeight_maximal pos rem big.h (by omega) hdvd hbig_rem
            omega
termination_by rem
decreasing_by
  exact Nat.sub_lt (by omega) (Nat.two_pow_pos _)

/-- **Nested Cover Inclusion:** If `[x₂, x₂ + c₂) ⊆ [x₁, x₁ + c₁)`, then every block
    `target ∈ cover x₂ c₂` is contained in some block `anc ∈ cover x₁ c₁` with `target.h ≤ anc.h`. -/
theorem cover_nested_subblock (x₁ c₁ x₂ c₂ : Nat)
    (hlo : x₁ ≤ x₂) (hhi : x₂ + c₂ ≤ x₁ + c₁)
    {target : Peak} (htarget : target ∈ cover x₂ c₂) :
    ∃ anc ∈ cover x₁ c₁, target.h ≤ anc.h ∧ Peak.SubsetOf target anc := by
  have hvt₁ := cover_validTiling x₁ c₁
  have hvt₂ := cover_validTiling x₂ c₂
  rcases hvt₂.mem_bounds htarget with ⟨hal_t, hlo_t, hhi_t⟩
  have ht_pos : 0 < target.size := target.size_pos
  have htp_in : x₁ ≤ target.p ∧ target.p < x₁ + c₁ := by
    dsimp [Peak.endExcl] at hhi_t; omega
  rcases hvt₁.mem_of_index htp_in.1 htp_in.2 with ⟨anc, hanc_mem, hcont⟩
  rcases hvt₁.mem_bounds hanc_mem with ⟨hal_a, hlo_a, hhi_a⟩
  by_cases hh : target.h ≤ anc.h
  · rcases aligned_disjoint_or_subset target anc hal_t hal_a hh with hd1 | hd2 | hsub
    · dsimp [Peak.ContainsIndex, Peak.endExcl] at hcont hd1; omega
    · dsimp [Peak.ContainsIndex, Peak.endExcl] at hcont hd2; omega
    · exact ⟨anc, hanc_mem, hh, hsub⟩
  · exfalso
    have hgt : anc.h < target.h := by omega
    rcases aligned_disjoint_or_subset anc target hal_a hal_t (by omega) with hd1 | hd2 | hsub
    · dsimp [Peak.ContainsIndex, Peak.endExcl] at hcont hd1; omega
    · dsimp [Peak.ContainsIndex, Peak.endExcl] at hcont hd2; omega
    · have hmax := cover_block_maximal x₁ c₁ hanc_mem target hal_t (by omega) (by omega) hsub
      omega

/-- Strictly decreasing heights (tallest-first) for a list of peaks, starting below `maxH`. -/
inductive StrictlyDecreasingHeights : List Peak → Prop where
  | nil : StrictlyDecreasingHeights []
  | single (b : Peak) : StrictlyDecreasingHeights [b]
  | cons {b₁ b₂ : Peak} {rest : List Peak} :
      b₂.h < b₁.h →
      StrictlyDecreasingHeights (b₂ :: rest) →
      StrictlyDecreasingHeights (b₁ :: b₂ :: rest)

/-- `cover 0 n` (`peaks n`) is strictly decreasing in height (tallest-first). -/
theorem cover_zero_decreasing (pos rem : Nat) (hdiv : ∀ k, 2 ^ k ≤ rem → 2 ^ k ∣ pos) :
    StrictlyDecreasingHeights (cover pos rem) := by
  rw [cover.eq_def]
  split
  · exact StrictlyDecreasingHeights.nil
  · next hne =>
    let h := stepHeight pos rem
    have hle : 2 ^ h ≤ rem := stepHeight_pow_le pos rem (by omega)
    have hlt_rem : rem - 2 ^ h < 2 ^ h := by
      refine Classical.byContradiction fun hge => ?_
      have h2le : 2 ^ (h + 1) ≤ rem := by rw [Nat.pow_succ]; omega
      have hdvd : 2 ^ (h + 1) ∣ pos := hdiv (h + 1) h2le
      have hmax := stepHeight_maximal pos rem (h + 1) (by omega) hdvd h2le
      omega
    have hdiv_next : ∀ k, 2 ^ k ≤ rem - 2 ^ h → 2 ^ k ∣ (pos + 2 ^ h) := by
      intro k hk
      have hk_lt_h : k < h := by
        refine Classical.byContradiction fun hge => ?_
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : h ≤ k)
        omega
      exact Nat.dvd_add (hdiv k (by omega)) (Nat.pow_dvd_pow 2 (by omega))
    have ih := cover_zero_decreasing (pos + 2 ^ h) (rem - 2 ^ h) hdiv_next
    dsimp only
    rw [show stepHeight pos rem = h from rfl]
    generalize htail : cover (pos + 2 ^ h) (rem - 2 ^ h) = tail at ih ⊢
    cases tail with
    | nil => exact StrictlyDecreasingHeights.single ⟨h, pos⟩
    | cons b₂ rest =>
      have hvt_tail := cover_validTiling (pos + 2 ^ h) (rem - 2 ^ h)
      rw [htail] at hvt_tail
      generalize hrem_t : rem - 2 ^ h = remT at hvt_tail hlt_rem
      cases hvt_tail with
      | cons _ _ _ hb2_le _ =>
        have hb2_lt : b₂.h < (⟨h, pos⟩ : Peak).h := by
          dsimp
          refine Classical.byContradiction fun hge => ?_
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : h ≤ b₂.h)
          dsimp [Peak.size] at hb2_le
          omega
        exact StrictlyDecreasingHeights.cons hb2_lt ih
termination_by rem
decreasing_by
  exact Nat.sub_lt (by omega) (Nat.two_pow_pos _)

theorem peaks_decreasing (n : Nat) : StrictlyDecreasingHeights (peaks n) :=
  cover_zero_decreasing 0 n (fun _ _ => Nat.dvd_zero _)

/-- Any two strictly decreasing valid tilings of `[pos, pos + rem)` are identical. -/
theorem validTiling_decreasing_unique {pos rem : Nat} {bs₁ bs₂ : List Peak}
    (ht₁ : ValidTiling pos rem bs₁) (ht₂ : ValidTiling pos rem bs₂)
    (hd₁ : StrictlyDecreasingHeights bs₁) (hd₂ : StrictlyDecreasingHeights bs₂) :
    bs₁ = bs₂ := by
  have head_ge_tail_sum : ∀ {p r : Nat} {b : Peak} {rest : List Peak},
      ValidTiling p r (b :: rest) → StrictlyDecreasingHeights (b :: rest) →
      r < 2 * b.size := by
    intro p r b rest ht hd
    induction rest generalizing p r b with
    | nil =>
      cases ht with
      | cons _ _ _ hle hnil =>
        generalize hr0 : r - b.size = r0 at hnil
        cases hnil
        have := b.size_pos
        omega
    | cons b₂ rest' ih =>
      cases ht with
      | cons _ _ _ hle htail =>
        cases hd with
        | cons hlt hdec =>
          have hih := ih htail hdec
          have hpow : 2 * b₂.size ≤ b.size := by
            dsimp [Peak.size]
            have : b₂.h + 1 ≤ b.h := by omega
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) this
            rw [Nat.pow_succ] at this
            omega
          omega
  induction ht₁ generalizing bs₂ with
  | nil p =>
    cases ht₂ with
    | nil _ => rfl
    | cons b _ _ hle _ => have := b.size_pos; omega
  | @cons p r b₁ rest₁ hp₁ hal₁ hle₁ htail₁ ih =>
    cases ht₂ with
    | nil _ => have := b₁.size_pos; omega
    | @cons _ _ b₂ rest₂ hp₂ hal₂ hle₂ htail₂ =>
      have h1 := head_ge_tail_sum (ValidTiling.cons b₁ hp₁ hal₁ hle₁ htail₁) hd₁
      have h2 := head_ge_tail_sum (ValidTiling.cons b₂ hp₂ hal₂ hle₂ htail₂) hd₂
      have hh : b₁.h = b₂.h := by
        refine Classical.byContradiction fun hne => ?_
        by_cases hlt : b₁.h < b₂.h
        · have hpow : 2 * b₁.size ≤ b₂.size := by
            dsimp [Peak.size]
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : b₁.h + 1 ≤ b₂.h)
            rw [Nat.pow_succ] at this; omega
          omega
        · have hpow : 2 * b₂.size ≤ b₁.size := by
            dsimp [Peak.size]
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : b₂.h + 1 ≤ b₁.h)
            rw [Nat.pow_succ] at this; omega
          omega
      have hbeq : b₁ = b₂ := by
        rcases b₁ with ⟨h₁, p₁⟩; rcases b₂ with ⟨h₂, p₂⟩
        dsimp at hp₁ hp₂ hh; subst hp₁ hp₂ hh; rfl
      subst hbeq
      have hd₁' : StrictlyDecreasingHeights rest₁ := by
        cases hd₁ with
        | single _ => exact StrictlyDecreasingHeights.nil
        | cons _ hr => exact hr
      have hd₂' : StrictlyDecreasingHeights rest₂ := by
        cases hd₂ with
        | single _ => exact StrictlyDecreasingHeights.nil
        | cons _ hr => exact hr
      rw [ih htail₂ hd₁' hd₂']

theorem StrictlyDecreasingHeights.length_le {b : Peak} {bs : List Peak}
    (hd : StrictlyDecreasingHeights (b :: bs)) :
    (b :: bs).length ≤ b.h + 1 := by
  induction bs generalizing b with
  | nil => simp
  | cons b₂ rest ih =>
    cases hd with
    | cons hlt hrest =>
      have := ih hrest
      simp only [List.length_cons] at this ⊢
      omega

theorem peaks_pow2 (h : Nat) : peaks (2 ^ h) = [⟨h, 0⟩] :=
  cover_aligned_block ⟨h, 0⟩ (Nat.dvd_zero _)

theorem peaks_pow2_length (h : Nat) : (peaks (2 ^ h)).length = 1 := by
  rw [peaks_pow2]; rfl

theorem peaks_length_le_log2 (n : Nat) (hn : n ≠ 0) :
    (peaks n).length ≤ Nat.log2 n + 1 := by
  have hvt := cover_validTiling 0 n
  have hdec := peaks_decreasing n
  dsimp [peaks] at hdec ⊢
  cases hc : cover 0 n with
  | nil =>
    rw [hc] at hvt
    cases hvt
    exact absurd rfl hn
  | cons b bs =>
    rw [hc] at hvt hdec
    cases hvt with
    | cons _ _ _ hle _ =>
      have hbh : b.h ≤ Nat.log2 n := (Nat.le_log2 hn).mpr hle
      have hlen := hdec.length_le
      omega

/-- Smallest tree height `H` such that `n ≤ 2 ^ H` (for `n ≥ 1`; `0` for `n ≤ 1`). -/
def treeHeight (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + treeHeight ((n + 1) / 2)
termination_by n
decreasing_by omega

theorem treeHeight_le_pow2 (n : Nat) (hn : 1 ≤ n) : n ≤ 2 ^ treeHeight n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold treeHeight
    split
    · omega
    · next hgt =>
      have h1 : 1 ≤ (n + 1) / 2 := by omega
      have hlt : (n + 1) / 2 < n := by omega
      have hrec := ih ((n + 1) / 2) hlt h1
      rw [Nat.pow_add, Nat.pow_one]
      omega

theorem treeHeight_lt_64 (n : Nat) (hn : 1 ≤ n) (hmax : n ≤ 2 ^ 63) : treeHeight n < 64 := by
  have haux : ∀ k m, 1 ≤ m → m ≤ 2 ^ k → treeHeight m ≤ k := by
    intro k
    induction k with
    | zero =>
      intro m hm hle
      have : m = 1 := by omega
      subst this; unfold treeHeight; simp
    | succ k ih =>
      intro m hm hle
      unfold treeHeight
      split
      · omega
      · next hgt =>
        have h1 : 1 ≤ (m + 1) / 2 := by omega
        have h2 : (m + 1) / 2 ≤ 2 ^ k := by rw [Nat.pow_succ] at hle; omega
        have := ih ((m + 1) / 2) h1 h2
        omega
  have := haux 63 n hn hmax
  omega

theorem treeHeight_pow2 (h : Nat) : treeHeight (2 ^ h) = h := by
  induction h with
  | zero => unfold treeHeight; simp
  | succ k ih =>
    unfold treeHeight
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hgt : ¬ (2 ^ (k + 1) ≤ 1) := by rw [Nat.pow_succ]; omega
    simp only [hgt, ↓reduceIte]
    have hdiv : (2 ^ (k + 1) + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hdiv, ih]
    omega

/-- Newly completed aligned dyadic block ending at `n`: `(ctz(n), n - 2^ctz(n))` (for `n ≥ 1`). -/
def stepBlock (n : Nat) : Peak :=
  let h := stepHeight n n
  ⟨h, n - 2 ^ h⟩

theorem stepBlock_aligned (n : Nat) (hn : 1 ≤ n) : (stepBlock n).Aligned := by
  dsimp [stepBlock, Peak.Aligned, Peak.size]
  have hdiv : 2 ^ stepHeight n n ∣ n := stepHeight_dvd n n
  have hle : 2 ^ stepHeight n n ≤ n := stepHeight_pow_le n n hn
  rcases hdiv with ⟨q, hq⟩
  have hq1 : 1 ≤ q := by
    cases q with
    | zero => simp at hq; omega
    | succ q' => omega
  refine ⟨q - 1, ?_⟩
  have : 2 ^ stepHeight n n * (q - 1) + 2 ^ stepHeight n n = 2 ^ stepHeight n n * q := by
    cases q with
    | zero => omega
    | succ q' => simp [Nat.mul_succ]
  omega

theorem stepBlock_endExcl (n : Nat) (hn : 1 ≤ n) : (stepBlock n).endExcl = n := by
  dsimp [stepBlock, Peak.endExcl, Peak.size]
  have hle : 2 ^ stepHeight n n ≤ n := stepHeight_pow_le n n hn
  omega

theorem stepBlock_contains_last (n : Nat) (hn : 1 ≤ n) :
    (Peak.mk 0 (n - 1)).SubsetOf (stepBlock n) := by
  have hend := stepBlock_endExcl n hn
  have hpos := (stepBlock n).size_pos
  dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hend hpos ⊢
  omega

/-- Every block in `cover pos c` with `pos + c ≤ n` is a subset of a block in `peaks n = cover 0 n`! -/
theorem cover_subset_of_peaks (n pos c : Nat) (hbound : pos + c ≤ n)
    {b : Peak} (hb : b ∈ cover pos c) :
    ∃ anc ∈ peaks n, b.h ≤ anc.h ∧ b.SubsetOf anc :=
  cover_nested_subblock 0 n pos c (Nat.zero_le _) (by omega) hb

end TwinPeaks
