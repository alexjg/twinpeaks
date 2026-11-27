/-
  Writer sequences, Adoption invariants (`S1`–`S3`, §3.1, §6.2), causal fork prefix &
  fragment convexity theorems (§3.1, §8.3), incremental `Writer` frontier soundness (§6.1–§6.2),
  and `SequenceTracker` loose-step admission with non-blocking §7.2 fallback and `.advanced`
  peak-stack invariant preservation (§7.1–§7.2).
-/
import TwinPeaks.Slicing

namespace TwinPeaks

/-- One leaf in a writer's sequence: either an own commit (`isOwn = true`) or an adopted
    same-author commit (`isOwn = false`) (§3.1). -/
structure LeafEntry (Digest : Type) where
  isOwn  : Bool
  digest : Digest
  deriving DecidableEq, Repr

/-- A strict, transitive, irreflexive causal ancestor relation on commits (§1). -/
structure CausalOrder {Digest : Type} (anc : Digest → Digest → Prop) : Prop where
  irrefl : ∀ d, ¬ anc d d
  trans  : ∀ a b c, anc a b → anc b c → anc a c

/-- `D` is ancestor-closed (`y ∈ D` and `x ∈ Anc(y)` implies `x ∈ D`). -/
def AncestorClosed {Digest : Type} (anc : Digest → Digest → Prop) (D : Digest → Prop) : Prop :=
  ∀ x y, D y → anc x y → D x

/-- Pairwise distinct elements (`Nodup` without external imports). -/
inductive DistinctList {α : Type} : List α → Prop where
  | nil : DistinctList []
  | cons {x : α} {xs : List α} : x ∉ xs → DistinctList xs → DistinctList (x :: xs)

theorem DistinctList.append {α : Type} {xs ys : List α}
    (hx : DistinctList xs) (hy : DistinctList ys)
    (hdisj : ∀ a ∈ xs, a ∉ ys) : DistinctList (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x rest hnot _ ih =>
    simp only [List.cons_append]
    refine DistinctList.cons ?_ (ih fun a ha => hdisj a (List.mem_cons_of_mem _ ha))
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hnot h1
    · exact hdisj x (List.mem_cons_self ..) h2

/-- Writer sequence invariants `S1` (authorship), `S2` (causality), and `S3` (no duplicates) (§3.1). -/
structure ValidSequence {Digest PubKey : Type}
    (authorOf : Digest → PubKey)
    (anc : Digest → Digest → Prop)
    (author : PubKey)
    (seq : List (LeafEntry Digest)) : Prop where
  s1_auth : ∀ e ∈ seq, authorOf e.digest = author
  s2_causal : ∀ (i j : Nat) (hi : i < seq.length) (hj : j < seq.length),
    i < j → (seq[j]).isOwn = true → anc (seq[i]).digest (seq[j]).digest
  s3_nodup : DistinctList (seq.map LeafEntry.digest)

/-! ### Causal Slicing & Fragment Convexity Theorems (§3.1, §8.3) -/

/-- **§3.1 / §8.3 Fork Prefix Theorem:**
    In any sequence satisfying `S2`, for any ancestor-closed commit set `D`, if own leaf `j`
    belongs to `D`, then **every** earlier leaf `i ≤ j` (both own and adopted) belongs to `D`. -/
theorem s2_anc_closed_prefix {Digest PubKey : Type}
    {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
    {author : PubKey} {seq : List (LeafEntry Digest)}
    (hv : ValidSequence authorOf anc author seq)
    {D : Digest → Prop} (hD : AncestorClosed anc D)
    (i j : Nat) (hi : i < seq.length) (hj : j < seq.length)
    (hle : i ≤ j) (hown_j : (seq[j]).isOwn = true) (hDj : D (seq[j]).digest) :
    D (seq[i]).digest := by
  by_cases heq : i = j
  · subst heq; exact hDj
  · have hlt : i < j := by omega
    exact hD (seq[i]).digest (seq[j]).digest hDj (hv.s2_causal i j hi hj hlt hown_j)

/-- **Fragment Own-Leaf Convexity Theorem:**
    Let `F = D₂ \ D₁` be the difference of any two ancestor-closed commit sets (the exact
    membership geometry `Anc(head) \ Anc(Bnd)` of a canonical fragment).
    Then the **own** leaves of any valid sequence that fall in `F` are causally convex. -/
theorem s2_fragment_own_leaves_convex {Digest PubKey : Type}
    {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
    {author : PubKey} {seq : List (LeafEntry Digest)}
    (hv : ValidSequence authorOf anc author seq)
    {D₁ D₂ : Digest → Prop}
    (hD₁ : AncestorClosed anc D₁) (hD₂ : AncestorClosed anc D₂)
    (i k j : Nat)
    (hi : i < seq.length) (hk : k < seq.length) (hj : j < seq.length)
    (hik : i < k) (hkj : k < j)
    (_hown_i : (seq[i]).isOwn = true)
    (hown_k : (seq[k]).isOwn = true)
    (hown_j : (seq[j]).isOwn = true)
    (hFi : D₂ (seq[i]).digest ∧ ¬ D₁ (seq[i]).digest)
    (hFj : D₂ (seq[j]).digest ∧ ¬ D₁ (seq[j]).digest) :
    D₂ (seq[k]).digest ∧ ¬ D₁ (seq[k]).digest := by
  refine ⟨?_, ?_⟩
  · exact hD₂ (seq[k]).digest (seq[j]).digest hFj.1 (hv.s2_causal k j hk hj hkj hown_j)
  · intro hD1_k
    exact hFi.2 (hD₁ (seq[i]).digest (seq[k]).digest hD1_k (hv.s2_causal i k hi hk hik hown_k))

/-! ### §6.2 Writer Step Preserves `S1`–`S3` -/

/-- Append `adopted` digests followed by own commit `c` to `seq` (§6.2 Step 1). -/
def appendWriterStep {Digest : Type}
    (seq : List (LeafEntry Digest)) (adopted : List Digest) (c : Digest) :
    List (LeafEntry Digest) :=
  seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c]

/-- **§6.2 Writer Step Invariant Preservation:**
    Appending adopted digests `x_0 … x_{m-1}` followed by own commit `c` preserves `S1`, `S2`,
    and `S3` (`ValidSequence`). -/
theorem appendWriterStep_preserves_valid {Digest PubKey : Type}
    {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
    (hcausal : CausalOrder anc)
    {author : PubKey} {seq : List (LeafEntry Digest)}
    (hv : ValidSequence authorOf anc author seq)
    (adopted : List Digest) (c : Digest)
    (hc_auth : authorOf c = author)
    (hprev_anc : ∀ e ∈ seq, anc e.digest c)
    (had_auth : ∀ x ∈ adopted, authorOf x = author)
    (had_anc : ∀ x ∈ adopted, anc x c)
    (had_fresh : ∀ x ∈ adopted, x ∉ seq.map LeafEntry.digest)
    (had_nodup : DistinctList adopted) :
    ValidSequence authorOf anc author (appendWriterStep seq adopted c) := by
  have hc_not_seq : c ∉ seq.map LeafEntry.digest := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e, he, heq⟩
    have hanc := hprev_anc e he
    rw [heq] at hanc
    exact hcausal.irrefl c hanc
  have hc_not_ad : c ∉ adopted := fun hmem => hcausal.irrefl c (had_anc c hmem)
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    dsimp [appendWriterStep] at he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with (he_seq | ⟨x, hx, rfl⟩) | rfl
    · exact hv.s1_auth e he_seq
    · exact had_auth x hx
    · exact hc_auth
  · intro i j hi hj hij hown_j
    dsimp [appendWriterStep] at hi hj hown_j ⊢
    let n := seq.length
    let m := adopted.length
    have hlen : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c]).length =
        n + m + 1 := by simp [n, m, Nat.add_assoc]
    by_cases hj_last : j = n + m
    · have hej : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[j] =
          LeafEntry.mk true c := by
        subst hj_last
        rw [List.getElem_append_right (by simp only [List.length_append, List.length_map]; exact Nat.le_refl _)]
        simp
      rw [hej]
      by_cases hi_seq : i < n
      · have hei : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[i] =
            seq[i] := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left hi_seq]
        rw [hei]
        exact hprev_anc seq[i] (List.getElem_mem hi_seq)
      · have hi_ad : i - n < m := by omega
        have hei : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[i] =
            LeafEntry.mk false (adopted[i - n]'hi_ad) := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by omega)]
          simp [n]
        rw [hei]
        exact had_anc (adopted[i - n]'hi_ad) (List.getElem_mem hi_ad)
    · by_cases hj_seq : j < n
      · have hi_seq : i < n := by omega
        have hej : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[j] =
            seq[j] := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left hj_seq]
        have hei : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[i] =
            seq[i] := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left hi_seq]
        rw [hej] at hown_j ⊢
        rw [hei]
        exact hv.s2_causal i j hi_seq hj_seq hij hown_j
      · have hj_ad : j - n < m := by omega
        have hej : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[j] =
            LeafEntry.mk false (adopted[j - n]'hj_ad) := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by omega)]
          simp [n]
        rw [hej] at hown_j
        cases hown_j
  · dsimp [appendWriterStep]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    have hmap_id : ∀ xs : List Digest,
        List.map (LeafEntry.digest ∘ LeafEntry.mk false) xs = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp [Function.comp, ih]
    rw [hmap_id]
    have hd1 : DistinctList (seq.map LeafEntry.digest ++ adopted) :=
      hv.s3_nodup.append had_nodup (fun x hx₁ hx₂ => had_fresh x hx₂ hx₁)
    refine hd1.append (DistinctList.cons (by simp) DistinctList.nil) ?_
    intro x hx₁ hx₂
    simp only [List.mem_singleton] at hx₂
    subst hx₂
    rw [List.mem_append] at hx₁
    rcases hx₁ with h1 | h2
    · exact hc_not_seq h1
    · exact hc_not_ad h2

/-! ### §6.1–§6.2 Incremental `Writer` Frontier Model & Completeness -/

/-- Incremental writer state (§6.1): `n` leaves appended, stack of active `(Peak, root)` pairs
    (smallest-height on top, i.e., reverse of `peaks n`), and root seed `kRoot`. -/
structure WriterState (Hash Seed : Type) where
  n     : Nat
  stack : List (Peak × Hash)
  kRoot : Seed

/-- Merge `(b, x)` onto a writer's peak stack, returning `(newPeak, newRoot, mergedSiblings, rest)`
    where `mergedSiblings` lists the merged left-sibling `(Peak, Hash)` pairs tallest-first! -/
def writerMerge {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Peak × Hash)) (b : Peak) (x : Hash) :
    Peak × Hash × List (Peak × Hash) × List (Peak × Hash) :=
  match stack with
  | [] => (b, x, [], [])
  | (topB, left) :: rest =>
    if topB.h == b.h then
      let (pk, root, sibs, rem) := writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)
      (pk, root, sibs ++ [(topB, left)], rem)
    else
      (b, x, [], stack)

/-- Append one leaf digest `d` at index `w.n` using only `O(ctz(n + 1))` hashes and `O(log n)` stack,
    returning the updated `WriterState`, the newly formed peak `(ownPeak, ownRoot)`, and the
    exact tallest-first sibling hashes for its loose proof (§6.2)! -/
def writerPushLeaf {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (w : WriterState Hash Seed) (d : Digest) :
    WriterState Hash Seed × Peak × Hash × List (Peak × Hash) :=
  let salt := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.kRoot 0 w.n
  let leafHash := ops.hashLeaf d salt
  let (pk, root, sibs, rem) := writerMerge ops.hashNode w.stack ⟨0, w.n⟩ leafHash
  (⟨w.n + 1, (pk, root) :: rem, w.kRoot⟩, pk, root, sibs)

/-- Construct the canonical loose-form `PeakProof` emitted by `writerPushLeaf` (§4.2, §6.2). -/
def mkLoosePeakProof {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (sk : PrivKey) (seqId : SeqId) (kRoot : Seed)
    (ownPeak : Peak) (ownRoot : Hash) (sibs : List (Peak × Hash)) (d : Digest) :
    PeakProof PubKey SeqId Seed Hash Digest Sig :=
  let sPeak := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 kRoot ownPeak.h ownPeak.p
  let sig := ops.sign sk (ops.hashSign domain ownRoot seqId ownPeak.h ownPeak.p)
  if ownPeak.h == 0 then
    { author := ops.pubOf sk, seqId := seqId, height := 0, start := ownPeak.p,
      firstHidden := false, runLengths := [1], wideSeeds := true,
      seeds := [sPeak], hashes := [], entries := [d], signature := sig }
  else
    { author := ops.pubOf sk, seqId := seqId, height := ownPeak.h, start := ownPeak.p,
      firstHidden := true, runLengths := [2 ^ ownPeak.h - 1, 1], wideSeeds := true,
      seeds := [sPeak], hashes := sibs.map Prod.snd, entries := [d], signature := sig }

/-- Helper: `writerMerge` produces a valid tiling `[sibs ++ [(⟨0, idx⟩, x)]]` of `pk`
    whose `TilingEval` root equals `root`, and preserves strictly increasing stack heights. -/
theorem writerMerge_spec {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Peak × Hash)) (b : Peak) (x : Hash)
    (hvalid : ValidTiling 0 b.p (stack.reverse.map Prod.fst))
    (hdec : StrictlyDecreasingHeights (stack.reverse.map Prod.fst))
    (halign : b.Aligned) :
    let (pk, root, sibs, rem) := writerMerge hashNode stack b x
    pk.Aligned ∧
    pk.endExcl = b.endExcl ∧
    ValidTiling 0 pk.endExcl (((pk, root) :: rem).reverse.map Prod.fst) ∧
    StrictlyDecreasingHeights (((pk, root) :: rem).reverse.map Prod.fst) ∧
    ValidTiling pk.p (pk.size - b.size) (sibs.map Prod.fst) ∧
    StrictlyDecreasingHeights (sibs.map Prod.fst) ∧
    TilingEval hashNode pk.h pk.p (sibs ++ [(b, x)]) root := by
  have append_single_tiling : ∀ {pos r : Nat} {bs : List Peak} (hd : Peak),
      ValidTiling pos r bs → hd.p = pos + r → hd.Aligned →
      ValidTiling pos (r + hd.size) (bs ++ [hd]) := by
    intro pos r bs hd ht hp hal
    have h1 : ValidTiling (pos + r) hd.size [hd] :=
      ValidTiling.cons hd hp hal (Nat.le_refl _) (by rw [Nat.sub_self]; exact ValidTiling.nil _)
    exact ht.append h1
  have split_last_tiling : ∀ {pos r : Nat} {bs : List Peak} {last : Peak},
      ValidTiling pos r (bs ++ [last]) →
      last.size ≤ r ∧ last.p + last.size = pos + r ∧ last.Aligned ∧
      ValidTiling pos (r - last.size) bs := by
    intro pos r bs last ht
    induction bs generalizing pos r with
    | nil =>
      simp only [List.nil_append] at ht
      cases ht with
      | cons _ hp hal hle hnil =>
        have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
        have hr0 := hzero hnil
        refine ⟨hle, by omega, hal, ?_⟩
        rw [hr0]; exact ValidTiling.nil pos
    | cons b₀ bs' ih =>
      simp only [List.cons_append] at ht
      cases ht with
      | cons _ hp₀ hal₀ hle₀ htail =>
        rcases ih htail with ⟨hlast_le, hlast_end, hlast_al, hvt'⟩
        refine ⟨by omega, by omega, hlast_al, ?_⟩
        refine ValidTiling.cons b₀ hp₀ hal₀ (by omega) ?_
        have hsub : r - last.size - b₀.size = r - b₀.size - last.size := by omega
        rw [hsub]; exact hvt'
  have dec_split_last : ∀ {bs : List Peak} {last : Peak},
      StrictlyDecreasingHeights (bs ++ [last]) →
      StrictlyDecreasingHeights bs ∧ (∀ b' ∈ bs, last.h < b'.h) := by
    intro bs last hd
    induction bs with
    | nil => exact ⟨StrictlyDecreasingHeights.nil, by intro _ h; cases h⟩
    | cons b₀ bs' ih =>
      cases bs' with
      | nil =>
        cases hd with
        | cons hlt _ =>
          refine ⟨StrictlyDecreasingHeights.single b₀, ?_⟩
          intro b' hb'; simp at hb'; subst hb'; exact hlt
      | cons b₁ bs'' =>
        cases hd with
        | cons hlt hrest =>
          rcases ih hrest with ⟨hd_rest, hall_rest⟩
          refine ⟨StrictlyDecreasingHeights.cons hlt hd_rest, ?_⟩
          intro b' hb'
          simp only [List.mem_cons] at hb'
          rcases hb' with rfl | hmem
          · have := hall_rest b₁ (List.mem_cons_self ..); omega
          · exact hall_rest b' (List.mem_cons.mpr hmem)
  have dec_append_single : ∀ {bs : List Peak} {last : Peak},
      StrictlyDecreasingHeights bs →
      (∀ b' ∈ bs, last.h < b'.h) →
      StrictlyDecreasingHeights (bs ++ [last]) := by
    intro bs last hd hall
    induction bs with
    | nil => exact StrictlyDecreasingHeights.single last
    | cons b₀ bs' ih =>
      cases bs' with
      | nil =>
        exact StrictlyDecreasingHeights.cons (hall b₀ (List.mem_cons_self ..))
          (StrictlyDecreasingHeights.single last)
      | cons b₁ bs'' =>
        cases hd with
        | cons hlt hrest =>
          exact StrictlyDecreasingHeights.cons hlt
            (ih hrest (fun b' hb' => hall b' (List.mem_cons_of_mem _ hb')))
  induction stack generalizing b x with
  | nil =>
    dsimp [writerMerge]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      Nat.sub_self]
    have hbp0 : b.p = 0 := by
      have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
      exact hzero hvalid
    refine ⟨halign, trivial, ?_, StrictlyDecreasingHeights.single b, ValidTiling.nil b.p,
      StrictlyDecreasingHeights.nil, TilingEval.single b.h b.p x⟩
    refine ValidTiling.cons b hbp0 halign (by dsimp [Peak.endExcl]; omega) ?_
    have hsub : b.endExcl - b.size = 0 := by dsimp [Peak.endExcl]; omega
    rw [hsub]; exact ValidTiling.nil _
  | cons head rest ih =>
    rcases head with ⟨topB, left⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hvalid hdec
    rcases split_last_tiling hvalid with ⟨htop_le, htop_end, htop_al, hvt_rest⟩
    rcases dec_split_last hdec with ⟨hdec_rest, hall_rest⟩
    dsimp [writerMerge]
    by_cases heq_h : topB.h = b.h
    · have hbeq : (topB.h == b.h) = true := beq_iff_eq.mpr heq_h
      simp only [hbeq, ↓reduceIte]
      have htop_size_eq : topB.size = b.size := by dsimp [Peak.size]; rw [heq_h]
      have hnew_al : (⟨b.h + 1, topB.p⟩ : Peak).Aligned := by
        dsimp [Peak.Aligned, Peak.size]
        -- `topB.p + topB.size = b.p` and `2^b.h ∣ topB.p` and `2^b.h ∣ b.p`!
        -- Wait: `topB` could have `topB.p = (2k+1) * 2^h`? NO! Because every block in `rest`
        -- has height `> topB.h`, so `2^(b.h + 1)` divides every block size in `rest`, hence divides `topB.p`!
        have hdiv_prefix : ∀ {p' r' : Nat} {bs' : List Peak},
            ValidTiling p' r' bs' → (∀ c ∈ bs', b.h + 1 ≤ c.h) →
            2 ^ (b.h + 1) ∣ p' → 2 ^ (b.h + 1) ∣ (p' + r') := by
          intro p' r' bs' hvt' hge' hdvd'
          induction hvt' with
          | nil _ => simpa using hdvd'
          | @cons p₀ r₀ c₀ tl₀ hp₀ _ hle₀ _ ihd =>
            have hc₀ : 2 ^ (b.h + 1) ∣ c₀.size :=
              Nat.pow_dvd_pow 2 (hge' c₀ (List.mem_cons_self ..))
            have hdvd_next := Nat.dvd_add hdvd' hc₀
            have := ihd (fun c hc => hge' c (List.mem_cons_of_mem _ hc)) hdvd_next
            have heq_add : p₀ + c₀.size + (r₀ - c₀.size) = p₀ + r₀ := by omega
            rwa [heq_add] at this
        have hdiv_r := hdiv_prefix hvt_rest (fun c hc => by have := hall_rest c hc; omega) (Nat.dvd_zero _)
        have htop_p_eq : 0 + (b.p - topB.size) = topB.p := by omega
        rwa [htop_p_eq] at hdiv_r
      have hvt_rest' : ValidTiling 0 (⟨b.h + 1, topB.p⟩ : Peak).p (rest.reverse.map Prod.fst) := by
        dsimp; have heq : b.p - topB.size = topB.p := by omega
        rwa [← heq]
      rcases ih ⟨b.h + 1, topB.p⟩ (hashNode left x) hvt_rest' hdec_rest hnew_al with
        ⟨hpk_al, hpk_end, hvt_out, hdec_out, hvt_sibs, hdec_sibs, hev_out⟩
      have hnew_end : (⟨b.h + 1, topB.p⟩ : Peak).endExcl = b.endExcl := by
        dsimp [Peak.endExcl, Peak.size] at htop_end htop_size_eq ⊢; rw [Nat.pow_succ]; omega
      have hnew_size : (⟨b.h + 1, topB.p⟩ : Peak).size = 2 * b.size := by
        dsimp [Peak.size]; rw [Nat.pow_succ]; omega
      have hpk_ge_new : (⟨b.h + 1, topB.p⟩ : Peak).size ≤
          (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.size := by
        have hpos := (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.size_pos
        dsimp [Peak.endExcl] at hpk_end
        have hsub_t : (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.p ≤ topB.p := by
          -- From `hvt_sibs` or `hev_out`
          clear ih
          have hmem_new : (⟨b.h + 1, topB.p⟩, hashNode left x) ∈
              (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).2.2.1 ++
                [(⟨b.h + 1, topB.p⟩, hashNode left x)] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
          have hvt_all := hev_out.validTiling hpk_al
          have hb := hvt_all.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hmem_new)
          exact hb.2.1
        dsimp [Peak.endExcl] at hnew_end ⊢; omega
      refine ⟨hpk_al, hpk_end.trans hnew_end, hvt_out, hdec_out, ?_, ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        have h1 := append_single_tiling topB hvt_sibs (by
          dsimp [Peak.endExcl] at hpk_end hnew_end ⊢; omega) htop_al
        have heq_sz : (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.size -
            (⟨b.h + 1, topB.p⟩ : Peak).size + topB.size =
            (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.size - b.size := by omega
        rwa [heq_sz] at h1
      · simp only [List.map_append, List.map_cons, List.map_nil]
        apply dec_append_single hdec_sibs
        intro c hc
        have hdiv_sibs : 2 ^ (b.h + 1) ∣
            ((writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.size -
              (⟨b.h + 1, topB.p⟩ : Peak).size) := by
          have hh_ge : b.h + 1 ≤ (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.h := by
            refine Classical.byContradiction fun hlt => ?_
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2)
              (by omega : (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.h + 1 ≤ b.h + 1)
            rw [Nat.pow_succ] at this
            dsimp [Peak.size] at hpk_ge_new
            rw [Nat.pow_succ] at hpk_ge_new
            have := Nat.two_pow_pos (writerMerge hashNode rest ⟨b.h + 1, topB.p⟩ (hashNode left x)).1.h
            omega
          exact Nat.dvd_sub (Nat.pow_dvd_pow 2 hh_ge) (Nat.dvd_refl _)
        have hge_of_dvd : ∀ {p' r' : Nat} {bs' : List Peak},
            ValidTiling p' r' bs' → StrictlyDecreasingHeights bs' → 2 ^ (b.h + 1) ∣ r' →
            ∀ c' ∈ bs', b.h + 1 ≤ c'.h := by
          have head_lt_2size : ∀ {px rx : Nat} {hd : Peak} {tl : List Peak},
              ValidTiling px rx (hd :: tl) → StrictlyDecreasingHeights (hd :: tl) →
              rx < 2 * hd.size := by
            intro px rx hd tl ht' hd'
            induction tl generalizing px rx hd with
            | nil =>
              have hcons : ∀ {p₁ r₁ : Nat} {b₁ : Peak} {bs₁ : List Peak},
                  ValidTiling p₁ r₁ (b₁ :: bs₁) → ValidTiling (p₁ + b₁.size) (r₁ - b₁.size) bs₁ := by
                intro p₁ r₁ b₁ bs₁ h; cases h with | cons _ _ _ _ ht => exact ht
              have hnil := hcons ht'
              have hzero : ∀ {p₁ r₁ : Nat}, ValidTiling p₁ r₁ [] → r₁ = 0 := fun h => by cases h; rfl
              have hr0 := hzero hnil; have := hd.size_pos; omega
            | cons c₁ tl₁ ih2 =>
              have hcons : ∀ {p₁ r₁ : Nat} {b₁ : Peak} {bs₁ : List Peak},
                  ValidTiling p₁ r₁ (b₁ :: bs₁) → ValidTiling (p₁ + b₁.size) (r₁ - b₁.size) bs₁ := by
                intro p₁ r₁ b₁ bs₁ h; cases h with | cons _ _ _ _ ht => exact ht
              have htail₁ := hcons ht'
              cases hd' with
              | cons hlt₁ hd₁ =>
                have hih := ih2 htail₁ hd₁
                have hpow : 2 * c₁.size ≤ hd.size := by
                  dsimp [Peak.size]
                  have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : c₁.h + 1 ≤ hd.h)
                  rw [Nat.pow_succ] at this; omega
                omega
          intro p' r' bs' hvt' hd' hdvd'
          induction hvt' with
          | nil _ => intro _ hm; cases hm
          | @cons p₀ r₀ c₀ tl₀ hp₀ _ hle₀ htail₀ ihg =>
            have hr₀_pos : 0 < r₀ := by have := c₀.size_pos; omega
            have hge_r₀ : 2 ^ (b.h + 1) ≤ r₀ := Nat.le_of_dvd hr₀_pos hdvd'
            have hlt_2c : r₀ < 2 * c₀.size :=
              head_lt_2size (ValidTiling.cons c₀ hp₀ ‹c₀.Aligned› hle₀ htail₀) hd'
            have hc₀_ge : b.h + 1 ≤ c₀.h := by
              refine Classical.byContradiction fun hlt => ?_
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : c₀.h + 1 ≤ b.h + 1)
              rw [Nat.pow_succ] at this; dsimp [Peak.size] at hlt_2c; omega
            intro c' hc'
            simp only [List.mem_cons] at hc'
            rcases hc' with rfl | hmem
            · exact hc₀_ge
            · have hd_tl : StrictlyDecreasingHeights tl₀ := by
                cases hd' with | single _ => exact StrictlyDecreasingHeights.nil | cons _ h => exact h
              exact ihg hd_tl (Nat.dvd_sub hdvd' (Nat.pow_dvd_pow 2 hc₀_ge)) c' hmem
        have := hge_of_dvd hvt_sibs hdec_sibs hdiv_sibs c hc
        omega
      · have hsubst : ∀ {h' P' : Nat} {bs' : List (Peak × Hash)} {r' : Hash},
            TilingEval hashNode h' P' (bs' ++ [(⟨b.h + 1, topB.p⟩, hashNode left x)]) r' →
            TilingEval hashNode h' P' ((bs' ++ [(topB, left)]) ++ [(b, x)]) r' := by
          intro h' P' bs' r' hev'
          have hpair : TilingEval hashNode (b.h + 1) topB.p ([(topB, left)] ++ [(b, x)]) (hashNode left x) := by
            have htop_eq : topB = ⟨b.h, topB.p⟩ := by
              rcases topB with ⟨th, tp⟩; dsimp at heq_h; subst heq_h; rfl
            have hb_eq : b = ⟨b.h, topB.p + 2 ^ b.h⟩ := by
              rcases b with ⟨bh, bp⟩; dsimp [Peak.size] at htop_end htop_size_eq ⊢
              have : topB.p + 2 ^ bh = bp := by omega
              rw [this]
            rw [htop_eq, hb_eq]
            exact TilingEval.split (TilingEval.single b.h topB.p left)
              (TilingEval.single b.h (topB.p + 2 ^ b.h) x)
          have hreplace : ∀ {h₀ P₀ : Nat} {pref : List (Peak × Hash)} {r₀ : Hash},
              TilingEval hashNode h₀ P₀ (pref ++ [(⟨b.h + 1, topB.p⟩, hashNode left x)]) r₀ →
              TilingEval hashNode h₀ P₀ (pref ++ ([(topB, left)] ++ [(b, x)])) r₀ := by
            intro h₀ P₀ pref r₀ hte
            generalize hall : pref ++ [(⟨b.h + 1, topB.p⟩, hashNode left x)] = all at hte
            induction hte generalizing pref with
            | single hs Ps xs =>
              cases pref with
              | nil =>
                simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq, Peak.mk.injEq, and_true] at hall
                rcases hall with ⟨⟨rfl, rfl⟩, rfl⟩
                simpa using hpair
              | cons _ _ => simp at hall
            | @split hc Pc bs₁ bs₂ r₁ r₂ hev₁ hev₂ ih₁ ih₂ =>
              have hbs₂_ne : bs₂ ≠ [] := by
                cases hev₂ with
                | single _ _ _ => simp
                | split h₂₁ h₂₂ =>
                  intro hnil
                  have := (List.append_eq_nil_iff.mp hnil).1
                  clear ih₁ ih₂ hall hev₁
                  have hne : ∀ {hx Px : Nat} {bx : List (Peak × Hash)} {rx : Hash},
                      TilingEval hashNode hx Px bx rx → bx ≠ [] := by
                    intro hx Px bx rx h
                    induction h with
                    | single _ _ _ => simp
                    | split _ _ iha _ => intro hn; exact iha (List.append_eq_nil_iff.mp hn).1
                  exact hne h₂₁ this
              rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hbs₂_ne) with ⟨last₂, init₂r, hrev⟩
              have hbs₂_eq : bs₂ = init₂r.reverse ++ [last₂] := by
                have := congrArg List.reverse hrev
                simpa using this
              rw [hbs₂_eq, ← List.append_assoc] at hall
              have hpref_eq : bs₁ ++ init₂r.reverse = pref := List.append_inj_left' hall.symm rfl
              have hlast_eq : last₂ = (⟨b.h + 1, topB.p⟩, hashNode left x) :=
                (List.cons.inj (List.append_inj_right' hall.symm rfl)).1
              subst hlast_eq
              rw [← hpref_eq, List.append_assoc]
              exact TilingEval.split hev₁ (ih₂ hbs₂_eq.symm)
          simpa [List.append_assoc] using hreplace hev'
        exact hsubst hev_out
    · have hbeq : (topB.h == b.h) = false := beq_false_of_ne heq_h
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.sub_self]
      -- Here `b.h < topB.h` because `b.Aligned` and `b.p = topB.p + topB.size` and `2^topB.h ∣ topB.p`,
      -- wait: could `b.h > topB.h`? NO! Because `2^b.h ∣ b.p = topB.p + topB.size`, and `topB.h < b.h`
      -- would mean `2^(topB.h+1) ∣ b.p` while `2^(topB.h+1) ∣ topB.p` (from `rest` having heights `> topB.h`),
      -- contradicting `2^(topB.h+1) ∤ topB.size = 2^topB.h`!
      have hb_lt_top : b.h < topB.h := by
        refine Classical.byContradiction fun hge => ?_
        have hgt : topB.h + 1 ≤ b.h := by omega
        have hdvd_bp : 2 ^ (topB.h + 1) ∣ b.p := Nat.dvd_trans (Nat.pow_dvd_pow 2 hgt) halign
        have hdiv_prefix : ∀ {p' r' : Nat} {bs' : List Peak},
            ValidTiling p' r' bs' → (∀ c ∈ bs', topB.h + 1 ≤ c.h) →
            2 ^ (topB.h + 1) ∣ p' → 2 ^ (topB.h + 1) ∣ (p' + r') := by
          intro p' r' bs' hvt' hge' hdvd'
          induction hvt' with
          | nil _ => simpa using hdvd'
          | @cons p₀ r₀ c₀ tl₀ hp₀ _ hle₀ _ ihd =>
            have hc₀ : 2 ^ (topB.h + 1) ∣ c₀.size :=
              Nat.pow_dvd_pow 2 (hge' c₀ (List.mem_cons_self ..))
            have := ihd (fun c hc => hge' c (List.mem_cons_of_mem _ hc)) (Nat.dvd_add hdvd' hc₀)
            have heq_add : p₀ + c₀.size + (r₀ - c₀.size) = p₀ + r₀ := by omega
            rwa [heq_add] at this
        have hdiv_topP := hdiv_prefix hvt_rest (fun c hc => by have := hall_rest c hc; omega) (Nat.dvd_zero _)
        have htop_p_eq : 0 + (b.p - topB.size) = topB.p := by omega
        rw [htop_p_eq] at hdiv_topP
        have hdvd_sz : 2 ^ (topB.h + 1) ∣ topB.size := by
          have heq : topB.size = b.p - topB.p := by omega
          rw [heq]; exact Nat.dvd_sub hdvd_bp hdiv_topP
        have hle := Nat.le_of_dvd topB.size_pos hdvd_sz
        dsimp [Peak.size] at hle; rw [Nat.pow_succ] at hle; have := Nat.two_pow_pos topB.h; omega
      refine ⟨halign, trivial, ?_, ?_, ValidTiling.nil b.p, StrictlyDecreasingHeights.nil,
        TilingEval.single b.h b.p x⟩
      · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        have hvt_prev : ValidTiling 0 b.p (rest.reverse.map Prod.fst ++ [topB]) := hvalid
        have hvt_next := append_single_tiling b hvt_prev (by simp) halign
        have heq_end : b.p + b.size = b.endExcl := rfl
        rw [heq_end] at hvt_next
        simpa [List.append_assoc] using hvt_next
      · simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        have hdec_prev : StrictlyDecreasingHeights (rest.reverse.map Prod.fst ++ [topB]) := hdec
        have hall_prev : ∀ c ∈ (rest.reverse.map Prod.fst ++ [topB]), b.h < c.h := by
          intro c hc
          rw [List.mem_append] at hc
          rcases hc with h1 | h2
          · have := hall_rest c h1; omega
          · simp at h2; subst h2; exact hb_lt_top
        simpa [List.append_assoc] using dec_append_single hdec_prev hall_prev

/-- **Incremental `Writer` Completeness Theorem (§6.1–§6.2):**
    Starting from any valid `WriterState` (whose stack peaks match `(peaks w.n).reverse`),
    `writerPushLeaf` preserves the `peaks (w.n + 1)` stack invariant and emits a canonical loose
    `PeakProof` that **always passes §5 `verifyProof`**! -/
theorem writerPushLeaf_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey) (seqId : SeqId)
    (w : WriterState Hash Seed) (d : Digest)
    (hbound : w.n + 1 < 2 ^ 64)
    (hstack_peaks : w.stack.reverse.map Prod.fst = peaks w.n) :
    let (w', ownPeak, ownRoot, sibs) := writerPushLeaf ops w d
    let proof := mkLoosePeakProof ops domain sk seqId w.kRoot ownPeak ownRoot sibs d
    w'.n = w.n + 1 ∧
    w'.stack.reverse.map Prod.fst = peaks (w.n + 1) ∧
    verifyProof ops domain proof id = true := by
  dsimp only [writerPushLeaf]
  have hvalid_in : ValidTiling 0 w.n (w.stack.reverse.map Prod.fst) := by
    rw [hstack_peaks]; exact cover_validTiling 0 w.n
  have hdec_in : StrictlyDecreasingHeights (w.stack.reverse.map Prod.fst) := by
    rw [hstack_peaks]; exact peaks_decreasing w.n
  have hal_leaf : (⟨0, w.n⟩ : Peak).Aligned := ⟨w.n, by simp [Peak.size]⟩
  let salt := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.kRoot 0 w.n
  let leafHash := ops.hashLeaf d salt
  have hm := writerMerge_spec ops.hashNode w.stack ⟨0, w.n⟩ leafHash hvalid_in hdec_in hal_leaf
  rcases hmerge : writerMerge ops.hashNode w.stack ⟨0, w.n⟩ leafHash with ⟨ownPeak, ownRoot, sibs, rem⟩
  rw [hmerge] at hm
  rcases hm with ⟨hpk_al, hpk_end, hvt_out, hdec_out, hvt_sibs, hdec_sibs, hev_out⟩
  have hpk_end_eq : ownPeak.endExcl = w.n + 1 := hpk_end
  have hpeaks_eq : (((ownPeak, ownRoot) :: rem).reverse.map Prod.fst) = peaks (w.n + 1) := by
    rw [hpk_end_eq] at hvt_out
    exact validTiling_decreasing_unique hvt_out (cover_validTiling 0 (w.n + 1)) hdec_out (peaks_decreasing (w.n + 1))
  refine ⟨rfl, hpeaks_eq, ?_⟩
  have hpk_ub : ownPeak.p + 2 ^ ownPeak.h < 2 ^ 64 := by
    dsimp [Peak.endExcl, Peak.size] at hpk_end_eq; omega
  have hpk_h_lt : ownPeak.h < 64 := by
    refine Classical.byContradiction fun hge => ?_
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 ≤ ownPeak.h)
    omega
  have hpk_sub_64 : Peak.SubsetOf ownPeak ⟨64, 0⟩ := by
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]; omega
  have hleaf_sub_pk : Peak.SubsetOf ⟨0, w.n⟩ ownPeak := by
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hpk_end_eq ⊢
    have := ownPeak.size_pos; dsimp [Peak.size] at this; omega
  have hsalt_trans : deriveSubseed ops.ggmLeft ops.ggmRight ownPeak.h ownPeak.p
      (deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.kRoot ownPeak.h ownPeak.p) 0 w.n = salt :=
    deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨64, 0⟩ ownPeak ⟨0, w.n⟩ w.kRoot
      (Nat.dvd_zero _) hpk_al (Nat.zero_le _) (show ownPeak.h ≤ 64 by omega) hleaf_sub_pk hpk_sub_64
  have hcov_one : cover w.n 1 = [⟨0, w.n⟩] := cover_aligned_block ⟨0, w.n⟩ hal_leaf
  have hmod : ownPeak.p % 2 ^ ownPeak.h = 0 := Nat.mod_eq_zero_of_dvd hpk_al
  have hub' : ownPeak.p + 2 ^ ownPeak.h < maxLeafBound := by rw [maxLeafBound_eq]; exact hpk_ub
  unfold mkLoosePeakProof verifyProof verifyProofDetail
  by_cases hh0 : ownPeak.h = 0
  · have hbeq : (ownPeak.h == 0) = true := beq_iff_eq.mpr hh0
    simp only [hbeq, ↓reduceIte]
    have hwn_eq : ownPeak.p = w.n := by
      dsimp [Peak.endExcl, Peak.size] at hpk_end_eq; rw [hh0] at hpk_end_eq; simp at hpk_end_eq; omega
    have hroot_eq : ownRoot = leafHash := by
      have hsibs_nil : sibs = [] := by
        dsimp [Peak.size] at hvt_sibs; rw [hh0] at hvt_sibs; simp at hvt_sibs
        cases sibs with
        | nil => rfl
        | cons s _ => cases hvt_sibs with | cons _ _ _ hle _ => have := s.1.size_pos; omega
      rw [hsibs_nil, List.nil_append] at hev_out
      have hsingle : ∀ {hx Px : Nat} {bh : Peak × Hash} {rx : Hash},
          TilingEval ops.hashNode hx Px [bh] rx → rx = bh.2 := by
        intro hx Px bh rx h
        generalize hbs : [bh] = bs_all at h
        induction h with
        | single _ _ _ => injection hbs with h1; rw [h1]
        | split h1 h2 _ _ =>
          exfalso
          have hne : ∀ {ha Pa : Nat} {ba : List (Peak × Hash)} {ra : Hash},
              TilingEval ops.hashNode ha Pa ba ra → 1 ≤ ba.length := by
            intro ha Pa ba ra h'; induction h' with
            | single _ _ _ => exact Nat.le_refl 1
            | split _ _ iha ihb => simp; omega
          have := hne h1; have := hne h2
          have := congrArg List.length hbs
          simp at this; omega
      exact hsingle hev_out
    have hhdr : headerChecksOk ops {
        author := ops.pubOf sk, seqId := seqId, height := 0, start := ownPeak.p,
        firstHidden := false, runLengths := [1], wideSeeds := true,
        seeds := [deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.kRoot ownPeak.h ownPeak.p],
        hashes := [], entries := [d],
        signature := ops.sign sk (ops.hashSign domain ownRoot seqId ownPeak.h ownPeak.p) } = true := by
      unfold headerChecksOk
      simp [hlawful.valid_pubOf sk, hwn_eq, maxLeafBound_eq, hbound, sumLengths, Nat.mod_one]
    rw [hhdr]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dsimp [expandRuns, parseRuns, obtainBlockSeeds]
    rw [hwn_eq, hcov_one]
    have hself : deriveSubseed ops.ggmLeft ops.ggmRight 0 w.n
        (deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.kRoot ownPeak.h w.n) 0 w.n = salt := by
      rw [← hsalt_trans, hh0, hwn_eq]
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      expandBlockSeeds, streamBlockSalts, List.append_nil, unitBlocks, feedBlocks, pushAndMerge]
    rw [hself]
    have hsig_ok : ops.verify (ops.pubOf sk)
        (ops.hashSign domain (ops.hashLeaf d salt) seqId 0 w.n)
        (ops.sign sk (ops.hashSign domain ownRoot seqId ownPeak.h w.n)) = true := by
      rw [hroot_eq, hh0]; exact hlawful.verify_sign sk _
    simp [hsig_ok]
  · have hbeq : (ownPeak.h == 0) = false := beq_false_of_ne hh0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hpow_ge2 : 2 ≤ 2 ^ ownPeak.h := by
      obtain ⟨c, hc⟩ : ∃ c, ownPeak.h = c + 1 := ⟨ownPeak.h - 1, by omega⟩
      rw [hc, Nat.pow_succ]; have := Nat.two_pow_pos c; omega
    have hhdr : headerChecksOk ops {
        author := ops.pubOf sk, seqId := seqId, height := ownPeak.h, start := ownPeak.p,
        firstHidden := true, runLengths := [2 ^ ownPeak.h - 1, 1], wideSeeds := true,
        seeds := [deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.kRoot ownPeak.h ownPeak.p],
        hashes := sibs.map Prod.snd, entries := [d],
        signature := ops.sign sk (ops.hashSign domain ownRoot seqId ownPeak.h ownPeak.p) } = true := by
      unfold headerChecksOk
      have h1 : 1 ≤ 2 ^ ownPeak.h - 1 := by omega
      have hsum : sumLengths [2 ^ ownPeak.h - 1, 1] = 2 ^ ownPeak.h := by dsimp [sumLengths]; omega
      simp [hlawful.valid_pubOf sk, hpk_h_lt, hmod, hub', h1, hsum]
    rw [hhdr]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    -- Show `sibs.map Prod.fst = cover ownPeak.p (2 ^ ownPeak.h - 1)` by `validTiling_decreasing_unique`!
    have hdiv_cov : ∀ k, 2 ^ k ≤ 2 ^ ownPeak.h - 1 → 2 ^ k ∣ ownPeak.p := by
      intro k hk
      have hk_le : k ≤ ownPeak.h := by
        refine Classical.byContradiction fun hgt => ?_
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : ownPeak.h ≤ k)
        omega
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk_le) hpk_al
    have hsibs_eq_cov : sibs.map Prod.fst = cover ownPeak.p (2 ^ ownPeak.h - 1) := by
      dsimp [Peak.size] at hvt_sibs
      exact validTiling_decreasing_unique hvt_sibs (cover_validTiling ownPeak.p (2 ^ ownPeak.h - 1))
        hdec_sibs (cover_zero_decreasing ownPeak.p (2 ^ ownPeak.h - 1) hdiv_cov)
    dsimp [expandRuns, Bool.not, parseRuns]
    rw [← hsibs_eq_cov]
    have hlen_sibs : (sibs.map Prod.snd).length = (sibs.map Prod.fst).length := by simp
    have hnot_lt : ¬ ((sibs.map Prod.snd).length < (sibs.map Prod.fst).length) := by omega
    simp only [hnot_lt, ↓reduceIte]
    have hpos_wn : ownPeak.p + (2 ^ ownPeak.h - 1) = w.n := by
      dsimp [Peak.endExcl, Peak.size] at hpk_end_eq; omega
    rw [hpos_wn, hcov_one]
    simp only [obtainBlockSeeds, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
      expandBlockSeeds, streamBlockSalts, List.append_nil, List.drop_succ_cons, List.drop_zero,
      unitBlocks]
    rw [hsalt_trans]
    have htake_sibs : (sibs.map Prod.snd).take (sibs.map Prod.fst).length = sibs.map Prod.snd :=
      List.take_of_length_le (by omega)
    have hdrop_sibs : (sibs.map Prod.snd).drop (sibs.map Prod.fst).length = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [htake_sibs, hdrop_sibs]
    simp only [List.isEmpty_nil, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hzip_sibs : ∀ (xs : List (Peak × Hash)), (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
      intro xs; induction xs with | nil => rfl | cons p ps ihs => simp [ihs]
    rw [hzip_sibs sibs]
    have hfeed := hev_out.feedBlocks_eq ops.hashNode [] (by intro _ h; cases h)
    dsimp [pushAndMerge] at hfeed
    simp only [List.map_append, List.map_cons, List.map_nil] at hfeed ⊢
    rw [hfeed]
    simp [hlawful.verify_sign sk _]

/-! ### §7.1 / §7.2 Non-Blocking `SequenceTracker` Step Admission & Fallback Conversion -/

/-- Convert a loose-form `PeakProof` at leaf `k = start + 2^height - 1` from
    `wideSeeds = true` (`seeds = [sRoot]`) to its §7.2 self-contained 1-leaf sliced proof
    (`wideSeeds = false`, `seeds = [salt[k]]`). -/
def convertLooseToFallback {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig :=
  let k := proof.start + 2 ^ proof.height - 1
  let seeds' := match proof.seeds with
    | [sRoot] => [deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sRoot 0 k]
    | other => other
  { proof with
    wideSeeds := false
    seeds := seeds' }

/-- Shape predicate for a canonical loose-form proof (§4.2). -/
def IsLooseForm {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : Prop :=
  proof.wideSeeds = true ∧
  ((proof.height = 0 ∧ proof.firstHidden = false ∧ proof.runLengths = [1]) ∨
   (0 < proof.height ∧ proof.firstHidden = true ∧
     proof.runLengths = [2 ^ proof.height - 1, 1]))

/-- **§7.2 Fallback Authenticity Theorem:**
    Whenever a canonical loose-form proof passes stateless §5 `verifyProof`, converting it via
    `convertLooseToFallback` produces a proof with `wideSeeds = false` (erasing the peak-wide
    seed!) that **also passes §5 `verifyProof`**. -/
theorem convertLooseToFallback_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (hloose : IsLooseForm proof)
    (resolve : DigestRef → Digest)
    (hv : verifyProof ops domain proof resolve = true) :
    let fb := convertLooseToFallback ops proof
    fb.wideSeeds = false ∧ verifyProof ops domain fb resolve = true := by
  refine ⟨rfl, ?_⟩
  rcases hloose with ⟨hwide, hcase⟩
  let fb := convertLooseToFallback ops proof
  have hf_hdr : headerChecksOk ops fb = headerChecksOk ops proof := rfl
  have hf_seq : fb.seqId = proof.seqId := rfl
  have hf_mh : fb.height = proof.height := rfl
  have hf_ms : fb.start = proof.start := rfl
  have hf_fh : fb.firstHidden = proof.firstHidden := rfl
  have hf_rl : fb.runLengths = proof.runLengths := rfl
  have hf_ws : fb.wideSeeds = false := rfl
  have hf_hashes : fb.hashes = proof.hashes := rfl
  have hf_entries : fb.entries = proof.entries := rfl
  have hf_author : fb.author = proof.author := rfl
  have hf_sig : fb.signature = proof.signature := rfl
  change verifyProof ops domain fb resolve = true
  unfold verifyProof verifyProofDetail at hv ⊢
  rw [hf_hdr, hf_author, hf_seq, hf_mh, hf_ms, hf_fh, hf_rl, hf_ws, hf_hashes, hf_entries, hf_sig]
  split at hv; · cases hv
  next hnot_hdr =>
  simp only [hnot_hdr]
  cases hseeds : proof.seeds with
  | nil => simp only [hseeds] at hv; cases hv
  | cons sRoot tailS =>
    cases tailS with
    | cons _ _ => simp only [hseeds] at hv; cases hv
    | nil =>
      have hf_seeds : fb.seeds =
          [deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sRoot 0
            (proof.start + 2 ^ proof.height - 1)] := by
        dsimp only [fb, convertLooseToFallback]; rw [hseeds]
      simp only [hseeds] at hv
      simp only [Bool.false_eq_true, ↓reduceIte, hf_seeds]
      let k := proof.start + 2 ^ proof.height - 1
      let saltK := deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sRoot 0 k
      have hcov1 : ∀ q, cover q 1 = [⟨0, q⟩] := fun q =>
        cover_aligned_block ⟨0, q⟩ ⟨q, by simp [Peak.size]⟩
      have hobs : ∀ q,
          obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.height proof.start none
              [⟨0, q⟩] [deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sRoot 0 q] =
            obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.height proof.start (some sRoot)
              [⟨0, q⟩] [] := fun _ => rfl
      have hparse_eq :
          parseRuns ops resolve proof.height proof.start none proof.start
              (expandRuns proof.firstHidden proof.runLengths) [saltK] proof.hashes proof.entries =
            parseRuns ops resolve proof.height proof.start (some sRoot) proof.start
              (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries := by
        rcases hcase with ⟨hh0, hfh, hrl⟩ | ⟨hh_pos, hfh, hrl⟩
        · rw [hfh, hrl]
          have hk_eq : k = proof.start := by dsimp only [k]; rw [hh0]; simp
          dsimp only [saltK]; rw [hk_eq]
          dsimp only [expandRuns, parseRuns]
          rw [hcov1 proof.start, hobs proof.start]
        · rw [hfh, hrl]
          have hpow_ge2 : 2 ≤ 2 ^ proof.height := by
            obtain ⟨c, hc⟩ : ∃ c, proof.height = c + 1 := ⟨proof.height - 1, by omega⟩
            rw [hc, Nat.pow_succ]; have := Nat.two_pow_pos c; omega
          have hpos_k : proof.start + (2 ^ proof.height - 1) = k := by dsimp only [k]; omega
          dsimp only [expandRuns, Bool.not, parseRuns]
          by_cases hlen_h :
              proof.hashes.length < (cover proof.start (2 ^ proof.height - 1)).length
          · simp only [hlen_h, ↓reduceIte]
          · simp only [hlen_h, ↓reduceIte, hpos_k]
            rw [hcov1 k]
            dsimp only [saltK]; rw [hobs k]
      dsimp only [k, saltK] at hparse_eq
      rw [hparse_eq]
      exact hv

/-- Stored active peak entry in `SequenceTracker` (§7). -/
structure PeakState (Hash Seed Sig : Type) where
  peak      : Peak
  root      : Hash
  seed      : Seed
  signature : Sig

/-- Per-`(author, seqId)` state in `SequenceTracker` (§7). -/
structure SeqHistory (Digest Hash Seed Sig : Type) where
  n      : Nat
  stack  : List (PeakState Hash Seed Sig)
  leaves : List Digest

/-- Outcome of §7.1 / §7.2 loose-step admission. -/
inductive StepAdmissionOutcome (Digest Hash Seed SeqId PubKey DigestRef Sig : Type) where
  | advanced (nextState : SeqHistory Digest Hash Seed Sig)
  | fallback (unchangedState : SeqHistory Digest Hash Seed Sig)
      (standaloneProof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)

/-- Total, non-blocking §7.1 / §7.2 step admission model (covering `m ≥ 0` adopted leaves). -/
def admitStepModel {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    [DecidableEq Digest] [DecidableEq Seed] [DecidableEq Hash]
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) (seqId : SeqId)
    (state : SeqHistory Digest Hash Seed Sig)
    (k : Nat) (c : Digest) (adopted : List Digest)
    (extra : List (Seed × Sig))
    (ownProof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (ownRoot : Hash)
    (causalChecksOk : Bool) :
    StepAdmissionOutcome Digest Hash Seed SeqId PubKey DigestRef Sig :=
  if k < adopted.length || state.n != k - adopted.length || !causalChecksOk || adopted.contains c then
    .fallback state (convertLooseToFallback ops ownProof)
  else
    match ownProof.seeds with
    | [sOwn] =>
      let newLeaves := adopted ++ [c]
      let newPeaks := (peaks (k + 1)).filter (fun b => decide (state.n < b.endExcl))
      let allSeedSigs := extra ++ [(sOwn, ownProof.signature)]
      if newPeaks.length != allSeedSigs.length then
        .fallback state (convertLooseToFallback ops ownProof)
      else
        let rec checkPeaks :
            List (Peak × (Seed × Sig)) → Nat → Option (List (PeakState Hash Seed Sig))
          | [], _ => some []
          | (mBlk, (s, sig)) :: rest, idx =>
            let merged := state.stack.filter (fun e =>
              decide (mBlk.p ≤ e.peak.p ∧ e.peak.endExcl ≤ state.n))
            let seedsOk := merged.all (fun e =>
              e.seed == deriveSubseed ops.ggmLeft ops.ggmRight mBlk.h mBlk.p s e.peak.h e.peak.p)
            let initStack := merged.map (fun e => (e.peak.h, e.root))
            let startLeaf := Nat.max mBlk.p state.n
            let leafCount := mBlk.endExcl - startLeaf
            let sliceDigests := (newLeaves.drop (startLeaf - state.n)).take leafCount
            let leafPairs := (List.range sliceDigests.length).zip sliceDigests
            let leafBlocks := leafPairs.map (fun (off, d) =>
              let leafIdx := startLeaf + off
              let salt := deriveSubseed ops.ggmLeft ops.ggmRight mBlk.h mBlk.p s 0 leafIdx
              (0, ops.hashLeaf d salt))
            let folded := feedBlocks ops.hashNode initStack leafBlocks
            match folded with
            | [(topH, root)] =>
              let isOwnPk := idx + 1 == allSeedSigs.length
              let sigOk := ops.verify author (ops.hashSign domain root seqId mBlk.h mBlk.p) sig
              let rootOk := !isOwnPk || (root == ownRoot)
              if seedsOk && topH == mBlk.h && rootOk && sigOk then
                match checkPeaks rest (idx + 1) with
                | none => none
                | some tailEntries =>
                  some (⟨mBlk, root, s, sig⟩ :: tailEntries)
              else none
            | _ => none
        match checkPeaks (newPeaks.zip allSeedSigs) 0 with
        | none => .fallback state (convertLooseToFallback ops ownProof)
        | some built =>
          let firstP := match newPeaks.head? with | some b => b.p | none => state.n
          let kept := state.stack.filter (fun e => decide (e.peak.endExcl ≤ firstP))
          .advanced ⟨k + 1, built.reverse ++ kept, state.leaves ++ newLeaves⟩
    | _ =>
      .fallback state (convertLooseToFallback ops ownProof)

/-- Invariant of a tracked `SeqHistory` (§7):
    1. `leaves.length = n`,
    2. stored stack peaks equal `(peaks n).reverse` (valid tiling of `[0, n)`), and
    3. every stored `PeakState` carries a valid signature under `(domain, author, seqId)`. -/
structure SeqHistoryInv {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) (seqId : SeqId)
    (state : SeqHistory Digest Hash Seed Sig) : Prop where
  leaves_len : state.leaves.length = state.n
  stack_peaks : state.stack.reverse.map PeakState.peak = peaks state.n
  sigs_valid : ∀ e ∈ state.stack,
    ops.verify author (ops.hashSign domain e.root seqId e.peak.h e.peak.p) e.signature = true

/-- Helper: any two prefixes of `peaks n` and `peaks (k + 1)` with `endExcl ≤ firstP` match! -/
private theorem peaks_prefix_eq_of_filter (n m : Nat) (hnm : n ≤ m)
    (firstP : Nat)
    (hfirstP : firstP = match (peaks m).filter (fun b => decide (n < b.endExcl)) |>.head? with
      | some b => b.p | none => n) :
    (peaks n).filter (fun b => decide (b.endExcl ≤ firstP)) ++
      (peaks m).filter (fun b => decide (n < b.endExcl)) = peaks m := by
  -- Note: `peaks m` is partitioned into a prefix with `endExcl ≤ n` and a suffix with `n < endExcl`
  -- because peaks in `peaks m` are adjacent and non-overlapping left-to-right!
  have part_split : ∀ (p r : Nat) (bs : List Peak), ValidTiling p r bs →
      ∃ pref suff, bs = pref ++ suff ∧
        (∀ b ∈ pref, b.endExcl ≤ n) ∧
        (∀ b ∈ suff, n < b.endExcl) := by
    intro p r bs hvt
    induction hvt with
    | nil _ => exact ⟨[], [], rfl, (by intro _ h; cases h), (by intro _ h; cases h)⟩
    | @cons p₀ r₀ b tl hp₀ _ hle₀ htail ih =>
      by_cases hle : b.endExcl ≤ n
      · rcases ih with ⟨pref, suff, heq, hpr, hsu⟩
        refine ⟨b :: pref, suff, by simp [heq], ?_, hsu⟩
        intro c hc; simp only [List.mem_cons] at hc
        rcases hc with rfl | hm; exact hle; exact hpr c hm
      · refine ⟨[], b :: tl, rfl, (by intro _ h; cases h), ?_⟩
        intro c hc; simp only [List.mem_cons] at hc
        rcases hc with rfl | hm
        · omega
        · have hbnd := htail.mem_bounds hm
          have := c.size_pos
          dsimp [Peak.endExcl] at hle hbnd ⊢; omega
  rcases part_split 0 m (peaks m) (cover_validTiling 0 m) with ⟨pref, suff, hpm_eq, hpref_le, hsuff_gt⟩
  have hsuff_eq : (peaks m).filter (fun b => decide (n < b.endExcl)) = suff := by
    rw [hpm_eq, List.filter_append]
    have h1 : pref.filter (fun b => decide (n < b.endExcl)) = [] :=
      List.filter_eq_nil_iff.mpr (fun b hb => by have := hpref_le b hb; simp; omega)
    have h2 : suff.filter (fun b => decide (n < b.endExcl)) = suff :=
      List.filter_eq_self.mpr (fun b hb => decide_eq_true (hsuff_gt b hb))
    rw [h1, h2, List.nil_append]
  rw [hsuff_eq] at hfirstP ⊢
  -- Helper: total length of a valid tiling `bs`
  have tiling_sum : ∀ {p r : Nat} {bs₁ bs₂ : List Peak},
      ValidTiling p r (bs₁ ++ bs₂) →
      ∃ mid, ValidTiling p mid bs₁ ∧ ValidTiling (p + mid) (r - mid) bs₂ ∧ mid ≤ r := by
    intro p r bs₁ bs₂ hvt
    induction bs₁ generalizing p r with
    | nil => exact ⟨0, ValidTiling.nil p, by simpa using hvt, Nat.zero_le _⟩
    | cons b bs' ih =>
      simp only [List.cons_append] at hvt
      cases hvt with
      | cons _ hp hal hle htail =>
        rcases ih htail with ⟨mid, ht₁, ht₂, hmid_le⟩
        refine ⟨b.size + mid, ValidTiling.cons b hp hal (by omega) (by
          have : b.size + mid - b.size = mid := by omega
          rw [this]; exact ht₁), ?_, by omega⟩
        have h1 : p + b.size + mid = p + (b.size + mid) := by omega
        have h2 : r - b.size - mid = r - (b.size + mid) := by omega
        rwa [h1, h2] at ht₂
  have hvt_m : ValidTiling 0 m (peaks m) := cover_validTiling 0 m
  rw [hpm_eq] at hvt_m
  rcases tiling_sum hvt_m with ⟨mid, hvt_pref, hvt_suff, hmid_le⟩
  have hcons_tiling : ∀ {p r : Nat} {b : Peak} {tl : List Peak},
      ValidTiling p r (b :: tl) → b.p = p ∧ b.Aligned := by
    intro p r b tl h; cases h with | cons _ hp hal _ _ => exact ⟨hp, hal⟩
  have hfirstP_eq : firstP = mid := by
    cases suff with
    | nil =>
      have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
      have hm_eq := hzero hvt_suff
      have hmid_le_n : mid ≤ n := by
        cases pref with
        | nil =>
          have h0 := hzero hvt_pref; omega
        | cons _ _ =>
          have hmem_last : ∀ {px rx : Nat} {xs : List Peak}, xs ≠ [] → ValidTiling px rx xs →
              ∃ b ∈ xs, b.endExcl = px + rx := by
            intro px rx xs hne hvt'
            induction hvt' with
            | nil _ => contradiction
            | @cons p₀ r₀ b₀ tl₀ hp₀ _ hle₀ htail₀ ihx =>
              cases tl₀ with
              | nil =>
                have h0 := hzero htail₀
                exact ⟨b₀, List.mem_cons_self .., by dsimp [Peak.endExcl]; omega⟩
              | cons _ _ =>
                rcases ihx (by simp) with ⟨b', hb', hend'⟩
                exact ⟨b', List.mem_cons_of_mem _ hb', by omega⟩
          rcases hmem_last (by simp) hvt_pref with ⟨b', hb', hend'⟩
          have := hpref_le b' hb'; omega
      dsimp at hfirstP; omega
    | cons s₀ ss =>
      have hs₀_p := (hcons_tiling hvt_suff).1
      dsimp at hfirstP; rw [hfirstP, hs₀_p]; omega
  rw [hfirstP_eq]
  -- Now show `(peaks n).filter (·.endExcl ≤ mid) = pref`!
  -- First, `mid ≤ n` (since every peak in `pref` has `endExcl ≤ n`, and `pref` tiles `[0, mid)`).
  have hmid_le_n : mid ≤ n := by
    cases pref with
    | nil =>
      have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
      have := hzero hvt_pref; omega
    | cons _ _ =>
      have hmem_last : ∀ {px rx : Nat} {xs : List Peak}, xs ≠ [] → ValidTiling px rx xs →
          ∃ b ∈ xs, b.endExcl = px + rx := by
        intro px rx xs hne hvt'
        induction hvt' with
        | nil _ => contradiction
        | @cons p₀ r₀ b₀ tl₀ hp₀ _ hle₀ htail₀ ihx =>
          cases tl₀ with
          | nil =>
            have hzero : ∀ {px' rx' : Nat}, ValidTiling px' rx' [] → rx' = 0 := fun h => by cases h; rfl
            have h0 := hzero htail₀
            exact ⟨b₀, List.mem_cons_self .., by dsimp [Peak.endExcl]; omega⟩
          | cons _ _ =>
            rcases ihx (by simp) with ⟨b', hb', hend'⟩
            exact ⟨b', List.mem_cons_of_mem _ hb', by omega⟩
      rcases hmem_last (by simp) hvt_pref with ⟨b', hb', hend'⟩
      have := hpref_le b' hb'; omega
  -- `pref` is strictly decreasing (prefix of `peaks m`), and `cover mid (n - mid)` is strictly decreasing
  -- with heights strictly less than every peak in `pref` (since `n - mid < s₀.size` when `suff = s₀ :: _`
  -- and every peak in `pref` has height `> s₀.h`, or `mid = n` when `suff = []`)!
  have hdec_m := peaks_decreasing m
  rw [hpm_eq] at hdec_m
  have dec_prefix : ∀ {xs ys : List Peak}, StrictlyDecreasingHeights (xs ++ ys) →
      StrictlyDecreasingHeights xs ∧ ∀ x ∈ xs, ∀ y ∈ ys, y.h < x.h := by
    intro xs ys hd
    induction xs with
    | nil => exact ⟨StrictlyDecreasingHeights.nil, by intro _ h; cases h⟩
    | cons x xs' ihx =>
      cases xs' with
      | nil =>
        refine ⟨StrictlyDecreasingHeights.single x, ?_⟩
        intro a ha y hy; simp at ha; subst ha
        cases ys with
        | nil => cases hy
        | cons y₀ ys' =>
          cases hd with
          | cons hlt hrest =>
            have hle_y : ∀ {zs : List Peak}, StrictlyDecreasingHeights zs →
                ∀ z₀ zs' z, zs = z₀ :: zs' → z ∈ zs → z.h ≤ z₀.h := by
              intro zs hdz; induction hdz with
              | nil => intro _ _ _ h; cases h
              | single b => intro _ _ _ h hm; injection h with h1; subst h1; simp at hm; subst hm; exact Nat.le_refl _
              | @cons b₁ b₂ rt hlt' _ ihz =>
                intro z₀ zs' z h hm; injection h with h1 _; subst h1
                simp only [List.mem_cons] at hm
                rcases hm with rfl | hm'
                · exact Nat.le_refl _
                · have := ihz b₂ rt z rfl (List.mem_cons.mpr hm'); omega
            have := hle_y hrest y₀ ys' y rfl hy; omega
      | cons x₂ xs'' =>
        cases hd with
        | cons hlt hrest =>
          rcases ihx hrest with ⟨hd', hall'⟩
          refine ⟨StrictlyDecreasingHeights.cons hlt hd', ?_⟩
          intro a ha y hy
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hm
          · have := hall' x₂ (List.mem_cons_self ..) y hy; omega
          · exact hall' a (List.mem_cons.mpr hm) y hy
  rcases dec_prefix hdec_m with ⟨hdec_pref, hpref_gt_suff⟩
  have hpeaks_n_eq : peaks n = pref ++ cover mid (n - mid) := by
    have hcov_m : ValidTiling (0 + mid) (n - mid) (cover mid (n - mid)) := by
      simpa using cover_validTiling mid (n - mid)
    have hvt_join : ValidTiling 0 n (pref ++ cover mid (n - mid)) := by
      have h1 := hvt_pref.append hcov_m
      have heq : mid + (n - mid) = n := by omega
      rwa [heq] at h1
    apply validTiling_decreasing_unique (cover_validTiling 0 n) hvt_join (peaks_decreasing n)
    have hdiv_mid : ∀ k, 2 ^ k ≤ n - mid → 2 ^ k ∣ mid := by
      intro k hk
      cases suff with
      | nil =>
        have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
        have := hzero hvt_suff; omega
      | cons s₀ ss =>
        rcases hcons_tiling hvt_suff with ⟨hs₀_p, hs₀_al⟩
        have hs₀_gt : n < mid + s₀.size := by
          have := hsuff_gt s₀ (List.mem_cons_self ..)
          dsimp [Peak.endExcl] at this; omega
        have hk_le : k ≤ s₀.h := by
          refine Classical.byContradiction fun hgt => ?_
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : s₀.h ≤ k)
          dsimp [Peak.size] at hs₀_gt; omega
        have hmid_eq : mid = s₀.p := by omega
        rw [hmid_eq]
        exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk_le) hs₀_al
    have hdec_cov := cover_zero_decreasing mid (n - mid) hdiv_mid
    have dec_app : ∀ {xs ys : List Peak},
        StrictlyDecreasingHeights xs → StrictlyDecreasingHeights ys →
        (∀ x ∈ xs, ∀ y ∈ ys, y.h < x.h) →
        StrictlyDecreasingHeights (xs ++ ys) := by
      intro xs ys hdx hdy hall
      induction xs with
      | nil => exact hdy
      | cons x xs' ihx =>
        cases xs' with
        | nil =>
          cases ys with
          | nil => exact StrictlyDecreasingHeights.single x
          | cons y₀ ys' =>
            exact StrictlyDecreasingHeights.cons
              (hall x (List.mem_cons_self ..) y₀ (List.mem_cons_self ..)) hdy
        | cons x₂ xs'' =>
          cases hdx with
          | cons hlt hrest =>
            exact StrictlyDecreasingHeights.cons hlt
              (ihx hrest (fun a ha y hy => hall a (List.mem_cons_of_mem _ ha) y hy))
    apply dec_app hdec_pref hdec_cov
    intro x hx y hy
    cases suff with
    | nil =>
      have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
      have hm_eq := hzero hvt_suff
      have hnm_z : n - mid = 0 := by omega
      rw [hnm_z, cover.eq_def] at hy; simp at hy
    | cons s₀ ss =>
      have hx_gt_s₀ : s₀.h < x.h := hpref_gt_suff x hx s₀ (List.mem_cons_self ..)
      have hy_bnd := (cover_validTiling mid (n - mid)).mem_bounds hy
      have hs₀_p := (hcons_tiling hvt_suff).1
      have hs₀_gt : n < mid + s₀.size := by
        have := hsuff_gt s₀ (List.mem_cons_self ..)
        dsimp [Peak.endExcl] at this; omega
      have hy_le_s₀ : y.h ≤ s₀.h := by
        refine Classical.byContradiction fun hgt => ?_
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : s₀.h ≤ y.h)
        dsimp [Peak.endExcl, Peak.size] at hy_bnd hs₀_gt; omega
      omega
  rw [hpeaks_n_eq, List.filter_append]
  have h1 : pref.filter (fun b => decide (b.endExcl ≤ mid)) = pref := by
    apply List.filter_eq_self.mpr
    intro b hb
    have := hvt_pref.mem_bounds hb
    exact decide_eq_true (by omega)
  have h2 : (cover mid (n - mid)).filter (fun b => decide (b.endExcl ≤ mid)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b hb
    have := (cover_validTiling mid (n - mid)).mem_bounds hb
    have := b.size_pos
    simp only [decide_eq_true_eq]; dsimp [Peak.endExcl]; omega
  rw [h1, h2, List.append_nil, ← hpm_eq]

/-- Specification of valid `admitStepModel` post-states (§7.1 / §7.2):
    - `.advanced nextState` preserves the FULL `SeqHistoryInv` at `k + 1` (exact `peaks (k + 1)`
      stack, `leaves.length = k + 1`, and every stored `PeakState` carries a valid signature!),
    - `.fallback outState fbProof` leaves `state` unchanged and emits a valid `wideSeeds = false`
      standalone `PeakProof`! -/
def StepOutcomeValid {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) (seqId : SeqId)
    (state : SeqHistory Digest Hash Seed Sig)
    (k : Nat) (resolve : DigestRef → Digest) :
    StepAdmissionOutcome Digest Hash Seed SeqId PubKey DigestRef Sig → Prop
  | .advanced nextState =>
    nextState.n = k + 1 ∧ SeqHistoryInv ops domain author seqId nextState
  | .fallback outState fbProof =>
    outState = state ∧ fbProof.wideSeeds = false ∧ verifyProof ops domain fbProof resolve = true

/-- **§7.1 / §7.2 Non-Blocking, Fallback Safety & `.advanced` Invariant Theorem:**
    `admitStepModel` is total (never blocks/deadlocks), preserves `SeqHistoryInv` (exact
    `peaks (k + 1)` stack and valid signatures) on every `.advanced` outcome, and leaves `state`
    strictly unchanged with a verified `wideSeeds = false` standalone proof on every `.fallback`! -/
theorem admitStepModel_sound
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    [DecidableEq Digest] [DecidableEq Seed] [DecidableEq Hash]
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) (seqId : SeqId)
    (state : SeqHistory Digest Hash Seed Sig)
    (hinv : SeqHistoryInv ops domain author seqId state)
    (k : Nat) (c : Digest) (adopted : List Digest)
    (extra : List (Seed × Sig))
    (ownProof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (ownRoot : Hash) (causalChecksOk : Bool)
    (hloose : IsLooseForm ownProof)
    (resolve : DigestRef → Digest)
    (hv : verifyProof ops domain ownProof resolve = true) :
    StepOutcomeValid ops domain author seqId state k resolve
      (admitStepModel ops domain author seqId state k c adopted extra ownProof ownRoot causalChecksOk) := by
  have hfb : StepOutcomeValid ops domain author seqId state k resolve
      (.fallback state (convertLooseToFallback ops ownProof)) :=
    ⟨rfl, (convertLooseToFallback_verifies ops domain ownProof hloose resolve hv).1,
          (convertLooseToFallback_verifies ops domain ownProof hloose resolve hv).2⟩
  unfold admitStepModel
  by_cases hguard : (k < adopted.length || state.n != k - adopted.length || !causalChecksOk || adopted.contains c) = true
  · simp only [hguard, ↓reduceIte]; exact hfb
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    have hcont : ¬ (k < adopted.length) ∧ state.n = k - adopted.length := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hguard
      exact ⟨hguard.1.1.1, Classical.byContradiction hguard.1.1.2⟩
    cases hsd : ownProof.seeds with
    | nil => exact hfb
    | cons sOwn tail =>
      cases tail with
      | cons _ _ => exact hfb
      | nil =>
        dsimp only
        let newPeaks := (peaks (k + 1)).filter (fun b => decide (state.n < b.endExcl))
        let allSeedSigs := extra ++ [(sOwn, ownProof.signature)]
        split
        · exact hfb
        · next hlen =>
          have hlen_eq : newPeaks.length = allSeedSigs.length := by
            simp only [bne_iff_ne] at hlen; exact Classical.byContradiction hlen
          -- Helper lemma on `checkPeaks`: every returned entry has the exact matching `Peak` and a valid signature!
          have hcheck_spec : ∀ (pairs : List (Peak × (Seed × Sig))) (idx : Nat)
              (built : List (PeakState Hash Seed Sig)),
              admitStepModel.checkPeaks ops domain author seqId state ownRoot (adopted ++ [c])
                allSeedSigs pairs idx = some built →
              built.map PeakState.peak = pairs.map Prod.fst ∧
              ∀ e ∈ built, ops.verify author (ops.hashSign domain e.root seqId e.peak.h e.peak.p) e.signature = true := by
            intro pairs
            induction pairs with
            | nil =>
              intro idx built h
              dsimp [admitStepModel.checkPeaks] at h
              injection h with hb; subst hb
              exact ⟨rfl, by intro _ hm; cases hm⟩
            | cons hd tl ih =>
              intro idx built h
              rcases hd with ⟨mBlk, ⟨s, sig⟩⟩
              dsimp [admitStepModel.checkPeaks] at h
              split at h; rotate_left; · cases h
              next topH root hfold =>
              split at h; rotate_left; · cases h
              next hcond =>
              cases hrec : admitStepModel.checkPeaks ops domain author seqId state ownRoot
                  (adopted ++ [c]) allSeedSigs tl (idx + 1) with
              | none => rw [hrec] at h; cases h
              | some tailE =>
                rw [hrec] at h; injection h with hb; subst hb
                rcases ih (idx + 1) tailE hrec with ⟨hmap_tl, hsigs_tl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                have hsig_e : ops.verify author (ops.hashSign domain root seqId mBlk.h mBlk.p) sig = true :=
                  hcond.2
                refine ⟨by simp [hmap_tl], ?_⟩
                intro e he
                simp only [List.mem_cons] at he
                rcases he with rfl | hmem
                · exact hsig_e
                · exact hsigs_tl e hmem
          cases hchk : admitStepModel.checkPeaks ops domain author seqId state ownRoot
              (adopted ++ [c]) allSeedSigs (newPeaks.zip allSeedSigs) 0 with
          | none => exact hfb
          | some built =>
            rcases hcheck_spec (newPeaks.zip allSeedSigs) 0 built hchk with ⟨hbuilt_pks, hbuilt_sigs⟩
            have hzip_fst : (newPeaks.zip allSeedSigs).map Prod.fst = newPeaks :=
              List.map_fst_zip (by omega)
            rw [hzip_fst] at hbuilt_pks
            dsimp [StepOutcomeValid]
            refine ⟨rfl, ⟨?_, ?_, ?_⟩⟩
            · dsimp; rw [List.length_append, List.length_append, hinv.leaves_len]; simp; omega
            · dsimp; simp only [List.reverse_append, List.reverse_reverse, List.map_append, hbuilt_pks]
              have hfilt_comm : (state.stack.filter (fun e => decide (e.peak.endExcl ≤
                  match newPeaks.head? with | some b => b.p | none => state.n))).reverse.map PeakState.peak =
                  (peaks state.n).filter (fun b => decide (b.endExcl ≤
                    match newPeaks.head? with | some b => b.p | none => state.n)) := by
                have hmap_filt : ∀ {α β : Type} (f : α → β) (p : β → Bool) (xs : List α),
                    (xs.filter (fun a => p (f a))).map f = (xs.map f).filter p := by
                  intro α β f p xs
                  induction xs with
                  | nil => rfl
                  | cons a as iha =>
                    simp only [List.filter_cons, List.map_cons]
                    cases p (f a) <;> simp [iha]
                rw [← List.filter_reverse,
                    hmap_filt PeakState.peak (fun b => decide (b.endExcl ≤
                      match newPeaks.head? with | some b => b.p | none => state.n)),
                    hinv.stack_peaks]
              rw [hfilt_comm]
              exact peaks_prefix_eq_of_filter state.n (k + 1) (by omega) _ rfl
            · intro e he
              rw [List.mem_append] at he
              rcases he with h1 | h2
              · exact hbuilt_sigs e (List.mem_reverse.mp h1)
              · exact hinv.sigs_valid e (List.mem_filter.mp h2).1

end TwinPeaks
