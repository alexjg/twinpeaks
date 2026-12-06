/-
  Dyadic Merkle trees, the §5 `push_and_merge` stack machine, stack-height /
  working-memory bounds (§10), collision-resistant soundness (§9.1), and
  §8.1 Step 1 node-recording completeness & soundness for nested slicing.
-/
import TwinPeaks.Impl.Blocks

namespace TwinPeaks

/-- A complete binary tree of height `h` covering `[p, p + 2^h)`. -/
inductive DyadicTree (L : Type) : Nat → Nat → Type where
  | leaf (p : Nat) (val : L) : DyadicTree L 0 p
  | node {h p : Nat}
      (left : DyadicTree L h p)
      (right : DyadicTree L h (p + 2 ^ h)) :
      DyadicTree L (h + 1) p

/-- Canonical Merkle root of a `DyadicTree` (§3.3). -/
def treeHash {L Hash : Type} (hashLeaf : L → Hash) (hashNode : Hash → Hash → Hash) :
    {h p : Nat} → DyadicTree L h p → Hash
  | 0, _, .leaf _ v => hashLeaf v
  | _ + 1, _, .node l r => hashNode (treeHash hashLeaf hashNode l) (treeHash hashLeaf hashNode r)

/-- Flatten all `2^h` `(index, value)` leaves of a `DyadicTree` left-to-right. -/
def treeLeaves {L : Type} : {h p : Nat} → DyadicTree L h p → List (Nat × L)
  | 0, p, .leaf _ v => [(p, v)]
  | _ + 1, _, .node l r => treeLeaves l ++ treeLeaves r

/-- Build the canonical `DyadicTree` of height `h` at `p` from a leaf generator `f : Nat → L`. -/
def buildTree {L : Type} (f : Nat → L) : (h p : Nat) → DyadicTree L h p
  | 0, p => .leaf p (f p)
  | h + 1, p => .node (buildTree f h p) (buildTree f h (p + 2 ^ h))

theorem buildTree_leaf_mem {L : Type} (f : Nat → L) (h p idx : Nat)
    (hlo : p ≤ idx) (hhi : idx < p + 2 ^ h) :
    (idx, f idx) ∈ treeLeaves (buildTree f h p) := by
  induction h generalizing p with
  | zero =>
    have heq : idx = p := by simp at hhi; omega
    subst heq
    simp [buildTree, treeLeaves]
  | succ c ih =>
    simp only [buildTree, treeLeaves, List.mem_append]
    by_cases hlt : idx < p + 2 ^ c
    · left; exact ih p hlo hlt
    · right
      have hhi' : idx < (p + 2 ^ c) + 2 ^ c := by rw [Nat.pow_succ] at hhi; omega
      exact ih (p + 2 ^ c) (by omega) hhi'

theorem treeLeaves_unique_idx {L : Type} {h p : Nat} (t : DyadicTree L h p)
    {idx : Nat} {v₁ v₂ : L}
    (hm₁ : (idx, v₁) ∈ treeLeaves t) (hm₂ : (idx, v₂) ∈ treeLeaves t) :
    v₁ = v₂ := by
  have bounds : ∀ {h' p' : Nat} (t' : DyadicTree L h' p') {i : Nat} {v : L},
      (i, v) ∈ treeLeaves t' → p' ≤ i ∧ i < p' + 2 ^ h' := by
    intro h' p' t'
    induction t' with
    | leaf p₀ _ =>
      intro i v hm
      simp only [treeLeaves, List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, _⟩
      simp
    | @node hc pc l r ihl ihr =>
      intro i v hm
      simp only [treeLeaves, List.mem_append] at hm
      rcases hm with hml | hmr
      · rcases ihl hml with ⟨hlo, hhi⟩
        rw [Nat.pow_succ]; omega
      · rcases ihr hmr with ⟨hlo, hhi⟩
        rw [Nat.pow_succ]; omega
  induction t with
  | leaf _ _ =>
    simp only [treeLeaves, List.mem_singleton, Prod.mk.injEq] at hm₁ hm₂
    rw [hm₁.2, hm₂.2]
  | node l r ihl ihr =>
    simp only [treeLeaves, List.mem_append] at hm₁ hm₂
    rcases hm₁ with hml₁ | hmr₁ <;> rcases hm₂ with hml₂ | hmr₂
    · exact ihl hml₁ hml₂
    · have b₁ := bounds l hml₁; have b₂ := bounds r hmr₂; omega
    · have b₁ := bounds r hmr₁; have b₂ := bounds l hml₂; omega
    · exact ihr hmr₁ hmr₂

/-! ### The §5 `push_and_merge` Stack Machine -/

/-- `push_and_merge` (`design/spec.md` §3.5), with the same branch structure as the Verus
    `spec_push_and_merge`: merge only while the top has the incoming height and that height is
    `< 63` (a merge never produces a node above height 63); otherwise push. -/
def pushAndMerge {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Nat × Hash)) (h : Nat) (x : Hash) : List (Nat × Hash) :=
  match stack with
  | [] => [(h, x)]
  | (topH, left) :: rest =>
    if topH == h && h < 63 then
      pushAndMerge hashNode rest (h + 1) (hashNode left x)
    else
      (h, x) :: stack

/-- Feed a sequence of `(height, hash)` blocks left-to-right into `pushAndMerge`. -/
def feedBlocks {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Nat × Hash)) : List (Nat × Hash) → List (Nat × Hash)
  | [] => stack
  | (h, x) :: bs => feedBlocks hashNode (pushAndMerge hashNode stack h x) bs

theorem feedBlocks_append {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Nat × Hash)) (bs₁ bs₂ : List (Nat × Hash)) :
    feedBlocks hashNode stack (bs₁ ++ bs₂) =
      feedBlocks hashNode (feedBlocks hashNode stack bs₁) bs₂ := by
  induction bs₁ generalizing stack with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨h, x⟩
    exact ih (pushAndMerge hashNode stack h x)

/-- Stack heights are strictly increasing from top to bottom. -/
inductive StrictHeightStack {Hash : Type} : Nat → List (Nat × Hash) → Prop where
  | nil (minH : Nat) : StrictHeightStack minH []
  | cons {minH topH : Nat} (x : Hash) {rest : List (Nat × Hash)} :
      minH ≤ topH →
      StrictHeightStack (topH + 1) rest →
      StrictHeightStack minH ((topH, x) :: rest)

theorem StrictHeightStack.mono {Hash : Type} {m₁ m₂ : Nat} {s : List (Nat × Hash)}
    (hm : m₁ ≤ m₂) (hs : StrictHeightStack m₂ s) : StrictHeightStack m₁ s := by
  cases hs with
  | nil _ => exact StrictHeightStack.nil m₁
  | cons x hle hrest => exact StrictHeightStack.cons x (by omega) hrest

theorem StrictHeightStack.length_bound {Hash : Type} {minH maxH : Nat} {s : List (Nat × Hash)}
    (hs : StrictHeightStack minH s) (hub : ∀ e ∈ s, e.1 ≤ maxH) :
    s.length ≤ (maxH + 1) - minH := by
  induction hs with
  | nil _ => simp
  | @cons _ topH x rest _ _ ih =>
    have htop_ub : topH ≤ maxH := hub (topH, x) (List.mem_cons_self ..)
    have hrest_ub : ∀ e ∈ rest, e.1 ≤ maxH := fun e he => hub e (List.mem_cons_of_mem _ he)
    have ih_len := ih hrest_ub
    simp only [List.length_cons]
    omega

/-- **Bounded Verifier Stack Lemma (§10):** Whenever `pushAndMerge` receives a block of height
    `h ≤ minH` on a `StrictHeightStack minH` whose entries all have height `< 63`, the resulting
    stack remains strictly ordered, bounding stack depth to `≤ height + 1`. (The height bound is
    needed: two height-63 entries are never merged, so they would stack up.) -/
theorem pushAndMerge_preserves_strict {Hash : Type} (hashNode : Hash → Hash → Hash)
    {minH : Nat} {stack : List (Nat × Hash)} (hs : StrictHeightStack minH stack)
    (hlt : ∀ e ∈ stack, e.1 < 63)
    (h : Nat) (hh : h ≤ minH) (x : Hash) :
    StrictHeightStack h (pushAndMerge hashNode stack h x) := by
  induction hs generalizing h x with
  | nil _ =>
    dsimp [pushAndMerge]
    exact StrictHeightStack.cons x (Nat.le_refl h) (StrictHeightStack.nil (h + 1))
  | @cons _ topH left rest hle hrest ih =>
    have htop : topH < 63 := hlt (topH, left) (List.mem_cons_self ..)
    have hlt' : ∀ e ∈ rest, e.1 < 63 := fun e he => hlt e (List.mem_cons_of_mem _ he)
    dsimp [pushAndMerge]
    by_cases heq : topH = h
    · subst heq
      simp only [beq_self_eq_true, Bool.true_and, htop, decide_true, ↓reduceIte]
      exact (ih hlt' (topH + 1) (Nat.le_refl _) (hashNode left x)).mono (by omega)
    · have hbeq : (topH == h) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine StrictHeightStack.cons x (Nat.le_refl _) ?_
      exact StrictHeightStack.cons left (by omega) hrest

/-! ### Decomposition of a `DyadicTree` and Master Stack Theorem -/

/-- `Decomp hashLeaf hashNode t pairs` means `pairs` is a valid left-to-right sequence of
    `(Peak, Hash)` pairs obtained by cutting `t` at aligned subtrees. -/
inductive Decomp {L Hash : Type} (hashLeaf : L → Hash) (hashNode : Hash → Hash → Hash) :
    {h p : Nat} → DyadicTree L h p → List (Peak × Hash) → Prop where
  | single {h p : Nat} (t : DyadicTree L h p) :
      Decomp hashLeaf hashNode t [(⟨h, p⟩, treeHash hashLeaf hashNode t)]
  | split {h p : Nat} {l : DyadicTree L h p} {r : DyadicTree L h (p + 2 ^ h)}
      {bs₁ bs₂ : List (Peak × Hash)} :
      Decomp hashLeaf hashNode l bs₁ →
      Decomp hashLeaf hashNode r bs₂ →
      Decomp hashLeaf hashNode (.node l r) (bs₁ ++ bs₂)

/-- **Master Stack Evaluation Theorem:**
    Feeding *any* valid dyadic decomposition `bs` of a height-`H` tree `t` (`H < 64`, the
    scheme's height cap) into `pushAndMerge` (starting from any stack whose existing entries all
    have height `≥ H`) produces the exact same stack as pushing `(H, treeHash t)`. -/
theorem feedBlocks_decomp {L Hash : Type}
    (hashLeaf : L → Hash) (hashNode : Hash → Hash → Hash)
    {h p : Nat} {t : DyadicTree L h p} {bs : List (Peak × Hash)}
    (hd : Decomp hashLeaf hashNode t bs) (hH : h < 64)
    (stack : List (Nat × Hash)) (hstack : ∀ e ∈ stack, h ≤ e.1) :
    feedBlocks hashNode stack (bs.map fun bh => (bh.1.h, bh.2)) =
      pushAndMerge hashNode stack h (treeHash hashLeaf hashNode t) := by
  induction hd generalizing stack with
  | single _ => rfl
  | @split h' _ l r _ _ _ _ ih₁ ih₂ =>
    simp only [List.map_append, feedBlocks_append]
    have hstack_l : ∀ e ∈ stack, h' ≤ e.1 := fun e he => by have := hstack e he; omega
    rw [ih₁ (by omega) stack hstack_l]
    have hpush_l : pushAndMerge hashNode stack h' (treeHash hashLeaf hashNode l) =
        (h', treeHash hashLeaf hashNode l) :: stack := by
      cases stack with
      | nil => rfl
      | cons head _ =>
        rcases head with ⟨topH, leftHash⟩
        have hgt : h' + 1 ≤ topH := hstack (topH, leftHash) (List.mem_cons_self ..)
        have hne : (topH == h') = false := beq_false_of_ne (by omega)
        simp [pushAndMerge, hne]
    rw [hpush_l]
    have hstack_r : ∀ e ∈ ((h', treeHash hashLeaf hashNode l) :: stack), h' ≤ e.1 := by
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact Nat.le_refl _
      · have := hstack e hmem; omega
    rw [ih₂ (by omega) _ hstack_r]
    have hlt : h' < 63 := by omega
    dsimp [pushAndMerge]
    simp only [beq_self_eq_true, Bool.true_and, hlt, decide_true, ↓reduceIte]
    rfl

theorem feedBlocks_decomp_nil {L Hash : Type}
    (hashLeaf : L → Hash) (hashNode : Hash → Hash → Hash)
    {h p : Nat} {t : DyadicTree L h p} {bs : List (Peak × Hash)}
    (hd : Decomp hashLeaf hashNode t bs) (hH : h < 64) :
    feedBlocks hashNode [] (bs.map fun bh => (bh.1.h, bh.2)) =
      [(h, treeHash hashLeaf hashNode t)] := by
  rw [feedBlocks_decomp hashLeaf hashNode hd hH [] (by intro _ hm; cases hm)]
  rfl

/-- Direct bottom-up evaluation of an untrusted tiling `bs` over `[P, P + 2^h)`. -/
inductive TilingEval {Hash : Type} (hashNode : Hash → Hash → Hash) :
    Nat → Nat → List (Peak × Hash) → Hash → Prop where
  | single (h P : Nat) (x : Hash) :
      TilingEval hashNode h P [(⟨h, P⟩, x)] x
  | split {h P : Nat} {bs₁ bs₂ : List (Peak × Hash)} {r₁ r₂ : Hash} :
      TilingEval hashNode h P bs₁ r₁ →
      TilingEval hashNode h (P + 2 ^ h) bs₂ r₂ →
      TilingEval hashNode (h + 1) P (bs₁ ++ bs₂) (hashNode r₁ r₂)

theorem TilingEval.validTiling {Hash : Type} {hashNode : Hash → Hash → Hash}
    {h P : Nat} {bs : List (Peak × Hash)} {root : Hash}
    (hev : TilingEval hashNode h P bs root) (hP : 2 ^ h ∣ P) :
    ValidTiling P (2 ^ h) (bs.map Prod.fst) := by
  induction hev with
  | single h₀ P₀ _ =>
    simp only [List.map_cons, List.map_nil]
    refine ValidTiling.cons ⟨h₀, P₀⟩ rfl hP (Nat.le_refl _) ?_
    dsimp [Peak.size]
    rw [Nat.sub_self]
    exact ValidTiling.nil _
  | @split h' P' _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [List.map_append]
    have hP_c : 2 ^ h' ∣ P' := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hP
    have hP_mid : 2 ^ h' ∣ (P' + 2 ^ h') := Nat.dvd_add hP_c (Nat.dvd_refl _)
    have htwo : 2 ^ (h' + 1) = 2 ^ h' + 2 ^ h' := by rw [Nat.pow_succ]; omega
    rw [htwo]
    exact (ih₁ hP_c).append (ih₂ hP_mid)

theorem TilingEval.feedBlocks_eq {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} {bs : List (Peak × Hash)} {root : Hash}
    (hte : TilingEval hashNode h P bs root) (hH : h < 64)
    (stack : List (Nat × Hash)) (hstack : ∀ e ∈ stack, h ≤ e.1) :
    feedBlocks hashNode stack (bs.map fun bh => (bh.1.h, bh.2)) =
      pushAndMerge hashNode stack h root := by
  induction hte generalizing stack with
  | single _ _ _ => rfl
  | @split h' _ _ _ r₁ _ _ _ ih₁ ih₂ =>
    simp only [List.map_append, feedBlocks_append]
    have hstack_l : ∀ e ∈ stack, h' ≤ e.1 := fun e he => by have := hstack e he; omega
    rw [ih₁ (by omega) stack hstack_l]
    have hpush_l : pushAndMerge hashNode stack h' r₁ = (h', r₁) :: stack := by
      cases stack with
      | nil => rfl
      | cons head _ =>
        rcases head with ⟨topH, leftHash⟩
        have hgt : h' + 1 ≤ topH := hstack (topH, leftHash) (List.mem_cons_self ..)
        have hne : (topH == h') = false := beq_false_of_ne (by omega)
        simp [pushAndMerge, hne]
    rw [hpush_l]
    have hstack_r : ∀ e ∈ ((h', r₁) :: stack), h' ≤ e.1 := by
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact Nat.le_refl _
      · have := hstack e hmem; omega
    rw [ih₂ (by omega) _ hstack_r]
    have hlt : h' < 63 := by omega
    dsimp [pushAndMerge]
    simp [hlt]

theorem validTiling_exists_eval {Hash : Type} (hashNode : Hash → Hash → Hash)
    (h P : Nat) (hH : h < 64) (hP : 2 ^ h ∣ P)
    (bs : List (Peak × Hash))
    (ht : ValidTiling P (2 ^ h) (bs.map Prod.fst)) :
    ∃ root, TilingEval hashNode h P bs root ∧
      feedBlocks hashNode [] (bs.map fun bh => (bh.1.h, bh.2)) = [(h, root)] := by
  induction h generalizing P bs with
  | zero =>
    simp only [Nat.pow_zero] at ht
    cases bs with
    | nil => cases ht
    | cons head tail =>
      rcases head with ⟨b, x⟩
      simp only [List.map_cons] at ht
      cases ht with
      | cons _ hp _ hle htail =>
        have hsize1 : b.size = 1 := by have := b.size_pos; omega
        have hh0 : b.h = 0 := by
          rcases b with ⟨bh, bp⟩
          dsimp [Peak.size] at hsize1
          cases bh with
          | zero => rfl
          | succ c =>
            rw [Nat.pow_succ] at hsize1
            have := Nat.two_pow_pos c
            omega
        generalize hr : 1 - b.size = r0 at htail
        cases tail with
        | nil =>
          rcases b with ⟨bh, bp⟩
          dsimp at hp hh0
          subst hp hh0
          exact ⟨x, TilingEval.single 0 bp x, rfl⟩
        | cons pair2 _ =>
          simp only [List.map_cons] at htail
          cases htail with
          | cons _ _ _ hb2_le _ =>
            have := Peak.size_pos pair2.1
            omega
  | succ c ih =>
    rcases validTiling_split_pow2 c P hP (bs.map Prod.fst) ht with
      hsingle | ⟨bs₁_b, bs₂_b, hmap_eq, ht₁, ht₂⟩
    · cases bs with
      | nil => simp at hsingle
      | cons head tail =>
        rcases head with ⟨b, x⟩
        cases tail with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsingle
          rcases hsingle with ⟨rfl, _⟩
          exact ⟨x, TilingEval.single (c + 1) P x, rfl⟩
        | cons _ _ => simp at hsingle
    · let k := bs₁_b.length
      let bs₁ := bs.take k
      let bs₂ := bs.drop k
      have hbs_eq : bs = bs₁ ++ bs₂ := (List.take_append_drop k bs).symm
      have hmap₁ : bs₁.map Prod.fst = bs₁_b := by
        dsimp [bs₁]
        rw [List.map_take, hmap_eq, List.take_left]
      have hmap₂ : bs₂.map Prod.fst = bs₂_b := by
        dsimp [bs₂]
        rw [List.map_drop, hmap_eq, List.drop_left]
      have hP_c : 2 ^ c ∣ P :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hP
      have hP_mid : 2 ^ c ∣ (P + 2 ^ c) := Nat.dvd_add hP_c (Nat.dvd_refl _)
      rcases ih P (by omega) hP_c bs₁ (hmap₁ ▸ ht₁) with ⟨r₁, hev₁, _⟩
      rcases ih (P + 2 ^ c) (by omega) hP_mid bs₂ (hmap₂ ▸ ht₂) with ⟨r₂, hev₂, _⟩
      have hev := TilingEval.split hev₁ hev₂
      rw [← hbs_eq] at hev
      refine ⟨hashNode r₁ r₂, hev, ?_⟩
      rw [hev.feedBlocks_eq hashNode hH [] (by intro _ hm; cases hm)]
      rfl

/-- **Collision-Resistant Merkle Extraction Theorem (§9.1):**
    Assume `hashNode` is injective. If an untrusted `TilingEval` over `[P, P + 2^h)` produces
    the same root hash as an honest `DyadicTree` `t`, then EVERY height-0 block `(⟨0, idx⟩, x)`
    in the untrusted proof MUST have `x = hashLeaf v` for the honest leaf `(idx, v)` of `t`. -/
theorem tilingEval_sound_against_tree {L Hash : Type}
    (hashLeaf : L → Hash) (hashNode : Hash → Hash → Hash)
    (hNodeInj : ∀ a₁ b₁ a₂ b₂, hashNode a₁ b₁ = hashNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    {h P : Nat} (t : DyadicTree L h P)
    {bs : List (Peak × Hash)} {root : Hash}
    (hev : TilingEval hashNode h P bs root)
    (hroot : root = treeHash hashLeaf hashNode t) :
    ∀ idx x, (⟨0, idx⟩, x) ∈ bs →
      ∃ v, (idx, v) ∈ treeLeaves t ∧ x = hashLeaf v := by
  induction t generalizing bs root with
  | leaf _ v =>
    cases hev with
    | single _ _ _ =>
      intro idx x hmem
      simp only [List.mem_singleton, Prod.mk.injEq, Peak.mk.injEq] at hmem
      rcases hmem with ⟨⟨_, hidx⟩, hx⟩
      subst hidx hx
      exact ⟨v, by simp [treeLeaves], hroot⟩
  | @node h' _ l r ihl ihr =>
    change root = hashNode (treeHash hashLeaf hashNode l) (treeHash hashLeaf hashNode r) at hroot
    cases hev with
    | single _ _ _ =>
      intro idx x hmem
      simp only [List.mem_singleton, Prod.mk.injEq, Peak.mk.injEq] at hmem
      rcases hmem with ⟨⟨hh, _⟩, _⟩
      omega
    | split hev₁ hev₂ =>
      rcases hNodeInj _ _ _ _ hroot with ⟨hr₁, hr₂⟩
      intro idx x hmem
      simp only [List.mem_append] at hmem
      rcases hmem with hm₁ | hm₂
      · rcases ihl hev₁ hr₁ idx x hm₁ with ⟨v, hv, hx⟩
        exact ⟨v, List.mem_append_left _ hv, hx⟩
      · rcases ihr hev₂ hr₂ idx x hm₂ with ⟨v, hv, hx⟩
        exact ⟨v, List.mem_append_right _ hv, hx⟩

/-! ### §8.1 Step 1 Node Recording (`pushAndMergeTracked`) -/

/-- Instrumented `push_and_merge` for §8.1 Step 1 Slicing: records `(peak, hash)` for every
    pushed block and every merged internal node. Same merge guard as `pushAndMerge`. -/
def pushAndMergeTracked {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Peak × Hash)) (recorded : List (Peak × Hash))
    (b : Peak) (x : Hash) : List (Peak × Hash) × List (Peak × Hash) :=
  let recorded' := (b, x) :: recorded
  match stack with
  | [] => ([(b, x)], recorded')
  | (topB, left) :: rest =>
    if topB.h == b.h && b.h < 63 then
      pushAndMergeTracked hashNode rest recorded' ⟨b.h + 1, topB.p⟩ (hashNode left x)
    else
      ((b, x) :: stack, recorded')

def feedBlocksTracked {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Peak × Hash)) (recorded : List (Peak × Hash)) :
    List (Peak × Hash) → List (Peak × Hash) × List (Peak × Hash)
  | [] => (stack, recorded)
  | (b, x) :: bs =>
    let (stack', recorded') := pushAndMergeTracked hashNode stack recorded b x
    feedBlocksTracked hashNode stack' recorded' bs

theorem feedBlocksTracked_append {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack recorded : List (Peak × Hash)) (bs₁ bs₂ : List (Peak × Hash)) :
    feedBlocksTracked hashNode stack recorded (bs₁ ++ bs₂) =
      let (s₁, r₁) := feedBlocksTracked hashNode stack recorded bs₁
      feedBlocksTracked hashNode s₁ r₁ bs₂ := by
  induction bs₁ generalizing stack recorded with
  | nil => rfl
  | cons head _ ih =>
    rcases head with ⟨b, x⟩
    exact ih ..

theorem pushAndMergeTracked_trace {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack rA rB : List (Peak × Hash)) (b : Peak) (x : Hash) :
    (pushAndMergeTracked hashNode stack rA b x).1 =
      (pushAndMergeTracked hashNode stack rB b x).1 ∧
    ∀ e, e ∈ (pushAndMergeTracked hashNode stack rA b x).2 ↔
      (e ∈ (pushAndMergeTracked hashNode stack [] b x).2 ∨ e ∈ rA) := by
  induction stack generalizing rA rB b x with
  | nil =>
    dsimp [pushAndMergeTracked]
    refine ⟨rfl, fun e => ?_⟩
    simp
  | cons head rest ih =>
    rcases head with ⟨topB, left⟩
    dsimp [pushAndMergeTracked]
    split
    · rcases ih ((b, x) :: rA) ((b, x) :: rB) ⟨b.h + 1, topB.p⟩ (hashNode left x) with ⟨hs, hmem1⟩
      rcases ih [(b, x)] [] ⟨b.h + 1, topB.p⟩ (hashNode left x) with ⟨_, hmem2⟩
      refine ⟨hs, fun e => ?_⟩
      rw [hmem1 e, hmem2 e]
      simp [or_assoc]
    · refine ⟨rfl, fun e => ?_⟩
      simp

theorem pushAndMergeTracked_self_mem {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Peak × Hash)) (b : Peak) (x : Hash) :
    (b, x) ∈ (pushAndMergeTracked hashNode stack [] b x).2 := by
  cases stack with
  | nil => simp [pushAndMergeTracked]
  | cons hd tl =>
    rcases hd with ⟨tb, lv⟩
    dsimp [pushAndMergeTracked]
    split
    · rw [(pushAndMergeTracked_trace hashNode tl [(b, x)] [] _ _).2]
      exact Or.inr (List.mem_singleton.mpr rfl)
    · simp

theorem feedBlocksTracked_records_mono {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack recorded bs : List (Peak × Hash)) :
    ∀ entry ∈ recorded, entry ∈ (feedBlocksTracked hashNode stack recorded bs).2 := by
  induction bs generalizing stack recorded with
  | nil => intro e he; exact he
  | cons head _ ih =>
    rcases head with ⟨b, x⟩
    intro e he
    have hstep : e ∈ (pushAndMergeTracked hashNode stack recorded b x).2 := by
      rw [(pushAndMergeTracked_trace hashNode stack recorded [] b x).2]
      exact Or.inr he
    exact ih _ _ e hstep

/-- An explicit evaluation tree witnessing a valid dyadic tiling over `[P, P + 2^h)`. -/
inductive EvalTree (Hash : Type) : Nat → Nat → Type where
  | cut (h P : Nat) (x : Hash) : EvalTree Hash h P
  | node {h P : Nat}
      (l : EvalTree Hash h P)
      (r : EvalTree Hash h (P + 2 ^ h)) :
      EvalTree Hash (h + 1) P

def EvalTree.root {Hash : Type} (hashNode : Hash → Hash → Hash) :
    {h P : Nat} → EvalTree Hash h P → Hash
  | _, _, .cut _ _ x => x
  | _, _, .node l r => hashNode (l.root hashNode) (r.root hashNode)

def EvalTree.blocks {Hash : Type} : {h P : Nat} → EvalTree Hash h P → List (Peak × Hash)
  | h, P, .cut _ _ x => [(⟨h, P⟩, x)]
  | _, _, .node l r => l.blocks ++ r.blocks

theorem EvalTree.tilingEval {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} (t : EvalTree Hash h P) :
    TilingEval hashNode h P t.blocks (t.root hashNode) := by
  induction t with
  | cut h P x => exact TilingEval.single h P x
  | node _ _ ihl ihr => exact TilingEval.split ihl ihr

theorem validTiling_exists_evalTree {Hash : Type} (h P : Nat) (hP : 2 ^ h ∣ P)
    (bs : List (Peak × Hash)) (ht : ValidTiling P (2 ^ h) (bs.map Prod.fst)) :
    ∃ t : EvalTree Hash h P, t.blocks = bs := by
  induction h generalizing P bs with
  | zero =>
    simp only [Nat.pow_zero] at ht
    cases bs with
    | nil => cases ht
    | cons head tail =>
      rcases head with ⟨b, x⟩
      simp only [List.map_cons] at ht
      cases ht with
      | cons _ hp _ hle htail =>
        have hsize1 : b.size = 1 := by have := b.size_pos; omega
        have hh0 : b.h = 0 := by
          rcases b with ⟨bh, bp⟩; dsimp [Peak.size] at hsize1
          cases bh with
          | zero => rfl
          | succ c => rw [Nat.pow_succ] at hsize1; have := Nat.two_pow_pos c; omega
        generalize hr : 1 - b.size = r0 at htail
        cases tail with
        | nil =>
          rcases b with ⟨bh, bp⟩; dsimp at hp hh0; subst hp hh0
          exact ⟨.cut 0 bp x, rfl⟩
        | cons pair2 _ =>
          simp only [List.map_cons] at htail
          cases htail with
          | cons _ _ _ hb2_le _ => have := Peak.size_pos pair2.1; omega
  | succ c ih =>
    rcases validTiling_split_pow2 c P hP (bs.map Prod.fst) ht with
      hsingle | ⟨bs₁_b, bs₂_b, hmap_eq, ht₁, ht₂⟩
    · cases bs with
      | nil => simp at hsingle
      | cons head tail =>
        rcases head with ⟨b, x⟩
        cases tail with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsingle
          rcases hsingle with ⟨rfl, _⟩
          exact ⟨.cut (c + 1) P x, rfl⟩
        | cons _ _ => simp at hsingle
    · let k := bs₁_b.length
      let bs₁ := bs.take k
      let bs₂ := bs.drop k
      have hbs_eq : bs = bs₁ ++ bs₂ := (List.take_append_drop k bs).symm
      have hmap₁ : bs₁.map Prod.fst = bs₁_b := by
        dsimp [bs₁]; rw [List.map_take, hmap_eq, List.take_left]
      have hmap₂ : bs₂.map Prod.fst = bs₂_b := by
        dsimp [bs₂]; rw [List.map_drop, hmap_eq, List.drop_left]
      have hP_c : 2 ^ c ∣ P := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hP
      have hP_mid : 2 ^ c ∣ (P + 2 ^ c) := Nat.dvd_add hP_c (Nat.dvd_refl _)
      rcases ih P hP_c bs₁ (hmap₁ ▸ ht₁) with ⟨t₁, ht₁_eq⟩
      rcases ih (P + 2 ^ c) hP_mid bs₂ (hmap₂ ▸ ht₂) with ⟨t₂, ht₂_eq⟩
      refine ⟨.node t₁ t₂, ?_⟩
      simp [EvalTree.blocks, ht₁_eq, ht₂_eq, ← hbs_eq]

/-- Every `(Peak, Hash)` node inside an `EvalTree`. -/
def EvalTree.Subtree {Hash : Type} (hashNode : Hash → Hash → Hash) :
    {h P : Nat} → EvalTree Hash h P → Peak → Hash → Prop
  | h, P, .cut _ _ x, b, y => b = ⟨h, P⟩ ∧ y = x
  | h + 1, P, .node l r, b, y =>
    (b = ⟨h + 1, P⟩ ∧ y = hashNode (l.root hashNode) (r.root hashNode)) ∨
    l.Subtree hashNode b y ∨ r.Subtree hashNode b y

theorem EvalTree.Subtree.bounds {Hash : Type} {hashNode : Hash → Hash → Hash}
    {h P : Nat} {t : EvalTree Hash h P} {b : Peak} {y : Hash}
    (hs : t.Subtree hashNode b y) :
    b.h ≤ h ∧ P ≤ b.p ∧ b.endExcl ≤ P + 2 ^ h := by
  induction t with
  | cut _ _ _ =>
    rcases hs with ⟨rfl, _⟩; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | @node h' P' l r ihl ihr =>
    rcases hs with ⟨rfl, _⟩ | hl | hr
    · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    · rcases ihl hl with ⟨hh, hlo, hhi⟩
      have := Nat.two_pow_pos h'
      rw [Nat.pow_succ]; exact ⟨by omega, hlo, by omega⟩
    · rcases ihr hr with ⟨hh, hlo, hhi⟩
      have := Nat.two_pow_pos h'
      rw [Nat.pow_succ]; exact ⟨by omega, by omega, by omega⟩

theorem EvalTree.Subtree.unique {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} (t : EvalTree Hash h P) {b : Peak} {y₁ y₂ : Hash}
    (h₁ : t.Subtree hashNode b y₁) (h₂ : t.Subtree hashNode b y₂) :
    y₁ = y₂ := by
  induction t with
  | cut _ _ _ => rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl
  | node l r ihl ihr =>
    rcases h₁ with ⟨hb₁, rfl⟩ | hl₁ | hr₁
    · rcases h₂ with ⟨_, rfl⟩ | hl₂ | hr₂
      · rfl
      · have := hl₂.bounds; rw [hb₁] at this; dsimp at this; omega
      · have := hr₂.bounds; rw [hb₁] at this; dsimp at this; omega
    · rcases h₂ with ⟨hb₂, _⟩ | hl₂ | hr₂
      · have := hl₁.bounds; rw [hb₂] at this; dsimp at this; omega
      · exact ihl hl₁ hl₂
      · have b₁ := hl₁.bounds; have b₂ := hr₂.bounds
        have := b.size_pos; dsimp [Peak.endExcl] at b₁ b₂; omega
    · rcases h₂ with ⟨hb₂, _⟩ | hl₂ | hr₂
      · have := hr₁.bounds; rw [hb₂] at this; dsimp at this; omega
      · have b₁ := hr₁.bounds; have b₂ := hl₂.bounds
        have := b.size_pos; dsimp [Peak.endExcl] at b₁ b₂; omega
      · exact ihr hr₁ hr₂

theorem EvalTree.Subtree.self {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} (t : EvalTree Hash h P) :
    t.Subtree hashNode ⟨h, P⟩ (t.root hashNode) := by
  cases t with
  | cut _ _ _ => exact ⟨rfl, rfl⟩
  | node _ _ => exact Or.inl ⟨rfl, rfl⟩

theorem feedBlocksTracked_evalTree {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} (t : EvalTree Hash h P) (hH : h < 64)
    (stack recorded : List (Peak × Hash))
    (hstack : ∀ e ∈ stack, h ≤ e.1.h) :
    let res := feedBlocksTracked hashNode stack recorded t.blocks
    res.1 = (pushAndMergeTracked hashNode stack [] ⟨h, P⟩ (t.root hashNode)).1 ∧
      (∀ e ∈ (pushAndMergeTracked hashNode stack [] ⟨h, P⟩ (t.root hashNode)).2, e ∈ res.2) ∧
      (∀ e ∈ res.2,
        e ∈ recorded ∨
        e ∈ (pushAndMergeTracked hashNode stack [] ⟨h, P⟩ (t.root hashNode)).2 ∨
        t.Subtree hashNode e.1 e.2) := by
  induction t generalizing stack recorded with
  | cut h₀ P₀ x₀ =>
    dsimp [EvalTree.blocks, EvalTree.root, feedBlocksTracked]
    rcases pushAndMergeTracked_trace hashNode stack recorded [] ⟨h₀, P₀⟩ x₀ with ⟨hs, hmem⟩
    refine ⟨hs, fun e he => (hmem e).mpr (Or.inl he), fun e he => ?_⟩
    rcases (hmem e).mp he with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
  | @node h' P' l r ihl ihr =>
    dsimp [EvalTree.blocks, EvalTree.root]
    rw [feedBlocksTracked_append]
    have hstack_l : ∀ e ∈ stack, h' ≤ e.1.h := fun e he => by have := hstack e he; omega
    have hlt : h' < 63 := by omega
    rcases ihl (by omega) stack recorded hstack_l with ⟨hs₁_eq, _, hrec₁⟩
    let step₁ := feedBlocksTracked hashNode stack recorded l.blocks
    have hpush₁_eq : pushAndMergeTracked hashNode stack [] ⟨h', P'⟩ (l.root hashNode) =
        ((⟨h', P'⟩, l.root hashNode) :: stack, [(⟨h', P'⟩, l.root hashNode)]) := by
      cases stack with
      | nil => rfl
      | cons head _ =>
        rcases head with ⟨topB, leftHash⟩
        have hgt : h' + 1 ≤ topB.h := hstack (topB, leftHash) (List.mem_cons_self ..)
        have hne : (topB.h == h') = false := beq_false_of_ne (by omega)
        simp [pushAndMergeTracked, hne]
    have hstep₁_s : step₁.1 = (⟨h', P'⟩, l.root hashNode) :: stack :=
      hs₁_eq.trans (congrArg Prod.fst hpush₁_eq)
    have hstack_r : ∀ e ∈ step₁.1, h' ≤ e.1.h := by
      rw [hstep₁_s]
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact Nat.le_refl _
      · have := hstack e hmem; omega
    rcases ihr (by omega) step₁.1 step₁.2 hstack_r with ⟨hs₂_eq, hmerge₂, hrec₂⟩
    have hpush₂_1 :
        (pushAndMergeTracked hashNode step₁.1 [] ⟨h', P' + 2 ^ h'⟩ (r.root hashNode)).1 =
          (pushAndMergeTracked hashNode stack [] ⟨h' + 1, P'⟩
            (hashNode (l.root hashNode) (r.root hashNode))).1 := by
      rw [hstep₁_s]
      dsimp [pushAndMergeTracked]
      simp only [beq_self_eq_true, Bool.true_and, hlt, decide_true, ↓reduceIte]
      exact (pushAndMergeTracked_trace hashNode stack [(⟨h', P' + 2 ^ h'⟩, r.root hashNode)] []
        ⟨h' + 1, P'⟩ (hashNode (l.root hashNode) (r.root hashNode))).1
    have hpush₂_2 : ∀ e,
        e ∈ (pushAndMergeTracked hashNode step₁.1 [] ⟨h', P' + 2 ^ h'⟩ (r.root hashNode)).2 ↔
          (e ∈ (pushAndMergeTracked hashNode stack [] ⟨h' + 1, P'⟩
              (hashNode (l.root hashNode) (r.root hashNode))).2 ∨
           e = (⟨h', P' + 2 ^ h'⟩, r.root hashNode)) := by
      intro e
      rw [hstep₁_s]
      dsimp [pushAndMergeTracked]
      simp only [beq_self_eq_true, Bool.true_and, hlt, decide_true, ↓reduceIte]
      rw [(pushAndMergeTracked_trace hashNode stack [(⟨h', P' + 2 ^ h'⟩, r.root hashNode)] []
        ⟨h' + 1, P'⟩ (hashNode (l.root hashNode) (r.root hashNode))).2]
      simp
    refine ⟨hs₂_eq.trans hpush₂_1, fun e he => hmerge₂ e ((hpush₂_2 e).mpr (Or.inl he)), fun e he => ?_⟩
    rcases hrec₂ e he with h_in_s1 | h_in_p2 | h_sub2
    · rcases hrec₁ e h_in_s1 with h_in_rec | h_in_p1 | h_sub1
      · exact Or.inl h_in_rec
      · rw [hpush₁_eq] at h_in_p1
        simp only [List.mem_singleton] at h_in_p1
        subst h_in_p1
        exact Or.inr (Or.inr (Or.inr (Or.inl (EvalTree.Subtree.self hashNode l))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h_sub1)))
    · rcases (hpush₂_2 e).mp h_in_p2 with h_in_top | rfl
      · exact Or.inr (Or.inl h_in_top)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (EvalTree.Subtree.self hashNode r))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h_sub2)))

/-- Every `(b, x)` recorded by `feedBlocksTracked hashNode [] [] t.blocks` is an exact subtree
    of `t`! -/
theorem feedBlocksTracked_only_subtrees {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} (t : EvalTree Hash h P) (hH : h < 64) {b : Peak} {x : Hash}
    (hmem : (b, x) ∈ (feedBlocksTracked hashNode [] [] t.blocks).2) :
    t.Subtree hashNode b x := by
  rcases feedBlocksTracked_evalTree hashNode t hH [] [] (by intro _ hm; cases hm) with ⟨_, _, hrec⟩
  rcases hrec (b, x) hmem with hnil | htop | hsub
  · cases hnil
  · dsimp [pushAndMergeTracked] at htop
    simp only [List.mem_singleton, Prod.mk.injEq] at htop
    rcases htop with ⟨rfl, rfl⟩
    exact EvalTree.Subtree.self hashNode t
  · exact hsub

/-- **Slicing Subtree Recording Theorem (§8.1 Steps 1 & 3):**
    For any aligned block `target ⊆ ⟨h, P⟩`, if no input block in `t.blocks` strictly contains
    `target`, then replaying `t.blocks` through `feedBlocksTracked` records `(target, xSub)` in `.2`
    where `t.Subtree hashNode target xSub`! -/
theorem slicing_records_maximal_subblock {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} (t : EvalTree Hash h P) (hH : h < 64)
    (hP : 2 ^ h ∣ P)
    (stack recorded : List (Peak × Hash))
    (hstack : ∀ e ∈ stack, h ≤ e.1.h)
    (target : Peak) (hal_t : target.Aligned) (hsub_t : Peak.SubsetOf target ⟨h, P⟩)
    (hno_sup : ∀ bh ∈ t.blocks, Peak.SubsetOf target bh.1 → bh.1.h ≤ target.h) :
    ∃ xSub,
      (target, xSub) ∈ (feedBlocksTracked hashNode stack recorded t.blocks).2 ∧
      t.Subtree hashNode target xSub := by
  have ht_pos : 0 < target.size := target.size_pos
  have hh_le : target.h ≤ h := by
    refine Classical.byContradiction fun hgt => ?_
    have hpow : 2 ^ (h + 1) ≤ 2 ^ target.h := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_t
    rw [Nat.pow_succ] at hpow
    omega
  induction t generalizing stack recorded with
  | cut h₀ P₀ x₀ =>
    have hge : h₀ ≤ target.h := hno_sup (⟨h₀, P₀⟩, x₀) (List.mem_singleton.mpr rfl) hsub_t
    have heq_h : target.h = h₀ := by omega
    rcases target with ⟨th, tp⟩
    dsimp at heq_h
    subst heq_h
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_t
    have heq_p : tp = P₀ := by omega
    subst heq_p
    rcases feedBlocksTracked_evalTree hashNode (EvalTree.cut th tp x₀) hH stack recorded hstack with
      ⟨_, hmerge, _⟩
    exact ⟨x₀, hmerge _ (pushAndMergeTracked_self_mem hashNode stack ⟨th, tp⟩ x₀), ⟨rfl, rfl⟩⟩
  | @node h' P' l r ihl ihr =>
    by_cases hfull : target.h = h' + 1
    · rcases target with ⟨th, tp⟩
      dsimp at hfull
      subst hfull
      dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_t
      have heq_p : tp = P' := by omega
      subst heq_p
      rcases feedBlocksTracked_evalTree hashNode (EvalTree.node l r) hH stack recorded hstack with
        ⟨_, hmerge, _⟩
      exact ⟨hashNode (l.root hashNode) (r.root hashNode),
        hmerge _ (pushAndMergeTracked_self_mem hashNode stack ⟨h' + 1, tp⟩
          (hashNode (l.root hashNode) (r.root hashNode))),
        Or.inl ⟨rfl, rfl⟩⟩
    · have ht_le_c : target.h ≤ h' := by omega
      have hP_c : 2 ^ h' ∣ P' := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hP
      have hP_mid : 2 ^ h' ∣ (P' + 2 ^ h') := Nat.dvd_add hP_c (Nat.dvd_refl _)
      have hstack_l : ∀ e ∈ stack, h' ≤ e.1.h := fun e he => by have := hstack e he; omega
      let step₁ := feedBlocksTracked hashNode stack recorded l.blocks
      rcases feedBlocksTracked_evalTree hashNode l (by omega) stack recorded hstack_l with ⟨hs₁_eq, _, _⟩
      have hs₁_val : (pushAndMergeTracked hashNode stack [] ⟨h', P'⟩ (l.root hashNode)).1 =
          (⟨h', P'⟩, l.root hashNode) :: stack := by
        cases stack with
        | nil => rfl
        | cons head _ =>
          rcases head with ⟨topB, leftHash⟩
          have hgt : h' + 1 ≤ topB.h := hstack (topB, leftHash) (List.mem_cons_self ..)
          have hne : (topB.h == h') = false := beq_false_of_ne (by omega)
          simp [pushAndMergeTracked, hne]
      have hstep₁_s : step₁.1 = (⟨h', P'⟩, l.root hashNode) :: stack := hs₁_eq.trans hs₁_val
      have hstack_r : ∀ e ∈ step₁.1, h' ≤ e.1.h := by
        rw [hstep₁_s]
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | hmem
        · exact Nat.le_refl _
        · have := hstack e hmem; omega
      let leftHalf : Peak := ⟨h', P'⟩
      rcases aligned_disjoint_or_subset target leftHalf hal_t hP_c ht_le_c with
        hd1 | hd2 | hsub_left
      · dsimp [leftHalf, Peak.SubsetOf, Peak.endExcl, Peak.size] at hd1 hsub_t ht_pos
        omega
      · have hsub_right : Peak.SubsetOf target ⟨h', P' + 2 ^ h'⟩ := by
          dsimp [leftHalf, Peak.SubsetOf, Peak.endExcl, Peak.size] at hd2 hsub_t ⊢
          rw [Nat.pow_succ] at hsub_t
          omega
        have hno_sup₂ : ∀ bh ∈ r.blocks, Peak.SubsetOf target bh.1 → bh.1.h ≤ target.h :=
          fun bh hmem => hno_sup bh (List.mem_append_right _ hmem)
        rcases ihr (by omega) hP_mid step₁.1 step₁.2 hstack_r hsub_right hno_sup₂ ht_le_c with
          ⟨xSub, hrec_in₂, hsubIn₂⟩
        dsimp [EvalTree.blocks]
        rw [feedBlocksTracked_append]
        exact ⟨xSub, hrec_in₂, Or.inr (Or.inr hsubIn₂)⟩
      · have hno_sup₁ : ∀ bh ∈ l.blocks, Peak.SubsetOf target bh.1 → bh.1.h ≤ target.h :=
          fun bh hmem => hno_sup bh (List.mem_append_left _ hmem)
        rcases ihl (by omega) hP_c stack recorded hstack_l hsub_left hno_sup₁ ht_le_c with
          ⟨xSub, hrec_in₁, hsubIn₁⟩
        dsimp [EvalTree.blocks]
        rw [feedBlocksTracked_append]
        exact ⟨xSub,
          feedBlocksTracked_records_mono hashNode step₁.1 step₁.2 r.blocks _ hrec_in₁,
          Or.inr (Or.inl hsubIn₁)⟩

/-- Any tiling whose blocks all appear in `t.Subtree hashNode` evaluates to `t.root hashNode`! -/
theorem tilingEval_of_subtrees {Hash : Type} (hashNode : Hash → Hash → Hash)
    {h P : Nat} (t : EvalTree Hash h P) (hP : 2 ^ h ∣ P)
    {bs' : List (Peak × Hash)} (ht' : ValidTiling P (2 ^ h) (bs'.map Prod.fst))
    (hsub : ∀ bh ∈ bs', t.Subtree hashNode bh.1 bh.2) :
    TilingEval hashNode h P bs' (t.root hashNode) := by
  induction t generalizing bs' with
  | cut h₀ P₀ x₀ =>
    cases bs' with
    | nil =>
      simp only [List.map_nil] at ht'
      have hnil : ∀ {p r : Nat}, ValidTiling p r [] → r = 0 := fun h => by cases h; rfl
      have h0 := hnil ht'
      have := Nat.two_pow_pos h₀
      omega
    | cons head tail =>
      rcases head with ⟨b, x⟩
      rcases hsub (b, x) (List.mem_cons_self ..) with ⟨rfl, rfl⟩
      simp only [List.map_cons] at ht'
      have hcons : ∀ {p r : Nat} {hd : Peak} {tl : List Peak},
          ValidTiling p r (hd :: tl) → ValidTiling (p + hd.size) (r - hd.size) tl := by
        intro p r hd tl h; cases h with | cons _ _ _ _ htail => exact htail
      have htail := hcons ht'
      cases tail with
      | nil => exact TilingEval.single h₀ P₀ x
      | cons pair2 _ =>
        simp only [List.map_cons] at htail
        have hzero : 2 ^ h₀ - (⟨h₀, P₀⟩ : Peak).size = 0 := by simp [Peak.size]
        rw [hzero] at htail
        cases htail with
        | cons _ _ _ hle2 _ =>
          have := pair2.1.size_pos
          omega
  | @node hc Pc l r ihl ihr =>
    rcases validTiling_split_pow2 hc Pc hP (bs'.map Prod.fst) ht' with
      hsingle | ⟨bs₁_b, bs₂_b, hmap_eq, ht₁, ht₂⟩
    · cases bs' with
      | nil => simp at hsingle
      | cons head tail =>
        rcases head with ⟨b, x⟩
        cases tail with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsingle
          rcases hsingle with ⟨rfl, _⟩
          have hxe := EvalTree.Subtree.unique hashNode (EvalTree.node l r)
            (hsub _ (List.mem_cons_self ..)) (Or.inl ⟨rfl, rfl⟩)
          subst hxe
          exact TilingEval.single (hc + 1) Pc (hashNode (l.root hashNode) (r.root hashNode))
        | cons _ _ => simp at hsingle
    · let k := bs₁_b.length
      let bs'₁ := bs'.take k
      let bs'₂ := bs'.drop k
      have hbs'_eq : bs' = bs'₁ ++ bs'₂ := (List.take_append_drop k bs').symm
      have hmap₁ : bs'₁.map Prod.fst = bs₁_b := by
        dsimp [bs'₁]; rw [List.map_take, hmap_eq, List.take_left]
      have hmap₂ : bs'₂.map Prod.fst = bs₂_b := by
        dsimp [bs'₂]; rw [List.map_drop, hmap_eq, List.drop_left]
      have hP_c : 2 ^ hc ∣ Pc := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hP
      have hP_mid : 2 ^ hc ∣ (Pc + 2 ^ hc) := Nat.dvd_add hP_c (Nat.dvd_refl _)
      have hsub₁ : ∀ bh ∈ bs'₁, l.Subtree hashNode bh.1 bh.2 := by
        intro bh hmem
        have hmem' : bh ∈ bs' := hbs'_eq ▸ List.mem_append_left _ hmem
        have hbnd := ht₁.mem_bounds (hmap₁ ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
        have hb_pos := bh.1.size_pos
        rcases hsub bh hmem' with ⟨heq_b, _⟩ | hl | hr
        · rw [heq_b] at hbnd; dsimp [Peak.endExcl, Peak.size] at hbnd; rw [Nat.pow_succ] at hbnd; omega
        · exact hl
        · have hb_r := hr.bounds; dsimp [Peak.endExcl] at hbnd; omega
      have hsub₂ : ∀ bh ∈ bs'₂, r.Subtree hashNode bh.1 bh.2 := by
        intro bh hmem
        have hmem' : bh ∈ bs' := hbs'_eq ▸ List.mem_append_right _ hmem
        have hbnd := ht₂.mem_bounds (hmap₂ ▸ List.mem_map_of_mem (f := Prod.fst) hmem)
        have hb_pos := bh.1.size_pos
        rcases hsub bh hmem' with ⟨heq_b, _⟩ | hl | hr
        · rw [heq_b] at hbnd; dsimp [Peak.endExcl, Peak.size] at hbnd; omega
        · have hb_l := hl.bounds; dsimp [Peak.endExcl] at hb_l; omega
        · exact hr
      rw [hbs'_eq]
      exact TilingEval.split (ihl hP_c (hmap₁ ▸ ht₁) hsub₁) (ihr hP_mid (hmap₂ ▸ ht₂) hsub₂)

end TwinPeaks
