/-
  Plain binary Merkle tree `PeakProof` with per-signature blinded padding (`padTreeHash`,
  `U(pad, h, p)` on the blocks of `cover(n, 2^H - n)`), `SeedMode`,
  domain-separated §5 stateless single-pass verification, completeness of full-tree
  proofs (for arbitrary `n`), loose proofs, fallback proofs, and collision-resistant +
  EUF-CMA soundness (§9.1).
-/
import TwinPeaks.Impl.GGM
import TwinPeaks.Impl.Merkle

namespace TwinPeaks

/-- Abstract cryptographic operations (§2), including the blinded padding-block hash
    `hashUnwritten pad h p = U(pad, h, p)`, the per-signature padding pad
    `hashPad K_root n = pad_n`, and application `Domain` separation on `hashSign` (binding
    `(domain, root, seqId, height)` without binding `n`). -/
structure CryptoOps (Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type) where
  hashLeaf      : Digest → Seed → SeqId → Hash
  hashNode      : Hash → Hash → Hash
  hashUnwritten : Seed → Nat → Nat → Hash
  hashPad       : Seed → Nat → Seed
  hashSign      : Domain → Hash → SeqId → Nat → Hash
  hashSeq       : Seed → SeqId
  ggmLeft       : Seed → SeqId → Nat → Nat → Seed
  ggmRight      : Seed → SeqId → Nat → Nat → Seed
  pubOf         : PrivKey → PubKey
  validPub      : PubKey → Bool
  sign          : PrivKey → Hash → Sig
  verify        : PubKey → Hash → Sig → Bool

/-- Standard correctness of `sign` / `verify` for valid keypairs. -/
structure LawfulCrypto {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) : Prop where
  valid_pubOf : ∀ sk, ops.validPub (ops.pubOf sk) = true
  verify_sign : ∀ sk msg, ops.verify (ops.pubOf sk) msg (ops.sign sk msg) = true

/-- Hash a written `(digest, salt)` leaf of the sequence `sid` (§3.3:
    `BLAKE3_KEYED(K_LEAF, digest || salt || seq_id)`). -/
def hashTreeLeaf {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId) :
    Digest × Seed → Hash :=
  fun ds => ops.hashLeaf ds.1 ds.2 sid

/-- Hash of the honest tree signed at written count `n` with padding pad `pad` (§3.3): walking
    top-down, the first node `(h, p)` lying wholly in `[n, ∞)` is a padding block (a block of
    `cover(n, 2^H - n)`) and hashes to `U(pad, h, p)`; every other node is a plain Merkle node
    or written leaf. Leaf values at indices `≥ n` are never hashed. -/
def padTreeHash {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId) (pad : Seed) (n : Nat) :
    {h p : Nat} → DyadicTree (Digest × Seed) h p → Hash
  | 0, p, .leaf _ v => if n ≤ p then ops.hashUnwritten pad 0 p else hashTreeLeaf ops sid v
  | h + 1, p, .node l r =>
    if n ≤ p then ops.hashUnwritten pad (h + 1) p
    else ops.hashNode (padTreeHash ops sid pad n l) (padTreeHash ops sid pad n r)

/-- A node wholly in `[n, ∞)` reached by `padTreeHash` is a padding block. -/
theorem padTreeHash_of_le {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId) (pad : Seed) (n : Nat)
    {h p : Nat} (t : DyadicTree (Digest × Seed) h p) (hle : n ≤ p) :
    padTreeHash ops sid pad n t = ops.hashUnwritten pad h p := by
  cases t with
  | leaf _ v => simp [padTreeHash, hle]
  | node l r => simp [padTreeHash, hle]

/-- On a block wholly inside the written prefix `[0, n)`, `padTreeHash` is the plain Merkle hash. -/
theorem padTreeHash_written {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId) (pad : Seed) (n : Nat)
    {h p : Nat} (t : DyadicTree (Digest × Seed) h p) (hle : p + 2 ^ h ≤ n) :
    padTreeHash ops sid pad n t = treeHash (hashTreeLeaf ops sid) ops.hashNode t := by
  induction t with
  | leaf p₀ v =>
    have hlt : ¬ n ≤ p₀ := by simp at hle; omega
    simp [padTreeHash, treeHash, hlt]
  | @node h' p' l r ihl ihr =>
    have hpow : 2 ^ (h' + 1) = 2 ^ h' + 2 ^ h' := by rw [Nat.pow_succ]; omega
    have hpos := Nat.two_pow_pos h'
    have hlt : ¬ n ≤ p' := by omega
    simp only [padTreeHash, treeHash, hlt, ↓reduceIte]
    rw [ihl (by omega), ihr (by omega)]

/-- `buildTree` only depends on the leaf generator inside its block. -/
theorem buildTree_congr {L : Type} (f g : Nat → L) (h p : Nat)
    (hfg : ∀ i, p ≤ i → i < p + 2 ^ h → f i = g i) :
    buildTree f h p = buildTree g h p := by
  induction h generalizing p with
  | zero => simp only [buildTree]; rw [hfg p (Nat.le_refl _) (by simp)]
  | succ c ih =>
    simp only [buildTree]
    have hpow : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
    rw [ih p (fun i h1 h2 => hfg i h1 (by omega)),
      ih (p + 2 ^ c) (fun i h1 h2 => hfg i (by omega) (by omega))]

/-- `padTreeHash` of a built tree only depends on the written leaves `[0, n)`. -/
theorem padTreeHash_buildTree_congr {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId) (pad : Seed) (n : Nat)
    (f g : Nat → Digest × Seed) (hfg : ∀ i, i < n → f i = g i) (h p : Nat) :
    padTreeHash ops sid pad n (buildTree f h p) = padTreeHash ops sid pad n (buildTree g h p) := by
  induction h generalizing p with
  | zero =>
    by_cases hle : n ≤ p
    · simp [buildTree, padTreeHash, hle]
    · simp only [buildTree, padTreeHash, hle, ↓reduceIte]; rw [hfg p (by omega)]
  | succ c ih =>
    by_cases hle : n ≤ p
    · simp [buildTree, padTreeHash, hle]
    · simp only [buildTree, padTreeHash, hle, ↓reduceIte]; rw [ih p, ih (p + 2 ^ c)]

/-- Build the canonical height-`H` plain Merkle tree over leaves `leafFn 0, leafFn 1, …` (§3.3);
    only the written prefix `[0, n)` is ever hashed, by `padTreeHash`. -/
def buildSequenceTree {Digest Seed : Type}
    (leafFn : Nat → Digest × Seed) (H : Nat) : DyadicTree (Digest × Seed) H 0 :=
  buildTree leafFn H 0

/-- If every block `(b, x) ∈ bs` matches `treeHash (buildTree f b.h b.p)`, then any
    `TilingEval` of `bs` over `(H, P)` evaluates to `treeHash (buildTree f H P)`. -/
theorem tilingEval_eq_buildTree {L Hash : Type}
    (hashLeaf : L → Hash) (hashNode : Hash → Hash → Hash)
    (f : Nat → L) {H P : Nat} {bs : List (Peak × Hash)} {root : Hash}
    (hev : TilingEval hashNode H P bs root)
    (hmatch : ∀ b x, (b, x) ∈ bs → x = treeHash hashLeaf hashNode (buildTree f b.h b.p)) :
    root = treeHash hashLeaf hashNode (buildTree f H P) := by
  induction hev with
  | single h₀ P₀ x =>
    exact hmatch ⟨h₀, P₀⟩ x (List.mem_cons_self ..)
  | @split h' P' bs₁ bs₂ r₁ r₂ _ _ ih₁ ih₂ =>
    simp only [buildTree, treeHash]
    rw [ih₁ (fun b x hm => hmatch b x (List.mem_append_left _ hm)),
        ih₂ (fun b x hm => hmatch b x (List.mem_append_right _ hm))]

/-- Padded analogue of `tilingEval_eq_buildTree`: if every block matches `padTreeHash` of its
    subtree and every block starting at or after `n` is maximal among aligned blocks inside
    `[n, E)`, then the tiling evaluates to `padTreeHash` of the whole tree. -/
theorem tilingEval_eq_padTree {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId) (pad : Seed) (n E : Nat)
    (f : Nat → Digest × Seed) {H P : Nat} {bs : List (Peak × Hash)} {root : Hash}
    (hev : TilingEval ops.hashNode H P bs root)
    (hP : 2 ^ H ∣ P) (hE : P + 2 ^ H ≤ E)
    (hmatch : ∀ b x, (b, x) ∈ bs → x = padTreeHash ops sid pad n (buildTree f b.h b.p))
    (hmax : ∀ b x, (b, x) ∈ bs → n ≤ b.p → ∀ big : Peak, big.Aligned → n ≤ big.p →
      big.endExcl ≤ E → b.SubsetOf big → big.h ≤ b.h) :
    root = padTreeHash ops sid pad n (buildTree f H P) := by
  induction hev with
  | single h₀ P₀ x =>
    exact hmatch ⟨h₀, P₀⟩ x (List.mem_cons_self ..)
  | @split h' P' bs₁ bs₂ r₁ r₂ hev₁ hev₂ ih₁ ih₂ =>
    have hpow : 2 ^ (h' + 1) = 2 ^ h' + 2 ^ h' := by rw [Nat.pow_succ]; omega
    have hP_c : 2 ^ h' ∣ P' := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) hP
    have hP_mid : 2 ^ h' ∣ (P' + 2 ^ h') := Nat.dvd_add hP_c (Nat.dvd_refl _)
    have hlt : ¬ n ≤ P' := by
      intro hle
      have hvt := hev₁.validTiling hP_c
      have hne : bs₁ ≠ [] := by
        intro hnil; rw [hnil] at hvt
        have hnil' : ∀ {p r : Nat}, ValidTiling p r [] → r = 0 := fun h => by cases h; rfl
        have := hnil' hvt; have := Nat.two_pow_pos h'; omega
      rcases List.exists_mem_of_ne_nil bs₁ hne with ⟨⟨b, x⟩, hbx⟩
      rcases hvt.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hbx) with ⟨_, hlo, hhi⟩
      have hbig := hmax b x (List.mem_append_left _ hbx) (by dsimp at hlo; omega)
        ⟨h' + 1, P'⟩ hP hle (by dsimp [Peak.endExcl, Peak.size]; omega)
        (by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hlo hhi ⊢; omega)
      have hsz : 2 ^ b.h ≤ 2 ^ h' := by dsimp [Peak.endExcl, Peak.size] at hlo hhi; omega
      have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hsz
      dsimp at hbig; omega
    simp only [buildTree, padTreeHash, hlt, ↓reduceIte]
    rw [ih₁ hP_c (by omega) (fun b x hm => hmatch b x (List.mem_append_left _ hm))
          (fun b x hm => hmax b x (List.mem_append_left _ hm)),
        ih₂ hP_mid (by omega) (fun b x hm => hmatch b x (List.mem_append_right _ hm))
          (fun b x hm => hmax b x (List.mem_append_right _ hm))]

/-- **Collision-Resistant Padded Merkle Extraction:** if an untrusted `TilingEval` reproduces
    `padTreeHash` of an honest tree, every height-0 block `(⟨0, idx⟩, x)` of the untrusted tiling
    is either the honest written leaf at `idx < n` or the honest padding leaf `U(pad, 0, idx)`. -/
theorem tilingEval_sound_against_padTree {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hNodeInj : ∀ a₁ b₁ a₂ b₂, ops.hashNode a₁ b₁ = ops.hashNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hNodeNeU : ∀ l r s h p, ops.hashNode l r ≠ ops.hashUnwritten s h p)
    (sid : SeqId) (pad : Seed) (n : Nat)
    {h P : Nat} (t : DyadicTree (Digest × Seed) h P)
    {bs : List (Peak × Hash)} {root : Hash}
    (hev : TilingEval ops.hashNode h P bs root)
    (hroot : root = padTreeHash ops sid pad n t) :
    ∀ idx x, (⟨0, idx⟩, x) ∈ bs →
      ∃ v, (idx, v) ∈ treeLeaves t ∧
        ((idx < n ∧ x = hashTreeLeaf ops sid v) ∨ x = ops.hashUnwritten pad 0 idx) := by
  induction t generalizing bs root with
  | leaf p₀ v =>
    cases hev with
    | single _ _ _ =>
      intro idx x hmem
      simp only [List.mem_singleton, Prod.mk.injEq, Peak.mk.injEq] at hmem
      rcases hmem with ⟨⟨_, hidx⟩, hx⟩
      subst hidx hx
      refine ⟨v, by simp [treeLeaves], ?_⟩
      by_cases hle : n ≤ idx
      · right; simpa [padTreeHash, hle] using hroot
      · left; exact ⟨by omega, by simpa [padTreeHash, hle] using hroot⟩
  | @node h' p' l r ihl ihr =>
    by_cases hle : n ≤ p'
    · have hroot' : root = ops.hashUnwritten pad (h' + 1) p' := by
        simpa [padTreeHash, hle] using hroot
      cases hev with
      | single _ _ _ =>
        intro idx x hmem
        simp only [List.mem_singleton, Prod.mk.injEq, Peak.mk.injEq] at hmem
        rcases hmem with ⟨⟨hh, _⟩, _⟩
        omega
      | split _ _ => exact absurd hroot' (hNodeNeU _ _ _ _ _)
    · change root = (if n ≤ p' then ops.hashUnwritten pad (h' + 1) p'
          else ops.hashNode (padTreeHash ops sid pad n l) (padTreeHash ops sid pad n r)) at hroot
      simp only [hle, ↓reduceIte] at hroot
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

/-- **Block-Level Padded Merkle Extraction:** if an untrusted `TilingEval` reproduces
    `padTreeHash` of an honest tree, then (under collision resistance) **every** block `(b, x)` of the
    tiling, at any height, carries the honest `padTreeHash` of the honest subtree at `b`. -/
theorem tilingEval_blocks_sound_against_padTree {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hNodeInj : ∀ a₁ b₁ a₂ b₂, ops.hashNode a₁ b₁ = ops.hashNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hNodeNeU : ∀ l r s h p, ops.hashNode l r ≠ ops.hashUnwritten s h p)
    (sid : SeqId) (pad : Seed) (n : Nat)
    {h P : Nat} (t : DyadicTree (Digest × Seed) h P)
    {bs : List (Peak × Hash)} {root : Hash}
    (hev : TilingEval ops.hashNode h P bs root)
    (hroot : root = padTreeHash ops sid pad n t) :
    ∀ b x, (b, x) ∈ bs →
      ∃ t' : DyadicTree (Digest × Seed) b.h b.p,
        x = padTreeHash ops sid pad n t' ∧ ∀ e ∈ treeLeaves t', e ∈ treeLeaves t := by
  induction t generalizing bs root with
  | leaf p₀ v =>
    cases hev with
    | single _ _ _ =>
      intro b x hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨.leaf p₀ v, hroot, fun _ he => he⟩
  | @node h' p' l r ihl ihr =>
    cases hev with
    | single _ _ _ =>
      intro b x hmem
      simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨.node l r, hroot, fun _ he => he⟩
    | @split _ _ _ _ r₁ r₂ hev₁ hev₂ =>
      by_cases hle : n ≤ p'
      · have hroot' : ops.hashNode r₁ r₂ = ops.hashUnwritten pad (h' + 1) p' := by
          simpa [padTreeHash, hle] using hroot
        exact absurd hroot' (hNodeNeU _ _ _ _ _)
      · change _ = (if n ≤ p' then ops.hashUnwritten pad (h' + 1) p'
            else ops.hashNode (padTreeHash ops sid pad n l) (padTreeHash ops sid pad n r)) at hroot
        simp only [hle, ↓reduceIte] at hroot
        rcases hNodeInj _ _ _ _ hroot with ⟨hr₁, hr₂⟩
        intro b x hmem
        rcases List.mem_append.mp hmem with hm₁ | hm₂
        · rcases ihl hev₁ hr₁ b x hm₁ with ⟨t', hx, hsub⟩
          exact ⟨t', hx, fun e he => List.mem_append_left _ (hsub e he)⟩
        · rcases ihr hev₂ hr₂ b x hm₂ with ⟨t', hx, hsub⟩
          exact ⟨t', hx, fun e he => List.mem_append_right _ (hsub e he)⟩

/-- Every member of a `ValidTiling` is aligned. -/
theorem validTiling_mem_aligned {pos rem : Nat} {bs : List Peak}
    (ht : ValidTiling pos rem bs) {b : Peak} (hb : b ∈ bs) : b.Aligned := by
  induction ht with
  | nil _ => cases hb
  | cons b₀ _ hal _ _ ih =>
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hrest
    · exact hal
    · exact ih hrest

/-- How GGM blinding seeds are carried in a `PeakProof` (§4.1). -/
inductive SeedMode where
  | revealed
  | prefix
  | looseStep
  deriving DecidableEq, Repr

/-- Logical plain-Merkle-tree `PeakProof` (§4.1). `pad` carries the per-signature padding pad
    and must be present iff `unwritten > 0`. -/
structure PeakProof (PubKey SeqId Seed Hash DigestRef Sig : Type) where
  author      : PubKey
  seqId       : SeqId
  height      : Nat
  unwritten   : Nat
  pad         : Option Seed
  firstHidden : Bool
  runLengths  : List Nat
  seedMode    : SeedMode
  seeds       : List Seed
  hashes      : List Hash
  entries     : List DigestRef
  signature   : Sig
  deriving Repr

/-- The proof-level padding pad for a tree with `unwritten` padding leaves: `none` when there is
    no padding (§4.1). -/
def mkPad {Seed : Type} (unwritten : Nat) (pad : Seed) : Option Seed :=
  if unwritten = 0 then none else some pad

/-- Expand `(firstHidden, runLengths)` into alternating `(isHidden, length)` runs. -/
def expandRuns : Bool → List Nat → List (Bool × Nat)
  | _, [] => []
  | isHid, c :: cs => (isHid, c) :: expandRuns (!isHid) cs

def sumLengths : List Nat → Nat
  | [] => 0
  | c :: cs => c + sumLengths cs

theorem sumLengths_expandRuns (isHid : Bool) (ls : List Nat) :
    (expandRuns isHid ls).foldr (fun rc acc => rc.2 + acc) 0 = sumLengths ls := by
  induction ls generalizing isHid with
  | nil => rfl
  | cons c cs ih => simp [expandRuns, sumLengths, ih (!isHid)]

/-- Pair consecutive leaf indices `pos, pos + 1, ...` with values into height-0 peaks. -/
def unitBlocks {α : Type} (pos : Nat) : List α → List (Peak × α)
  | [] => []
  | x :: xs => (⟨0, pos⟩, x) :: unitBlocks (pos + 1) xs

theorem unitBlocks_length {α : Type} (pos : Nat) (xs : List α) :
    (unitBlocks pos xs).length = xs.length := by
  induction xs generalizing pos with
  | nil => rfl
  | cons _ rest ih => simp [unitBlocks, ih (pos + 1)]

theorem unitBlocks_validTiling {α : Type} (pos : Nat) (xs : List α) :
    ValidTiling pos xs.length ((unitBlocks pos xs).map Prod.fst) := by
  induction xs generalizing pos with
  | nil => exact ValidTiling.nil pos
  | cons _ xs ih =>
    simp only [unitBlocks, List.map_cons, List.length_cons]
    refine ValidTiling.cons ⟨0, pos⟩ rfl ⟨pos, by simp [Peak.size]⟩ (by simp [Peak.size]) ?_
    exact ih (pos + 1)

theorem unitBlocks_mem_iff {α : Type} (pos : Nat) (xs : List α) (b : Peak) (v : α) :
    (b, v) ∈ unitBlocks pos xs ↔
      ∃ i : Nat, ∃ _ : i < xs.length, b = ⟨0, pos + i⟩ ∧ v = xs[i] := by
  induction xs generalizing pos with
  | nil => simp [unitBlocks]
  | cons _ xs ih =>
    simp only [unitBlocks, List.mem_cons, Prod.mk.injEq, List.length_cons]
    constructor
    · rintro (⟨rfl, rfl⟩ | htail)
      · exact ⟨0, by omega, by simp, rfl⟩
      · rcases (ih (pos + 1)).mp htail with ⟨i, hi, rfl, rfl⟩
        refine ⟨i + 1, by omega, ?_, rfl⟩
        simp [Nat.add_assoc, Nat.add_comm 1 i]
    · rintro ⟨i, hi, rfl, rfl⟩
      cases i with
      | zero => left; simp
      | succ j =>
        right
        rw [ih (pos + 1)]
        refine ⟨j, by omega, ?_, rfl⟩
        simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- Look up an ancestor `(anc, sAnc)` in `coverSeeds` containing `target` and derive `seed(target)`. -/
def deriveFromCover {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (coverSeeds : List (Peak × Seed)) (target : Peak) : Option Seed :=
  match coverSeeds.find? (fun bs => decide (target.h ≤ bs.1.h ∧ bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) with
  | some (anc, sAnc) => some (deriveSubseed ggmLeft ggmRight sid anc.h anc.p sAnc target.h target.p)
  | none => none

theorem deriveFromCover_some_of_mem {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (coverSeeds : List (Peak × Seed)) (target anc : Peak) (sAnc : Seed)
    (hmem : (anc, sAnc) ∈ coverSeeds)
    (hle : target.h ≤ anc.h) (hsub : target.SubsetOf anc) :
    ∃ anc' sAnc', (anc', sAnc') ∈ coverSeeds ∧
      target.h ≤ anc'.h ∧ target.SubsetOf anc' ∧
      deriveFromCover ggmLeft ggmRight sid coverSeeds target =
        some (deriveSubseed ggmLeft ggmRight sid anc'.h anc'.p sAnc' target.h target.p) := by
  unfold deriveFromCover
  have hex : ∃ x ∈ coverSeeds,
      decide (target.h ≤ x.1.h ∧ x.1.p ≤ target.p ∧ target.endExcl ≤ x.1.endExcl) = true :=
    ⟨(anc, sAnc), hmem, decide_eq_true ⟨hle, hsub.1, hsub.2⟩⟩
  cases hfind : coverSeeds.find?
      (fun bs => decide (target.h ≤ bs.1.h ∧ bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) with
  | none =>
    rcases hex with ⟨x, hxm, hxp⟩
    exact absurd (List.find?_eq_none.mp hfind x hxm) (by simp [hxp])
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hfind
    have hpcond := of_decide_eq_true (List.find?_some (p := fun bs : Peak × Seed =>
      decide (target.h ≤ bs.1.h ∧ bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) hfind)
    exact ⟨p.1, p.2, hpmem, hpcond.1, ⟨hpcond.2.1, hpcond.2.2⟩, rfl⟩

theorem deriveFromCover_eq_root {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (coverSeeds : List (Peak × Seed)) (rootSeed : Seed) (target : Peak)
    (hroot : ∀ anc sAnc, (anc, sAnc) ∈ coverSeeds →
      anc.Aligned ∧ anc.endExcl ≤ 2 ^ 64 ∧
      sAnc = deriveSubseed ggmLeft ggmRight sid 64 0 rootSeed anc.h anc.p)
    (hres : ∃ anc sAnc, (anc, sAnc) ∈ coverSeeds ∧ target.h ≤ anc.h ∧ target.SubsetOf anc) :
    deriveFromCover ggmLeft ggmRight sid coverSeeds target =
      some (deriveSubseed ggmLeft ggmRight sid 64 0 rootSeed target.h target.p) := by
  rcases hres with ⟨anc, sAnc, hmem, hle, hsub⟩
  rcases deriveFromCover_some_of_mem ggmLeft ggmRight sid coverSeeds target anc sAnc hmem hle hsub with
    ⟨anc', sAnc', hmem', hle', hsub', heq⟩
  rw [heq]
  rcases hroot anc' sAnc' hmem' with ⟨hal', hend', hs'⟩
  rw [hs']
  have hroot_sub : anc'.SubsetOf ⟨64, 0⟩ := by
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hend' ⊢; omega
  have hanc_le64 : anc'.h ≤ 64 := by
    have hle2 : 2 ^ anc'.h ≤ 2 ^ 64 := by
      dsimp [Peak.endExcl, Peak.size] at hend'; omega
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle2
  have hroot_al : (Peak.mk 64 0).Aligned := Nat.dvd_zero _
  rw [deriveSubseed_trans ggmLeft ggmRight sid ⟨64, 0⟩ anc' target rootSeed
      hroot_al hal' hle' hanc_le64 hsub' hroot_sub]

/-- Stream salts across a list of `(Peak, Seed)` pairs. -/
def expandBlockSeeds {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId) :
    List (Peak × Seed) → List Seed
  | [] => []
  | (b, s) :: rest =>
    streamBlockSalts ggmLeft ggmRight sid b.h b.p s ++ expandBlockSeeds ggmLeft ggmRight sid rest

theorem expandBlockSeeds_length {Seed SeqId : Type}
    (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (pos rem : Nat) (bs : List Peak) (bSeeds : List Seed)
    (ht : ValidTiling pos rem bs) (hlen : bSeeds.length = bs.length) :
    (expandBlockSeeds ggmLeft ggmRight sid (bs.zip bSeeds)).length = rem := by
  induction ht generalizing bSeeds with
  | nil _ =>
    cases bSeeds with
    | nil => rfl
    | cons _ _ => simp at hlen
  | @cons _ _ b _ _ _ hle _ ih =>
    cases bSeeds with
    | nil => simp at hlen
    | cons s sRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, expandBlockSeeds, List.length_append,
        streamBlockSalts_length, ih sRest hlen]
      dsimp [Peak.size] at hle ⊢
      omega

theorem expandBlockSeeds_getElem {Seed SeqId : Type}
    (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (pos rem : Nat) (bs : List Peak) (bSeeds : List Seed)
    (ht : ValidTiling pos rem bs) (hlen : bSeeds.length = bs.length)
    (i : Nat) (hi : i < rem) :
    ∃ b s, (b, s) ∈ bs.zip bSeeds ∧ b.ContainsIndex (pos + i) ∧
      (expandBlockSeeds ggmLeft ggmRight sid (bs.zip bSeeds))[i]'(by
        rw [expandBlockSeeds_length ggmLeft ggmRight sid pos rem bs bSeeds ht hlen]; exact hi) =
        deriveSubseed ggmLeft ggmRight sid b.h b.p s 0 (pos + i) := by
  induction ht generalizing bSeeds i with
  | nil _ => omega
  | @cons p r b rest hp hal hle htail ih =>
    cases bSeeds with
    | nil => simp at hlen
    | cons s sRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, expandBlockSeeds]
      by_cases hlt : i < 2 ^ b.h
      · refine ⟨b, s, List.mem_cons_self .., ?_, ?_⟩
        · dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size]; omega
        · rw [List.getElem_append_left (by rw [streamBlockSalts_length]; exact hlt)]
          rw [streamBlockSalts_getElem ggmLeft ggmRight sid b.h b.p s i hlt, hp]
      · have hlenHead : (streamBlockSalts ggmLeft ggmRight sid b.h b.p s).length = b.size :=
          streamBlockSalts_length ..
        have hi' : i - b.size < r - b.size := by dsimp [Peak.size] at hlt hle ⊢; omega
        rcases ih sRest hlen (i - b.size) hi' with ⟨b', s', hmem', hcont', hget'⟩
        have heq_idx : p + b.size + (i - b.size) = p + i := by dsimp [Peak.size] at hlt ⊢; omega
        rw [heq_idx] at hcont' hget'
        refine ⟨b', s', List.mem_cons_of_mem _ hmem', hcont', ?_⟩
        rw [List.getElem_append_right (by rw [hlenHead]; dsimp [Peak.size] at hlt ⊢; omega)]
        simp only [hlenHead]
        exact hget'

/-- Map an `Option`-returning function across a list. -/
def mapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, mapOption f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

theorem mapOption_length {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : mapOption f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => dsimp [mapOption] at h; cases h; rfl
  | cons x rest ih =>
    dsimp [mapOption] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some y =>
      cases hrest : mapOption f rest with
      | none => simp [hfx, hrest] at h
      | some ys' =>
        simp only [hfx, hrest, Option.some.injEq] at h
        rw [← h]; simp [ih ys' hrest]

theorem mapOption_getElem {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : mapOption f xs = some ys) (i : Nat) (hi : i < xs.length) :
    f xs[i] = some (ys[i]'(by rw [mapOption_length f xs ys h]; exact hi)) := by
  induction xs generalizing ys i with
  | nil => cases hi
  | cons x rest ih =>
    dsimp [mapOption] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some y =>
      cases hrest : mapOption f rest with
      | none => simp [hfx, hrest] at h
      | some ys' =>
        simp only [hfx, hrest, Option.some.injEq] at h
        cases h
        cases i with
        | zero => exact hfx
        | succ j => exact ih ys' hrest j (Nat.lt_of_succ_lt_succ hi)

/-- Derive (under `wideCover = some cov`) or consume (under `wideCover = none`) block seeds for
    a revealed run's cover blocks `bs`. -/
def obtainBlockSeeds {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (wideCover : Option (List (Peak × Seed)))
    (bs : List Peak) (seeds : List Seed) : Option (List Seed × List Seed) :=
  match wideCover with
  | some cov =>
    match mapOption (deriveFromCover ggmLeft ggmRight sid cov) bs with
    | some bSeeds => some (bSeeds, seeds)
    | none => none
  | none =>
    if seeds.length < bs.length then none
    else some (seeds.take bs.length, seeds.drop bs.length)

theorem obtainBlockSeeds_length {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (wideCover : Option (List (Peak × Seed)))
    (bs : List Peak) (seeds bSeeds remSeeds : List Seed)
    (h : obtainBlockSeeds ggmLeft ggmRight sid wideCover bs seeds = some (bSeeds, remSeeds)) :
    bSeeds.length = bs.length := by
  unfold obtainBlockSeeds at h
  cases wideCover with
  | some cov =>
    cases hm : mapOption (deriveFromCover ggmLeft ggmRight sid cov) bs with
    | none => simp [hm] at h
    | some res =>
      simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact mapOption_length _ bs res hm
  | none =>
    by_cases hlt : seeds.length < bs.length
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_take]
      omega

/-- State threaded left-to-right across runs during §5 verification. -/
structure ParseResult (Hash DigestRef Seed : Type) where
  blocks        : List (Peak × Hash)
  revealed      : List (Nat × DigestRef × Seed)
  revealedCover : List (Peak × Seed)
  remSeeds      : List Seed
  remHashes     : List Hash
  remEntries    : List DigestRef

/-- Parse and hash all runs over `[0, n)` left-to-right (§5 Step 5). -/
def parseRuns {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) :
    List (Bool × Nat) → List Seed → List Hash → List DigestRef →
      Option (ParseResult Hash DigestRef Seed)
  | [], seeds, hashes, entries =>
    some ⟨[], [], [], seeds, hashes, entries⟩
  | (true, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    if hashes.length < bs.length then none
    else
      let curHashes := hashes.take bs.length
      let remHashes := hashes.drop bs.length
      let curBlocks := bs.zip curHashes
      match parseRuns ops sid resolve wideCover (pos + c) rest seeds remHashes entries with
      | none => none
      | some tail =>
        some { tail with blocks := curBlocks ++ tail.blocks }
  | (false, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    match obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover bs seeds with
    | none => none
    | some (bSeeds, remSeeds) =>
      if entries.length < c then none
      else
        let curEntries := entries.take c
        let remEntries := entries.drop c
        let curCov := bs.zip bSeeds
        let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight sid curCov
        let pairs := curEntries.zip salts
        let leafHashes := pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2 sid)
        let curBlocks := unitBlocks pos leafHashes
        let curRevealed := (unitBlocks pos pairs).map (fun x => (x.1.p, x.2.1, x.2.2))
        match parseRuns ops sid resolve wideCover (pos + c) rest remSeeds hashes remEntries with
        | none => none
        | some tail =>
          some {
            tail with
            blocks := curBlocks ++ tail.blocks
            revealed := curRevealed ++ tail.revealed
            revealedCover := curCov ++ tail.revealedCover
          }

/-- Steps 1–3 of §5 Stateless Verification (public key, tree bounds, minimal height
    `height = treeHeight n`, run sum = `n`, and the padding pad present iff `unwritten > 0`). -/
def headerChecksOk {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : Bool :=
  ops.validPub proof.author &&
  decide (proof.height < 64) &&
  decide (proof.unwritten < 2 ^ proof.height) &&
  (proof.height == treeHeight (2 ^ proof.height - proof.unwritten)) &&
  !proof.runLengths.isEmpty &&
  proof.runLengths.all (fun c => decide (1 ≤ c)) &&
  (sumLengths proof.runLengths == 2 ^ proof.height - proof.unwritten) &&
  !proof.entries.isEmpty &&
  (proof.pad.isSome == (proof.unwritten != 0))

theorem headerChecksOk_unpack {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (h : headerChecksOk ops proof = true) :
    ops.validPub proof.author = true ∧
    proof.height < 64 ∧
    proof.unwritten < 2 ^ proof.height ∧
    proof.runLengths ≠ [] ∧
    (∀ c ∈ proof.runLengths, 1 ≤ c) ∧
    sumLengths proof.runLengths = 2 ^ proof.height - proof.unwritten ∧
    proof.entries ≠ [] := by
  unfold headerChecksOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The header check requires the minimal height for the span (§5 Step 2), in every seed mode. -/
theorem headerChecksOk_height {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (h : headerChecksOk ops proof = true) :
    proof.height = treeHeight (2 ^ proof.height - proof.unwritten) := by
  unfold headerChecksOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.2

/-- The padding pad accepted by the header check is present iff `unwritten > 0` (§5 Step 2). -/
theorem headerChecksOk_pad {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (h : headerChecksOk ops proof = true) :
    proof.pad.isSome = (proof.unwritten != 0) := by
  unfold headerChecksOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- Validate `seedMode` and build `(wideCover, initSeeds)` (§5 Step 4). -/
def wideCoverForProof {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) :
    Option (Option (List (Peak × Seed)) × List Seed) :=
  let n := 2 ^ proof.height - proof.unwritten
  match proof.seedMode with
  | .revealed => some (none, proof.seeds)
  | .prefix =>
    let pks := peaks n
    if proof.seeds.length == pks.length then
      some (some (pks.zip proof.seeds), [])
    else none
  | .looseStep =>
    match proof.seeds with
    | [sStep] =>
      if proof.entries.length == 1 &&
         (if n == 1 then
            !proof.firstHidden && proof.runLengths == [1] && proof.hashes.isEmpty
          else
            proof.firstHidden && proof.runLengths == [n - 1, 1]) then
        some (some [(stepBlock n, sStep)], [])
      else none
    | _ => none

/-- Implicit unwritten tail blocks: each block `(h, p)` of `cover(n, unwritten)` paired with its
    blinded padding hash `U(pad, h, p)` (§5 Step 7); empty without a pad. -/
def unwrittenBlocks {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (pad : Option Seed) (n unwritten : Nat) : List (Peak × Hash) :=
  match pad with
  | some s => (cover n unwritten).map (fun b => (b, ops.hashUnwritten s b.h b.p))
  | none => []

theorem cover_zero (n : Nat) : cover n 0 = [] := by
  rw [cover.eq_def]; simp

theorem unwrittenBlocks_validTiling {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (pad : Option Seed) (n unwritten : Nat) (hpad : pad.isSome = true ∨ unwritten = 0) :
    ValidTiling n unwritten ((unwrittenBlocks ops pad n unwritten).map Prod.fst) := by
  cases pad with
  | none =>
    have hu : unwritten = 0 := by simpa using hpad
    subst hu
    exact ValidTiling.nil n
  | some s =>
    unfold unwrittenBlocks
    rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun b : Peak => (b, ops.hashUnwritten s b.h b.p)) = id := rfl
    rw [hcomp, List.map_id]
    exact cover_validTiling n unwritten

theorem mem_unwrittenBlocks {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    {pad : Option Seed} {n unwritten : Nat} {bh : Peak × Hash}
    (h : bh ∈ unwrittenBlocks ops pad n unwritten) :
    bh.1 ∈ cover n unwritten ∧ ∃ s, pad = some s ∧ bh.2 = ops.hashUnwritten s bh.1.h bh.1.p := by
  cases pad with
  | none => cases h
  | some s =>
    simp only [unwrittenBlocks, List.mem_map] at h
    rcases h with ⟨b, hb, rfl⟩
    exact ⟨hb, s, rfl, rfl⟩

/-- The header's pad-presence check makes the unwritten tail a valid tiling of `[n, n + unwritten)`. -/
theorem headerChecksOk_unwrittenBlocks_validTiling
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (h : headerChecksOk ops proof = true) (n : Nat) :
    ValidTiling n proof.unwritten ((unwrittenBlocks ops proof.pad n proof.unwritten).map Prod.fst) := by
  apply unwrittenBlocks_validTiling
  have hp := headerChecksOk_pad ops proof h
  cases hpad : proof.pad with
  | none => right; rw [hpad] at hp; simpa using hp
  | some _ => left; rfl

/-- The proof-level pad `mkPad` folds the same padding blocks as the raw pad. -/
theorem unwrittenBlocks_mkPad {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (pad : Seed) (n unwritten : Nat) :
    unwrittenBlocks ops (mkPad unwritten pad) n unwritten = unwrittenBlocks ops (some pad) n unwritten := by
  by_cases hu : unwritten = 0
  · subst hu; simp [mkPad, unwrittenBlocks, cover_zero]
  · simp [mkPad, hu]

theorem mkPad_isSome {Seed : Type} (unwritten : Nat) (pad : Seed) :
    (mkPad unwritten pad).isSome = (unwritten != 0) := by
  by_cases hu : unwritten = 0
  · subst hu; simp [mkPad]
  · simp [mkPad, hu]

/-- **Honest root folding:** feeding any tiling `W` of the written prefix `[0, n)` by honest
    written subtrees, followed by the blinded padding blocks of `cover(n, 2^H - n)`, produces the
    honest padded root. -/
theorem feedBlocks_honest_root {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (sid : SeqId) (pad : Seed) (f : Nat → Digest × Seed) (n H : Nat) (hle : n ≤ 2 ^ H) (hH : H < 64)
    (W : List (Peak × Hash)) (hW : ValidTiling 0 n (W.map Prod.fst))
    (hWx : ∀ b x, (b, x) ∈ W → x = treeHash (hashTreeLeaf ops sid) ops.hashNode (buildTree f b.h b.p)) :
    feedBlocks ops.hashNode [] ((W ++ unwrittenBlocks ops (some pad) n (2 ^ H - n)).map
        fun bh => (bh.1.h, bh.2)) =
      [(H, padTreeHash ops sid pad n (buildSequenceTree f H))] := by
  let allB := W ++ unwrittenBlocks ops (some pad) n (2 ^ H - n)
  have htU : ValidTiling (0 + n) (2 ^ H - n) ((unwrittenBlocks ops (some pad) n (2 ^ H - n)).map Prod.fst) := by
    simpa [Nat.zero_add] using unwrittenBlocks_validTiling ops (some pad) n (2 ^ H - n) (Or.inl rfl)
  have htAll : ValidTiling 0 (2 ^ H) (allB.map Prod.fst) := by
    have h1 := ValidTiling.append hW htU
    rw [show n + (2 ^ H - n) = 2 ^ H by omega] at h1
    simpa [allB, List.map_append] using h1
  rcases validTiling_exists_eval ops.hashNode H 0 hH (Nat.dvd_zero _) allB htAll with ⟨r, hev, hfb⟩
  change feedBlocks ops.hashNode [] (allB.map fun bh => (bh.1.h, bh.2)) = _
  rw [hfb]
  have hroot := tilingEval_eq_padTree ops sid pad n (2 ^ H) f hev (Nat.dvd_zero _) (by omega)
    (by
      intro b x hm
      rcases List.mem_append.mp hm with hw | hu
      · rw [hWx b x hw]
        have hbnd := hW.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hw)
        exact (padTreeHash_written ops sid pad n _ (by dsimp [Peak.endExcl, Peak.size] at hbnd; omega)).symm
      · simp only [unwrittenBlocks, List.mem_map, Prod.mk.injEq] at hu
        rcases hu with ⟨b', hb', rfl, rfl⟩
        have hbnd := (cover_validTiling n (2 ^ H - n)).mem_bounds hb'
        exact (padTreeHash_of_le ops sid pad n _ hbnd.2.1).symm)
    (by
      intro b x hm hnb big hbig_al hbig_lo hbig_hi hsub
      rcases List.mem_append.mp hm with hw | hu
      · have hbnd := hW.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hw)
        have := b.size_pos
        dsimp [Peak.endExcl] at hbnd; omega
      · simp only [unwrittenBlocks, List.mem_map, Prod.mk.injEq] at hu
        rcases hu with ⟨b', hb', rfl, rfl⟩
        exact cover_block_maximal n (2 ^ H - n) hb' big hbig_al hbig_lo (by omega) hsub)
  rw [hroot]
  rfl

/-- Exact §5 Stateless Verification of a `PeakProof` under `domain`, returning `(root, revealed)`. -/
def verifyProofDetail {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) :
    Option (Hash × List (Nat × DigestRef × Seed)) :=
  if !headerChecksOk ops proof then none
  else
    match wideCoverForProof proof with
    | none => none
    | some (wideCover, initSeeds) =>
      let n := 2 ^ proof.height - proof.unwritten
      let runs := expandRuns proof.firstHidden proof.runLengths
      match parseRuns ops proof.seqId resolve wideCover 0 runs initSeeds proof.hashes proof.entries with
      | none => none
      | some parsed =>
        if !parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty then
          none
        else
          let allBlocks := parsed.blocks ++ unwrittenBlocks ops proof.pad n proof.unwritten
          let finalStack := feedBlocks ops.hashNode []
            (allBlocks.map fun bh => (bh.1.h, bh.2))
          match finalStack with
          | [(topH, root)] =>
            if topH == proof.height &&
               ops.verify proof.author
                 (ops.hashSign domain root proof.seqId proof.height)
                 proof.signature then
              some (root, parsed.revealed)
            else none
          | _ => none

/-- Boolean §5 stateless verifier under `domain`. -/
def verifyProof {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) : Bool :=
  (verifyProofDetail ops domain proof resolve).isSome

/-! ### Core Lemmas on `parseRuns` -/

theorem parseRuns_validTiling {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (res : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops sid resolve wideCover pos runs seeds hashes entries = some res) :
    ValidTiling pos (runs.foldr (fun rc acc => rc.2 + acc) 0) (res.blocks.map Prod.fst) ∧
      ∀ idx r salt, (idx, r, salt) ∈ res.revealed →
        (⟨0, idx⟩, ops.hashLeaf (resolve r) salt sid) ∈ res.blocks := by
  induction runs generalizing pos seeds hashes entries res with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with hres
    subst hres
    exact ⟨ValidTiling.nil pos, by intro _ _ _ hm; cases hm⟩
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp
      · cases hp
      · next hlen_ok =>
        cases hrec : parseRuns ops sid resolve wideCover (pos + c) rest seeds
            (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec, Option.some.injEq] at hp
          subst hp
          rcases ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec with
            ⟨htTail, hrevTail⟩
          have htakeLen : (hashes.take (cover pos c).length).length = (cover pos c).length := by
            rw [List.length_take]; omega
          have hmapZip : ((cover pos c).zip (hashes.take (cover pos c).length)).map Prod.fst =
              cover pos c := by
            apply List.map_fst_zip; omega
          refine ⟨?_, ?_⟩
          · dsimp only [List.foldr]
            rw [List.map_append, hmapZip]
            exact ValidTiling.append (cover_validTiling pos c) htTail
          · intro idx r salt hm
            exact List.mem_append_right _ (hrevTail idx r salt hm)
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bsPair =>
        rcases bsPair with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp
        · cases hp
        · next hlenE =>
          cases hrec : parseRuns ops sid resolve wideCover (pos + c) rest remSeeds hashes
              (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec, Option.some.injEq] at hp
            subst hp
            rcases ih (pos + c) remSeeds hashes (entries.drop c) tail hrec with ⟨htTail, hrevTail⟩
            have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight sid wideCover
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsaltsLen : (expandBlockSeeds ops.ggmLeft ops.ggmRight sid
                ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight sid pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hbLen
            have hcurELen : (entries.take c).length = c := by rw [List.length_take]; omega
            have hpairsLen : ((entries.take c).zip
                (expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds))).length = c := by
              rw [List.length_zip, hcurELen, hsaltsLen, Nat.min_self]
            refine ⟨?_, ?_⟩
            · dsimp only [List.foldr]
              rw [List.map_append]
              have hcurTiling := unitBlocks_validTiling pos
                (((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds))).map
                  (fun rs => ops.hashLeaf (resolve rs.1) rs.2 sid))
              rw [List.length_map, hpairsLen] at hcurTiling
              exact ValidTiling.append hcurTiling htTail
            · intro idx r salt hm
              rw [List.mem_append] at hm
              rcases hm with hcur | htail_m
              · rw [List.mem_map] at hcur
                rcases hcur with ⟨⟨b, rs⟩, hmem_ub, heq⟩
                rw [unitBlocks_mem_iff] at hmem_ub
                rcases hmem_ub with ⟨i, hi, rfl, hrs⟩
                simp only [Prod.mk.injEq] at heq
                rcases heq with ⟨rfl, rfl, rfl⟩
                apply List.mem_append_left
                rw [unitBlocks_mem_iff]
                refine ⟨i, by rw [List.length_map]; exact hi, rfl, ?_⟩
                simp only [List.getElem_map, ← hrs]
              · exact List.mem_append_right _ (hrevTail idx r salt htail_m)

theorem parseRuns_revealed_entries {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (res : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops sid resolve wideCover pos runs seeds hashes entries = some res)
    (hempty : res.remEntries = []) :
    res.revealed.map (fun t => t.2.1) = entries := by
  induction runs generalizing pos seeds hashes entries res with
  | nil =>
    dsimp [parseRuns] at hp; injection hp with hres; subst hres; exact hempty.symm
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp
      · cases hp
      · cases hrec : parseRuns ops sid resolve wideCover (pos + c) rest seeds
            (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec, Option.some.injEq] at hp; subst hp
          exact ih (pos + c) seeds _ entries tail hrec hempty
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bsPair =>
        rcases bsPair with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp
        · cases hp
        · next hlenE =>
          cases hrec : parseRuns ops sid resolve wideCover (pos + c) rest remSeeds hashes
              (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec, Option.some.injEq] at hp; subst hp
            have htail_eq := ih (pos + c) remSeeds hashes (entries.drop c) tail hrec hempty
            have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight sid wideCover
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsaltsLen : (expandBlockSeeds ops.ggmLeft ops.ggmRight sid
                ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight sid pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hbLen
            have hcurELen : (entries.take c).length = c := by rw [List.length_take]; omega
            have hcur_map :
                ((unitBlocks pos ((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds)))).map
                  (fun x => (x.1.p, x.2.1, x.2.2))).map (fun t => t.2.1) = entries.take c := by
              rw [List.map_map]
              have hunit_snd : ∀ (p0 : Nat) (xs : List (DigestRef × Seed)),
                  (unitBlocks p0 xs).map (fun x => x.2.1) = xs.map Prod.fst := by
                intro p0 xs
                induction xs generalizing p0 with
                | nil => rfl
                | cons _ tl ihu => simp [unitBlocks, ihu (p0 + 1)]
              have hcomp : ((fun t : Nat × DigestRef × Seed => t.2.1) ∘
                  fun x : Peak × DigestRef × Seed => (x.1.p, x.2.1, x.2.2)) =
                  (fun x : Peak × DigestRef × Seed => x.2.1) := rfl
              rw [hcomp, hunit_snd]
              exact List.map_fst_zip (by omega)
            rw [List.map_append, hcur_map, htail_eq, List.take_append_drop]

/-! ### Collision-Resistant + EUF-CMA Soundness (§9.1) -/

/-- Collision-resistance assumptions on `ops` (explicit premises, zero global axioms). -/
structure CollisionResistant {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) : Prop where
  node_inj : ∀ l₁ r₁ l₂ r₂, ops.hashNode l₁ r₁ = ops.hashNode l₂ r₂ → l₁ = l₂ ∧ r₁ = r₂
  leaf_inj : ∀ sid d₁ s₁ d₂ s₂, ops.hashLeaf d₁ s₁ sid = ops.hashLeaf d₂ s₂ sid → d₁ = d₂ ∧ s₁ = s₂
  leaf_ne_unwritten : ∀ d s sid pad h p, ops.hashLeaf d s sid ≠ ops.hashUnwritten pad h p
  node_ne_unwritten : ∀ l r pad h p, ops.hashNode l r ≠ ops.hashUnwritten pad h p
  /-- Injectivity of the signed-message hash, for heights that fit the message's one-octet
      height field (design/spec.md `BE1`); `h` and `h + 256` encode identically, so
      injectivity over all naturals would not hold even for an ideal hash. -/
  sign_inj : ∀ dom₁ r₁ s₁ h₁ dom₂ r₂ s₂ h₂, h₁ < 256 → h₂ < 256 →
    ops.hashSign dom₁ r₁ s₁ h₁ = ops.hashSign dom₂ r₂ s₂ h₂ →
      dom₁ = dom₂ ∧ r₁ = r₂ ∧ s₁ = s₂ ∧ h₁ = h₂

/-- Record of a tree honestly signed by `author` in `domain`. -/
structure SignedTree (Domain Digest Hash Seed SeqId PubKey : Type) where
  domain : Domain
  author : PubKey
  seqId  : SeqId
  n      : Nat
  height : Nat
  pad    : Seed
  tree   : DyadicTree (Digest × Seed) height 0
  hn_le  : n ≤ 2 ^ height
  /-- The height fits the signed message's one-octet height field (design/spec.md `BE1`).
      This is a well-formedness condition of the message encoding, not an assumption about
      honest writers: the signed message has exactly one octet for the height, so a signed
      message with a larger height does not exist. A signer that signs a tree whose height
      byte is in 64..255 is still covered: the verifier rejects heights ≥ 64, and
      `CollisionResistant.sign_inj` separates that message from every message a verifier
      computes. -/
  height_lt_256 : height < 256

/-- EUF-CMA unforgeability of signatures relative to `signedTrees`. -/
def EufCma {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (signedTrees : List (SignedTree Domain Digest Hash Seed SeqId PubKey)) : Prop :=
  ∀ pk msg sig,
    ops.validPub pk = true →
    ops.verify pk msg sig = true →
    ∃ st ∈ signedTrees,
      st.author = pk ∧
      msg = ops.hashSign st.domain (padTreeHash ops st.seqId st.pad st.n st.tree)
              st.seqId st.height

/-- **§9.1 Verification Soundness, Block Form:** `verifyProof_sound`, plus: every block
    `(b, x)` that `parseRuns` feeds to the Merkle fold (revealed leaves **and** hidden hashes)
    carries the honest `padTreeHash` of a subtree of the signed tree at `b`. -/
theorem verifyProof_sound_blocks
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hcr : CollisionResistant ops)
    (signedTrees : List (SignedTree Domain Digest Hash Seed SeqId PubKey))
    (heuf : EufCma ops signedTrees)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hver : verifyProofDetail ops domain proof resolve = some (root, revealed)) :
    ∃ st ∈ signedTrees,
      st.domain = domain ∧
      st.author = proof.author ∧
      st.seqId = proof.seqId ∧
      st.height = proof.height ∧
      root = padTreeHash ops st.seqId st.pad st.n st.tree ∧
      (∀ idx r salt, (idx, r, salt) ∈ revealed →
        idx < st.n ∧ (idx, (resolve r, salt)) ∈ treeLeaves st.tree) ∧
      ∀ wc init parsed, wideCoverForProof proof = some (wc, init) →
        parseRuns ops proof.seqId resolve wc 0 (expandRuns proof.firstHidden proof.runLengths) init
          proof.hashes proof.entries = some parsed →
        ∀ b x, (b, x) ∈ parsed.blocks →
          ∃ t' : DyadicTree (Digest × Seed) b.h b.p,
            x = padTreeHash ops st.seqId st.pad st.n t' ∧ ∀ e ∈ treeLeaves t', e ∈ treeLeaves st.tree := by
  unfold verifyProofDetail at hver
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr] at hver
  | true =>
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    rcases headerChecksOk_unpack ops proof hhdr with ⟨hpub, hh64, huw, _, _, hsum, _⟩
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
          cases hstk : feedBlocks ops.hashNode []
              ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                fun bh => (bh.1.h, bh.2)) with
          | nil => rw [hstk] at hver; cases hver
          | cons hd tl =>
            cases tl with
            | cons _ _ => rw [hstk] at hver; cases hver
            | nil =>
              rcases hd with ⟨topH, r⟩
              rw [hstk] at hver
              dsimp only at hver
              by_cases hcond : (topH == proof.height &&
                  ops.verify proof.author
                    (ops.hashSign domain r proof.seqId proof.height)
                    proof.signature) = true
              · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hver
                rcases hver with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨rfl, hsig⟩
                rcases heuf proof.author _ proof.signature hpub hsig with ⟨st, hst_mem, hst_auth, hmsg⟩
                rcases hcr.sign_inj _ _ _ _ _ _ _ _ (by omega) st.height_lt_256 hmsg with ⟨hdom, hroot_eq, hseq, hheq⟩
                rcases st with ⟨sdom, sauth, sseq, sn, sh, spad, stree, shn, shlt⟩
                dsimp at hdom hroot_eq hseq hheq hst_auth
                subst hdom; subst hseq; subst hheq
                refine ⟨⟨domain, sauth, proof.seqId, sn, proof.height, spad, stree, shn, shlt⟩, hst_mem, rfl, hst_auth, rfl, rfl, hroot_eq, ?_⟩
                let n := 2 ^ proof.height - proof.unwritten
                let allBlocks := parsed.blocks ++ unwrittenBlocks ops proof.pad n proof.unwritten
                rcases parseRuns_validTiling ops proof.seqId resolve wideCover 0
                    (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries
                    parsed hpr with ⟨htParsed, hrevMem⟩
                rw [sumLengths_expandRuns, hsum] at htParsed
                have htAll : ValidTiling 0 (2 ^ proof.height) (allBlocks.map Prod.fst) := by
                  have htU : ValidTiling (0 + n) proof.unwritten ((unwrittenBlocks ops proof.pad n proof.unwritten).map Prod.fst) := by
                    simpa [Nat.zero_add] using headerChecksOk_unwrittenBlocks_validTiling ops proof hhdr n
                  have htApp := ValidTiling.append htParsed htU
                  have heqSize : n + proof.unwritten = 2 ^ proof.height := by dsimp [n]; omega
                  rw [heqSize] at htApp
                  simpa [allBlocks, List.map_append] using htApp
                rcases validTiling_exists_eval ops.hashNode proof.height 0 hh64 (Nat.dvd_zero _) allBlocks htAll with
                  ⟨evalRoot, heval, hfb_eval⟩
                change feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) = [(proof.height, root)] at hstk
                rw [hstk] at hfb_eval
                injection hfb_eval with hhead_eq
                injection hhead_eq with _ hroot_match
                have heval_eq : evalRoot = padTreeHash ops proof.seqId spad sn stree := by
                  rw [← hroot_match, hroot_eq]
                have hsound := tilingEval_sound_against_padTree ops hcr.node_inj hcr.node_ne_unwritten
                  proof.seqId spad sn stree heval heval_eq
                have hblocks : ∀ wc init parsed', wideCoverForProof proof = some (wc, init) →
                    parseRuns ops proof.seqId resolve wc 0 (expandRuns proof.firstHidden proof.runLengths) init
                      proof.hashes proof.entries = some parsed' →
                    ∀ b x, (b, x) ∈ parsed'.blocks →
                      ∃ t' : DyadicTree (Digest × Seed) b.h b.p,
                        x = padTreeHash ops proof.seqId spad sn t' ∧ ∀ e ∈ treeLeaves t', e ∈ treeLeaves stree := by
                  intro wc init parsed' hwc' hpr' b x hbx
                  rw [hwc] at hwc'
                  simp only [Option.some.injEq, Prod.mk.injEq] at hwc'
                  rcases hwc' with ⟨rfl, rfl⟩
                  rw [hpr] at hpr'
                  simp only [Option.some.injEq] at hpr'
                  subst hpr'
                  exact tilingEval_blocks_sound_against_padTree ops hcr.node_inj hcr.node_ne_unwritten
                    proof.seqId spad sn stree heval heval_eq b x (List.mem_append_left _ hbx)
                refine ⟨?_, fun wc init parsed' hwc' => hblocks wc init parsed' (hwc.trans hwc')⟩
                intro idx ref salt hrm
                have hblkMem : (⟨0, idx⟩, ops.hashLeaf (resolve ref) salt proof.seqId) ∈ allBlocks :=
                  List.mem_append_left _ (hrevMem idx ref salt hrm)
                rcases hsound idx (ops.hashLeaf (resolve ref) salt proof.seqId) hblkMem with
                  ⟨⟨d₀, s₀⟩, hleaf_in, ⟨hlt_n, hsub_hash⟩ | hpad_hash⟩
                · dsimp [hashTreeLeaf] at hsub_hash
                  rcases hcr.leaf_inj proof.seqId (resolve ref) salt d₀ s₀ hsub_hash with ⟨rfl, rfl⟩
                  exact ⟨hlt_n, hleaf_in⟩
                · exact absurd hpad_hash (hcr.leaf_ne_unwritten _ _ _ _ _ _)
              · simp [hcond] at hver

/-- **§9.1 Verification Soundness Theorem:**
    Every accepted `PeakProof` under `domain` authenticates only leaves genuinely present in
    an honestly signed tree for `(domain, author, seqId, height)` with `idx < st.n`. -/
theorem verifyProof_sound
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hcr : CollisionResistant ops)
    (signedTrees : List (SignedTree Domain Digest Hash Seed SeqId PubKey))
    (heuf : EufCma ops signedTrees)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hver : verifyProofDetail ops domain proof resolve = some (root, revealed)) :
    ∃ st ∈ signedTrees,
      st.domain = domain ∧
      st.author = proof.author ∧
      st.seqId = proof.seqId ∧
      st.height = proof.height ∧
      root = padTreeHash ops st.seqId st.pad st.n st.tree ∧
      ∀ idx r salt, (idx, r, salt) ∈ revealed →
        idx < st.n ∧ (idx, (resolve r, salt)) ∈ treeLeaves st.tree := by
  rcases verifyProof_sound_blocks ops hcr signedTrees heuf domain proof resolve root revealed hver with
    ⟨st, hmem, hdom, hauth, hseq, hh, hroot, hleaves, _⟩
  exact ⟨st, hmem, hdom, hauth, hseq, hh, hroot, hleaves⟩

/-! ### Completeness of Canonical Full-Tree Proofs (for ANY `n`) (§4.2) -/

/-- Construct a canonical 0-hash full-tree proof for ANY `n` (`1 ≤ n ≤ 2^63`)! -/
def mkFullTreeProof {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (author : PubKey) (seqId : SeqId) (n : Nat)
    (prefixSeeds : List Seed) (pad : Option Seed) (entries : List DigestRef) (sig : Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig :=
  let h := treeHeight n
  { author      := author
    seqId       := seqId
    height      := h
    unwritten   := 2 ^ h - n
    pad         := pad
    firstHidden := false
    runLengths  := [n]
    seedMode    := .prefix
    seeds       := prefixSeeds
    hashes      := []
    entries     := entries
    signature   := sig }

/-- Helper: folding unit leaf hashes `[0, n)` + blinded padding tail `[n, 2^H)` via `feedBlocks`
    reproduces `padTreeHash (buildSequenceTree leafFn H)`. -/
theorem unitBlocks_match_sequenceTree {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (sid : SeqId) (pad : Seed) (leafFn : Nat → Digest × Seed) (n H : Nat) (hle : n ≤ 2 ^ H) (hH : H < 64)
    (leaves : List (Digest × Seed))
    (hlen : leaves.length = n)
    (hget : ∀ i (hi : i < n), leaves[i]'(by omega) = leafFn i) :
    let leafBlocks := unitBlocks 0 (leaves.map fun ds => ops.hashLeaf ds.1 ds.2 sid)
    let allBlocks := leafBlocks ++ unwrittenBlocks ops (some pad) n (2 ^ H - n)
    feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) =
      [(H, padTreeHash ops sid pad n (buildSequenceTree leafFn H))] := by
  intro leafBlocks allBlocks
  have htLeaf : ValidTiling 0 n (leafBlocks.map Prod.fst) := by
    have := unitBlocks_validTiling 0 (leaves.map fun ds => ops.hashLeaf ds.1 ds.2 sid)
    simpa [leafBlocks, List.length_map, hlen] using this
  refine feedBlocks_honest_root ops sid pad leafFn n H hle hH leafBlocks htLeaf ?_
  intro b x hmem
  rw [unitBlocks_mem_iff] at hmem
  rcases hmem with ⟨i, hi, rfl, hx⟩
  rw [List.length_map, hlen] at hi
  simp only [List.getElem_map] at hx
  rw [hget i hi] at hx
  simp only [Nat.zero_add, buildTree, treeHash, hashTreeLeaf]
  exact hx

/-- **Full-Tree Proof Completeness (for ANY `1 ≤ n ≤ 2^63`):**
    A single 0-hash `SeedMode.prefix` proof with `prefixSeeds = (peaks n).map (deriveSubseed 64 0 rootSeed)`
    verifies statelessly and authenticates every leaf in `[0, n)`! -/
theorem fullTree_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hlaw : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey) (rootSeed : Seed)
    (commits : List Digest) (hne : commits ≠ []) (hmax : commits.length ≤ 2 ^ 63) :
    let n := commits.length
    let h := treeHeight n
    let seqId := ops.hashSeq rootSeed
    let d0 : Digest := commits.head hne
    let leafFn : Nat → Digest × Seed := fun i =>
      (commits.getD i d0, deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed 0 i)
    let pad := ops.hashPad rootSeed n
    let root := padTreeHash ops seqId pad n (buildSequenceTree leafFn h)
    let sig := ops.sign sk (ops.hashSign domain root seqId h)
    let prefixSeeds := (peaks n).map (fun b => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed b.h b.p)
    let proof := mkFullTreeProof (ops.pubOf sk) seqId n prefixSeeds (mkPad (2 ^ h - n) pad) commits sig
    verifyProofDetail ops domain proof id =
      some (root, (unitBlocks 0 (commits.zip ((List.range n).map
        (fun i => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed 0 i)))).map
        (fun x => (x.1.p, x.2.1, x.2.2))) := by
  intro n h seqId d0 leafFn pad root sig prefixSeeds proof
  have hn1 : 1 ≤ n := by cases commits with | nil => contradiction | cons _ _ => simp [n]
  have hh64 : h < 64 := treeHeight_lt_64 n hn1 hmax
  have hnle : n ≤ 2 ^ h := treeHeight_le_pow2 n hn1
  have huw : 2 ^ h - n < 2 ^ h := by omega
  have hhdr : headerChecksOk ops proof = true := by
    have hsub : 2 ^ treeHeight n - (2 ^ treeHeight n - n) = n := by dsimp [h] at hnle; omega
    have hh64' : treeHeight n < 64 := hh64
    have huw' : 2 ^ treeHeight n - n < 2 ^ treeHeight n := huw
    have hne_bool : commits.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    unfold headerChecksOk
    dsimp only [proof, mkFullTreeProof, sumLengths]
    simp [hlaw.valid_pubOf, hh64', huw', hn1, hne_bool, hsub, mkPad_isSome, h]
  have hwc : wideCoverForProof proof = some (some ((peaks n).zip prefixSeeds), []) := by
    unfold wideCoverForProof
    have hsub : 2 ^ h - (2 ^ h - n) = n := by omega
    dsimp only [proof, mkFullTreeProof]
    rw [hsub]
    simp [prefixSeeds, List.length_map]
  have hcov_root : ∀ anc sAnc, (anc, sAnc) ∈ (peaks n).zip prefixSeeds →
      anc.Aligned ∧ anc.endExcl ≤ 2 ^ 64 ∧
      sAnc = deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed anc.h anc.p := by
    intro anc sAnc hm
    have hlen_ps : prefixSeeds.length = (peaks n).length := List.length_map ..
    rcases List.mem_iff_getElem.mp hm with ⟨i, hi, heq⟩
    rw [List.length_zip, hlen_ps, Nat.min_self] at hi
    rw [List.getElem_zip] at heq
    have hanc_eq : anc = (peaks n)[i] := congrArg Prod.fst heq.symm
    have hs_eq : sAnc = prefixSeeds[i]'(by omega) := congrArg Prod.snd heq.symm
    have hmem_pk : anc ∈ peaks n := hanc_eq ▸ List.getElem_mem hi
    have hvt := cover_validTiling 0 n
    have hbnd := ValidTiling.mem_bounds hvt hmem_pk
    refine ⟨validTiling_mem_aligned hvt hmem_pk, ?_, ?_⟩
    · have : 2 ^ 63 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [Peak.endExcl] at hbnd ⊢; omega
    · rw [hs_eq]; simp [prefixSeeds, hanc_eq]
  have hmapM : mapOption (deriveFromCover ops.ggmLeft ops.ggmRight seqId ((peaks n).zip prefixSeeds)) (cover 0 n) =
      some prefixSeeds := by
    have hlen_ps : prefixSeeds.length = (peaks n).length := List.length_map ..
    have hgo : ∀ bs, (∀ b ∈ bs, b ∈ peaks n) →
        mapOption (deriveFromCover ops.ggmLeft ops.ggmRight seqId ((peaks n).zip prefixSeeds)) bs =
        some (bs.map (fun b => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed b.h b.p)) := by
      intro bs hbs
      induction bs with
      | nil => rfl
      | cons b rest ih =>
        have hb := hbs b (List.mem_cons_self ..)
        rcases List.mem_iff_getElem.mp hb with ⟨i, hi, hbi⟩
        have hzip_mem : (b, prefixSeeds[i]'(by omega)) ∈ (peaks n).zip prefixSeeds := by
          rw [List.mem_iff_getElem]
          refine ⟨i, by rw [List.length_zip, hlen_ps, Nat.min_self]; exact hi, ?_⟩
          rw [List.getElem_zip, hbi]
        have hd := deriveFromCover_eq_root ops.ggmLeft ops.ggmRight seqId
          ((peaks n).zip prefixSeeds) rootSeed b hcov_root
          ⟨b, prefixSeeds[i]'(by omega), hzip_mem, Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
        simp only [mapOption, hd, ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)), List.map_cons]
    exact hgo (peaks n) (fun _ hx => hx)
  have hsalts_eq : expandBlockSeeds ops.ggmLeft ops.ggmRight seqId ((peaks n).zip prefixSeeds) =
      (List.range n).map (fun i => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed 0 i) := by
    apply List.ext_getElem
    · rw [expandBlockSeeds_length ops.ggmLeft ops.ggmRight seqId 0 n (peaks n) prefixSeeds
            (cover_validTiling 0 n) (List.length_map ..), List.length_map, List.length_range]
    · intro i hi₁ hi₂
      rw [List.length_map, List.length_range] at hi₂
      rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight seqId 0 n (peaks n) prefixSeeds
          (cover_validTiling 0 n) (List.length_map ..) i hi₂ with ⟨b, s, hmem_z, hcont, hget⟩
      rw [hget]
      rcases hcov_root b s hmem_z with ⟨hbal, hbend, hs_eq⟩
      rw [hs_eq]
      simp only [Nat.zero_add, List.getElem_map, List.getElem_range]
      have hroot_sub : b.SubsetOf ⟨64, 0⟩ := by
        dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbend ⊢; omega
      have hb_le64 : b.h ≤ 64 := by
        have hle2 : 2 ^ b.h ≤ 2 ^ 64 := by dsimp [Peak.endExcl, Peak.size] at hbend; omega
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle2
      have hleaf_sub : (Peak.mk 0 i).SubsetOf b := by
        dsimp [Peak.ContainsIndex, Peak.SubsetOf, Peak.endExcl, Peak.size] at hcont ⊢; omega
      exact deriveSubseed_trans ops.ggmLeft ops.ggmRight seqId ⟨64, 0⟩ b ⟨0, i⟩ rootSeed
        (Nat.dvd_zero _) hbal (Nat.zero_le _) hb_le64 hleaf_sub hroot_sub
  unfold verifyProofDetail
  simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwc]
  have hsub : 2 ^ h - (2 ^ h - n) = n := by omega
  have hnotlt : ¬ (commits.length < n) := by omega
  have hpr : parseRuns ops proof.seqId id (some ((peaks n).zip prefixSeeds)) 0
      (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries =
      some ⟨unitBlocks 0 ((commits.zip ((List.range n).map
              (fun i => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed 0 i))).map
              fun rs => ops.hashLeaf rs.1 rs.2 seqId),
            (unitBlocks 0 (commits.zip ((List.range n).map
              (fun i => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed 0 i)))).map
              fun x => (x.1.p, x.2.1, x.2.2),
            (peaks n).zip prefixSeeds,
            [], [], []⟩ := by
    dsimp only [proof, mkFullTreeProof, expandRuns, parseRuns, obtainBlockSeeds]
    rw [hmapM]
    have htake : commits.take n = commits := List.take_length
    have hdrop : commits.drop n = [] := List.drop_length
    simp only [hnotlt, ↓reduceIte, htake, hdrop, List.append_nil, id]
    have hsalts_cover : expandBlockSeeds ops.ggmLeft ops.ggmRight seqId ((cover 0 n).zip prefixSeeds) =
        (List.range n).map (fun i => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed 0 i) :=
      hsalts_eq
    rw [hsalts_cover]
    rfl
  rw [hpr]
  dsimp only [proof, mkFullTreeProof]
  rw [hsub]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hfb := unitBlocks_match_sequenceTree ops seqId pad leafFn n h hnle hh64
    (commits.zip ((List.range n).map
      (fun i => deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed 0 i)))
    (by rw [List.length_zip, List.length_map, List.length_range, Nat.min_self])
    (by
      intro i hi
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range, leafFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some])
  dsimp only [h] at hfb
  rw [unwrittenBlocks_mkPad, hfb]
  simp [hlaw.verify_sign, sig, root, h]

/-- Construct a canonical loose-form proof (`SeedMode.looseStep`, `hashes = cover(0, k)`,
    `seeds = [seed(stepBlock(k + 1))]`) for leaf `k` (`n = k + 1 ≤ 2^63`) (§4.2). -/
def mkLooseTreeProof {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (author : PubKey) (seqId : SeqId) (k : Nat)
    (stepSeed : Seed) (pad : Seed) (leftHashes : List Hash) (entry : DigestRef) (sig : Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig :=
  let n := k + 1
  let h := treeHeight n
  { author      := author
    seqId       := seqId
    height      := h
    unwritten   := 2 ^ h - n
    pad         := mkPad (2 ^ h - n) pad
    firstHidden := k != 0
    runLengths  := if k == 0 then [1] else [k, 1]
    seedMode    := .looseStep
    seeds       := [stepSeed]
    hashes      := leftHashes
    entries     := [entry]
    signature   := sig }

/-- Convert a canonical loose-form proof to its §7.2 `SeedMode.revealed` fallback proof
    (`seeds = [salt[k]]`, keeping `hashes`, `unwritten`, and `pad` unchanged). -/
def convertLooseToFallback {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig :=
  let n := 2 ^ proof.height - proof.unwritten
  let sb := stepBlock n
  match proof.seeds with
  | [sStep] =>
    let saltK := deriveSubseed ggmLeft ggmRight proof.seqId sb.h sb.p sStep 0 (n - 1)
    { proof with seedMode := .revealed, seeds := [saltK] }
  | _ => { proof with seedMode := .revealed }

/-- **§4.2 Loose-Proof Completeness:**
    For any `k < 2^63` (`n = k + 1`), `mkLooseTreeProof` with `leftHashes = (peaks k).map (treeHash ...)`
    and `stepSeed = deriveSubseed 64 0 rootSeed (stepBlock n)` passes `verifyProofDetail`! -/
theorem looseTree_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hlaw : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey) (rootSeed : Seed)
    (leafFn : Nat → Digest × Seed)
    (k : Nat) (hmax : k + 1 ≤ 2 ^ 63)
    (hsalt_k : (leafFn k).2 = deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq rootSeed) 64 0 rootSeed 0 k) :
    let n := k + 1
    let h := treeHeight n
    let seqId := ops.hashSeq rootSeed
    let pad := ops.hashPad rootSeed n
    let root := padTreeHash ops seqId pad n (buildSequenceTree leafFn h)
    let sig := ops.sign sk (ops.hashSign domain root seqId h)
    let leftHashes := (peaks k).map (fun b =>
      treeHash (hashTreeLeaf ops seqId) ops.hashNode (buildTree leafFn b.h b.p))
    let sb := stepBlock n
    let stepSeed := deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 rootSeed sb.h sb.p
    let proof := mkLooseTreeProof (ops.pubOf sk) seqId k stepSeed pad leftHashes (leafFn k).1 sig
    verifyProofDetail ops domain proof id =
      some (root, [(k, (leafFn k).1, (leafFn k).2)]) := by
  intro n h seqId pad root sig leftHashes sb stepSeed proof
  have hn1 : 1 ≤ n := by omega
  have hh64 : h < 64 := treeHeight_lt_64 n hn1 hmax
  have hnle : n ≤ 2 ^ h := treeHeight_le_pow2 n hn1
  have huw : 2 ^ h - n < 2 ^ h := by omega
  have hsub : 2 ^ h - (2 ^ h - n) = n := by omega
  have hsb_al : sb.Aligned := stepBlock_aligned n hn1
  have hsb_end : sb.endExcl = n := stepBlock_endExcl n hn1
  have hsb_sub64 : sb.SubsetOf ⟨64, 0⟩ := by
    have : 2 ^ 63 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsb_end ⊢; omega
  have hsb_le64 : sb.h ≤ 64 := by
    have : 2 ^ sb.h ≤ 2 ^ 64 := by
      have : 2 ^ 63 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp [Peak.endExcl, Peak.size] at hsb_end; omega
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp this
  have hleaf_sub_sb : (Peak.mk 0 k).SubsetOf sb := by
    have := stepBlock_contains_last n hn1
    simpa [n] using this
  have hder_k : deriveFromCover ops.ggmLeft ops.ggmRight seqId [(sb, stepSeed)] ⟨0, k⟩ = some (leafFn k).2 := by
    have h1 := deriveFromCover_some_of_mem ops.ggmLeft ops.ggmRight seqId [(sb, stepSeed)] ⟨0, k⟩ sb stepSeed
      (List.mem_cons_self ..) (Nat.zero_le _) hleaf_sub_sb
    rcases h1 with ⟨anc', sAnc', hmem', _, _, heq⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl⟩
    rw [heq, hsalt_k]
    dsimp only [stepSeed]
    rw [deriveSubseed_trans ops.ggmLeft ops.ggmRight seqId ⟨64, 0⟩ sb ⟨0, k⟩ rootSeed
        (Nat.dvd_zero _) hsb_al (Nat.zero_le _) hsb_le64 hleaf_sub_sb hsb_sub64]
  have hcov_k1 : cover k 1 = [⟨0, k⟩] := cover_aligned_block ⟨0, k⟩ (Nat.one_dvd _)
  -- Helper: feeding `((peaks k).zip leftHashes) ++ [(⟨0, k⟩, hashLeaf d_k s_k)] ++ unwrittenBlocks`
  -- produces `[(h, root)]`!
  have hfb_loose :
      let allB := (peaks k).zip leftHashes ++ [(⟨0, k⟩, ops.hashLeaf (leafFn k).1 (leafFn k).2 seqId)] ++
                  unwrittenBlocks ops (some pad) n (2 ^ h - n)
      feedBlocks ops.hashNode [] (allB.map fun bh => (bh.1.h, bh.2)) = [(h, root)] := by
    intro allB
    have hmapL : ((peaks k).zip leftHashes).map Prod.fst = peaks k :=
      List.map_fst_zip (by simp [leftHashes])
    have htL : ValidTiling 0 k (((peaks k).zip leftHashes).map Prod.fst) := by
      rw [hmapL]; exact cover_validTiling 0 k
    have htK : ValidTiling (0 + k) 1 ([Peak.mk 0 k]) := by
      simpa [Nat.zero_add, hcov_k1] using cover_validTiling k 1
    have htLK : ValidTiling 0 n ((((peaks k).zip leftHashes) ++ [(Peak.mk 0 k, ops.hashLeaf (leafFn k).1 (leafFn k).2 seqId)]).map Prod.fst) := by
      simpa [List.map_append, n] using ValidTiling.append htL htK
    refine feedBlocks_honest_root ops seqId pad leafFn n h hnle hh64 _ htLK ?_
    intro b x hm
    rw [List.mem_append] at hm
    rcases hm with hL | hK
    · rcases List.mem_iff_getElem.mp hL with ⟨i, hi, heq⟩
      have hlen_l : leftHashes.length = (peaks k).length := List.length_map ..
      rw [List.length_zip, hlen_l, Nat.min_self] at hi
      rw [List.getElem_zip] at heq
      have hb_eq : b = (peaks k)[i] := congrArg Prod.fst heq.symm
      have hx_eq : x = leftHashes[i]'(by omega) := congrArg Prod.snd heq.symm
      rw [hx_eq, hb_eq]; simp [leftHashes]
    · simp only [List.mem_singleton, Prod.mk.injEq] at hK
      rcases hK with ⟨rfl, rfl⟩
      simp [buildTree, treeHash, hashTreeLeaf]
  cases k with
  | zero =>
    have hh_eq : treeHeight 1 = 0 := by unfold treeHeight; simp
    have hhdr : headerChecksOk ops proof = true := by
      simp [headerChecksOk, proof, mkLooseTreeProof, sumLengths, n, hh_eq, hlaw.valid_pubOf,
        mkPad_isSome]
    have hwc : wideCoverForProof proof = some (some [(sb, stepSeed)], []) := by
      unfold wideCoverForProof; dsimp only [proof, mkLooseTreeProof]
      simp only [Nat.zero_add, hh_eq]
      simp [sb, n, leftHashes, peaks, cover]
    have hpr0 : parseRuns ops proof.seqId id (some [(sb, stepSeed)]) 0
        (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries =
        some ⟨[(Peak.mk 0 0, ops.hashLeaf (leafFn 0).1 (leafFn 0).2 seqId)],
              [(0, (leafFn 0).1, (leafFn 0).2)],
              [(Peak.mk 0 0, (leafFn 0).2)], [], [], []⟩ := by
      have hleft0 : leftHashes = [] := by simp [leftHashes, peaks, cover]
      dsimp only [proof, mkLooseTreeProof]
      rw [hleft0]
      simp only [beq_self_eq_true, bne_self_eq_false, ↓reduceIte, expandRuns, parseRuns,
        obtainBlockSeeds, show cover 0 1 = [Peak.mk 0 0] from hcov_k1, mapOption, hder_k,
        List.length_singleton, Nat.lt_irrefl, List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.zip_nil_right,
        expandBlockSeeds, streamBlockSalts, List.append_nil, unitBlocks, List.map_cons,
        List.map_nil, id]
    unfold verifyProofDetail
    rw [hhdr, hwc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hpr0]
    dsimp only [proof, mkLooseTreeProof]
    simp only [Nat.zero_add, List.isEmpty_nil, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    have hfb0 : feedBlocks ops.hashNode []
        (([(Peak.mk 0 0, ops.hashLeaf (leafFn 0).1 (leafFn 0).2 seqId)] ++ unwrittenBlocks ops (mkPad (2 ^ treeHeight 1 - 1) pad) (2 ^ treeHeight 1 - (2 ^ treeHeight 1 - 1)) (2 ^ treeHeight 1 - 1)).map
          fun bh => (bh.1.h, bh.2)) = [(treeHeight 1, root)] := by
      rw [unwrittenBlocks_mkPad]
      have h1 := hfb_loose
      have hleft0 : leftHashes = [] := by simp [leftHashes, peaks, cover]
      have hp0 : peaks 0 = [] := by simp [peaks, cover]
      have hsub1 : 2 ^ treeHeight 1 - (2 ^ treeHeight 1 - 1) = 1 := by rw [hh_eq]
      dsimp only [n, h] at h1
      simp only [Nat.zero_add] at h1
      rw [hleft0, hp0, List.zip_nil_left, List.nil_append] at h1
      rw [hsub1]
      exact h1
    rw [hfb0]
    have hsig_ok : ops.verify (ops.pubOf sk) (ops.hashSign domain root seqId (treeHeight 1)) sig = true := by
      exact hlaw.verify_sign sk (ops.hashSign domain root seqId (treeHeight 1))
    simp only [beq_self_eq_true, hsig_ok, Bool.and_true, ↓reduceIte]
  | succ k' =>
    have hk_ne : (k' + 1 == 0) = false := by simp
    have hk_bang : (k' + 1 != 0) = true := by simp
    have hn_ne1 : (n == 1) = false := beq_false_of_ne (by omega)
    have hhdr : headerChecksOk ops proof = true := by
      unfold headerChecksOk; dsimp only [proof, mkLooseTreeProof, sumLengths]
      simp only [hk_ne, Bool.false_eq_true, ↓reduceIte, sumLengths, Nat.add_zero]
      have hsub' : 2 ^ treeHeight n - (2 ^ treeHeight n - n) = n := hsub
      have hh64' : treeHeight n < 64 := hh64
      have huw' : 2 ^ treeHeight n - n < 2 ^ treeHeight n := huw
      have hk1 : 1 ≤ k' + 1 := by omega
      have hsum_k : k' + 1 + 1 = n := rfl
      simp [hlaw.valid_pubOf, hh64', huw', hk1, hsub', hsum_k, mkPad_isSome]
    have hwc : wideCoverForProof proof = some (some [(sb, stepSeed)], []) := by
      unfold wideCoverForProof; dsimp only [proof, mkLooseTreeProof]
      rw [hsub]
      simp [hk_ne, hk_bang, hn_ne1, sb, n]
    have hpr_s : parseRuns ops proof.seqId id (some [(sb, stepSeed)]) 0
        (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries =
        some ⟨(peaks (k' + 1)).zip leftHashes ++ [(⟨0, k' + 1⟩, ops.hashLeaf (leafFn (k' + 1)).1 (leafFn (k' + 1)).2 seqId)],
              [(k' + 1, (leafFn (k' + 1)).1, (leafFn (k' + 1)).2)],
              [(⟨0, k' + 1⟩, (leafFn (k' + 1)).2)], [], [], []⟩ := by
      dsimp only [proof, mkLooseTreeProof, expandRuns]
      simp only [hk_ne, hk_bang, Bool.false_eq_true, ↓reduceIte, expandRuns, Bool.not_true]
      dsimp only [parseRuns]
      have hlenL : ¬ (leftHashes.length < (cover 0 (k' + 1)).length) := by simp [leftHashes, peaks]
      simp only [hlenL, ↓reduceIte, Nat.zero_add]
      have htakeL : leftHashes.take (cover 0 (k' + 1)).length = leftHashes := by
        have : leftHashes.length = (cover 0 (k' + 1)).length := by simp [leftHashes, peaks]
        rw [← this, List.take_length]
      have hdropL : leftHashes.drop (cover 0 (k' + 1)).length = [] := by
        have : leftHashes.length = (cover 0 (k' + 1)).length := by simp [leftHashes, peaks]
        rw [← this, List.drop_length]
      rw [htakeL, hdropL]
      dsimp only [obtainBlockSeeds]
      rw [hcov_k1]
      simp only [mapOption, hder_k, List.length_singleton, Nat.lt_irrefl, ↓reduceIte,
        List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.zip_cons_cons, List.zip_nil_right, expandBlockSeeds, streamBlockSalts,
        List.append_nil, unitBlocks, List.map_cons, List.map_nil, id]
      rfl
    unfold verifyProofDetail
    rw [hhdr, hwc]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hpr_s]
    dsimp only [proof, mkLooseTreeProof]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hsub, unwrittenBlocks_mkPad]
    dsimp only [h] at hfb_loose
    rw [hfb_loose]
    dsimp only [n]
    have hsig_ok : ops.verify (ops.pubOf sk) (ops.hashSign domain root seqId (treeHeight (k' + 1 + 1))) sig = true := by
      exact hlaw.verify_sign sk (ops.hashSign domain root seqId (treeHeight (k' + 1 + 1)))
    simp only [beq_self_eq_true, hsig_ok, Bool.and_true, ↓reduceIte]

/-- **§7.2 Fallback Preservation:**
    Converting any verified `SeedMode.looseStep` proof via `convertLooseToFallback` produces
    a valid `SeedMode.revealed` proof authenticating the exact same `(root, revealed)`! -/
theorem convertLooseToFallback_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hloose : proof.seedMode = .looseStep)
    (hver : verifyProofDetail ops domain proof resolve = some (root, revealed)) :
    let fb := convertLooseToFallback ops.ggmLeft ops.ggmRight proof
    fb.seedMode = .revealed ∧
    verifyProofDetail ops domain fb resolve = some (root, revealed) := by
  unfold verifyProofDetail at hver
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr] at hver
  | true =>
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    rcases headerChecksOk_unpack ops proof hhdr with ⟨_, _, huw, _, _, _, _⟩
    cases hwc_raw : wideCoverForProof proof with
    | none => rw [hwc_raw] at hver; cases hver
    | some wcPair =>
      rw [hwc_raw] at hver
      dsimp only at hver
      unfold wideCoverForProof at hwc_raw
      rw [hloose] at hwc_raw
      cases hseeds : proof.seeds with
      | nil => simp [hseeds] at hwc_raw
      | cons sStep restS =>
        cases restS with
        | cons _ _ => simp [hseeds] at hwc_raw
        | nil =>
          simp only [hseeds] at hwc_raw
          by_cases hcond : (proof.entries.length == 1 &&
              (if 2 ^ proof.height - proof.unwritten == 1 then
                !proof.firstHidden && proof.runLengths == [1] && proof.hashes.isEmpty
               else
                proof.firstHidden && proof.runLengths == [2 ^ proof.height - proof.unwritten - 1, 1])) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hwc_raw
            subst hwc_raw
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨hent1, hshape⟩
            let n := 2 ^ proof.height - proof.unwritten
            have hn1 : 1 ≤ n := by dsimp [n]; omega
            let sb := stepBlock n
            let saltK := deriveSubseed ops.ggmLeft ops.ggmRight proof.seqId sb.h sb.p sStep 0 (n - 1)
            let fb := convertLooseToFallback ops.ggmLeft ops.ggmRight proof
            have hfb_eq : fb = { proof with seedMode := .revealed, seeds := [saltK] } := by
              simp [fb, convertLooseToFallback, hseeds, n, sb, saltK]
            change fb.seedMode = .revealed ∧ verifyProofDetail ops domain fb resolve = some (root, revealed)
            refine ⟨by rw [hfb_eq], ?_⟩
            have hhdr_fb : headerChecksOk ops { proof with seedMode := .revealed, seeds := [saltK] } = true := hhdr
            have hwc_fb : wideCoverForProof { proof with seedMode := .revealed, seeds := [saltK] } = some (none, [saltK]) := rfl
            have hcov1 : cover (n - 1) 1 = [⟨0, n - 1⟩] := cover_aligned_block ⟨0, n - 1⟩ (Nat.one_dvd _)
            have hder_sb : deriveFromCover ops.ggmLeft ops.ggmRight proof.seqId [(sb, sStep)] ⟨0, n - 1⟩ = some saltK := by
              rcases deriveFromCover_some_of_mem ops.ggmLeft ops.ggmRight proof.seqId [(sb, sStep)] ⟨0, n - 1⟩ sb sStep
                  (List.mem_cons_self ..) (Nat.zero_le _) (stepBlock_contains_last n hn1) with
                ⟨anc', sAnc', hmem', _, _, heq⟩
              simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
              rcases hmem' with ⟨rfl, rfl⟩
              exact heq
            have hparse_eq :
                parseRuns ops proof.seqId resolve none 0 (expandRuns proof.firstHidden proof.runLengths)
                  [saltK] proof.hashes proof.entries =
                parseRuns ops proof.seqId resolve (some [(sb, sStep)]) 0 (expandRuns proof.firstHidden proof.runLengths)
                  [] proof.hashes proof.entries := by
              by_cases hn_is1 : n = 1
              · have h1 : 2 ^ proof.height - proof.unwritten = 1 := hn_is1
                simp only [h1, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hshape
                rcases hshape with ⟨⟨hfhid, hrl⟩, _⟩
                rw [hfhid, hrl]
                dsimp only [expandRuns, parseRuns, obtainBlockSeeds]
                have h0 : n - 1 = 0 := by omega
                rw [← h0, hcov1]
                simp [mapOption, hder_sb]
              · have hne1 : ¬ (2 ^ proof.height - proof.unwritten = 1) := hn_is1
                simp only [hne1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hshape
                rcases hshape with ⟨hfhid, hrl⟩
                rw [hfhid, hrl]
                dsimp only [expandRuns, Bool.not_true, parseRuns]
                split
                · rfl
                · simp only [Nat.zero_add]
                  have hobs_eq :
                      obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId none (cover (n - 1) 1) [saltK] =
                      obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId (some [(sb, sStep)]) (cover (n - 1) 1) [] := by
                    dsimp only [obtainBlockSeeds]
                    rw [hcov1]
                    simp [mapOption, hder_sb]
                  change (match parseRuns ops proof.seqId resolve none (n - 1) [(false, 1)] [saltK] _ _ with
                    | none => none
                    | some tail => some { tail with blocks := _ ++ tail.blocks }) =
                    (match parseRuns ops proof.seqId resolve (some [(sb, sStep)]) (n - 1) [(false, 1)] [] _ _ with
                    | none => none
                    | some tail => some { tail with blocks := _ ++ tail.blocks })
                  dsimp only [parseRuns]
                  rw [hobs_eq]
            rw [hfb_eq]
            unfold verifyProofDetail
            rw [hhdr_fb, hwc_fb]
            dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            dsimp only [n, sb] at hparse_eq
            rw [hparse_eq]
            exact hver
          · simp only [hcond, ↓reduceIte] at hwc_raw; cases hwc_raw

end TwinPeaks
