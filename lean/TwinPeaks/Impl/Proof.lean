/-
  Plain binary Merkle tree `PeakProof` with `UNWRITTEN` padding, `SeedMode`,
  domain-separated §5 stateless single-pass verification, completeness of full-tree
  proofs (for arbitrary `n`), loose proofs, fallback proofs, and collision-resistant +
  EUF-CMA soundness (§9.1).
-/
import TwinPeaks.Impl.GGM
import TwinPeaks.Impl.Merkle

namespace TwinPeaks

/-- Abstract cryptographic operations (§2), including `hashUnwritten` and application `Domain`
    separation on `hashSign` (binding `(domain, root, seqId, height)` without binding `n`). -/
structure CryptoOps (Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type) where
  hashLeaf      : Digest → Seed → Hash
  hashNode      : Hash → Hash → Hash
  hashUnwritten : Hash
  hashSign      : Domain → Hash → SeqId → Nat → Hash
  hashSeq       : Seed → SeqId
  ggmLeft       : Seed → Nat → Nat → Seed
  ggmRight      : Seed → Nat → Nat → Seed
  pubOf         : PrivKey → PubKey
  validPub      : PubKey → Bool
  sign          : PrivKey → Hash → Sig
  verify        : PubKey → Hash → Sig → Bool

/-- Standard correctness of `sign` / `verify` for valid keypairs. -/
structure LawfulCrypto {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) : Prop where
  valid_pubOf : ∀ sk, ops.validPub (ops.pubOf sk) = true
  verify_sign : ∀ sk msg, ops.verify (ops.pubOf sk) msg (ops.sign sk msg) = true

/-- Leaf value of a complete binary Merkle tree over `[0, 2^H)`: either a written `(digest, salt)`
    or an `unwritten` padding slot (§3.3). -/
inductive TreeLeaf (Digest Seed : Type) where
  | written (digest : Digest) (salt : Seed)
  | unwritten
  deriving DecidableEq, Repr

/-- Hash a `TreeLeaf` using `ops.hashLeaf` or `ops.hashUnwritten` (§3.3). -/
def hashTreeLeaf {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) :
    TreeLeaf Digest Seed → Hash
  | .written d s => ops.hashLeaf d s
  | .unwritten   => ops.hashUnwritten

/-- Static hash `UNWRITTEN[h]` of an aligned unwritten subtree of height `h` (§3.3). -/
def unwrittenHash {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) : Nat → Hash
  | 0     => ops.hashUnwritten
  | h + 1 => ops.hashNode (unwrittenHash ops h) (unwrittenHash ops h)

theorem treeHash_unwritten {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (h p : Nat) :
    treeHash (hashTreeLeaf ops) ops.hashNode
      (buildTree (fun _ => (TreeLeaf.unwritten : TreeLeaf Digest Seed)) h p) =
    unwrittenHash ops h := by
  induction h generalizing p with
  | zero => rfl
  | succ c ih =>
    simp only [buildTree, treeHash, unwrittenHash, ih]

/-- Build the canonical height-`H` plain Merkle tree for a written prefix (`[0, n)`)
    padded with `.unwritten` on `[n, 2^H)` (§3.3). -/
def buildSequenceTree {Digest Seed : Type}
    (leafFn : Nat → Digest × Seed) (n H : Nat) : DyadicTree (TreeLeaf Digest Seed) H 0 :=
  buildTree (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) H 0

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

/-- Logical plain-Merkle-tree `PeakProof` (§4.1). -/
structure PeakProof (PubKey SeqId Seed Hash DigestRef Sig : Type) where
  author      : PubKey
  seqId       : SeqId
  height      : Nat
  unwritten   : Nat
  firstHidden : Bool
  runLengths  : List Nat
  seedMode    : SeedMode
  seeds       : List Seed
  hashes      : List Hash
  entries     : List DigestRef
  signature   : Sig
  deriving Repr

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
def deriveFromCover {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (coverSeeds : List (Peak × Seed)) (target : Peak) : Option Seed :=
  match coverSeeds.find? (fun bs => decide (target.h ≤ bs.1.h ∧ bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) with
  | some (anc, sAnc) => some (deriveSubseed ggmLeft ggmRight anc.h anc.p sAnc target.h target.p)
  | none => none

theorem deriveFromCover_some_of_mem {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (coverSeeds : List (Peak × Seed)) (target anc : Peak) (sAnc : Seed)
    (hmem : (anc, sAnc) ∈ coverSeeds)
    (hle : target.h ≤ anc.h) (hsub : target.SubsetOf anc) :
    ∃ anc' sAnc', (anc', sAnc') ∈ coverSeeds ∧
      target.h ≤ anc'.h ∧ target.SubsetOf anc' ∧
      deriveFromCover ggmLeft ggmRight coverSeeds target =
        some (deriveSubseed ggmLeft ggmRight anc'.h anc'.p sAnc' target.h target.p) := by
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

theorem deriveFromCover_eq_root {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (coverSeeds : List (Peak × Seed)) (rootSeed : Seed) (target : Peak)
    (hroot : ∀ anc sAnc, (anc, sAnc) ∈ coverSeeds →
      anc.Aligned ∧ anc.endExcl ≤ 2 ^ 64 ∧
      sAnc = deriveSubseed ggmLeft ggmRight 64 0 rootSeed anc.h anc.p)
    (hres : ∃ anc sAnc, (anc, sAnc) ∈ coverSeeds ∧ target.h ≤ anc.h ∧ target.SubsetOf anc) :
    deriveFromCover ggmLeft ggmRight coverSeeds target =
      some (deriveSubseed ggmLeft ggmRight 64 0 rootSeed target.h target.p) := by
  rcases hres with ⟨anc, sAnc, hmem, hle, hsub⟩
  rcases deriveFromCover_some_of_mem ggmLeft ggmRight coverSeeds target anc sAnc hmem hle hsub with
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
  rw [deriveSubseed_trans ggmLeft ggmRight ⟨64, 0⟩ anc' target rootSeed
      hroot_al hal' hle' hanc_le64 hsub' hroot_sub]

/-- Stream salts across a list of `(Peak, Seed)` pairs. -/
def expandBlockSeeds {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed) :
    List (Peak × Seed) → List Seed
  | [] => []
  | (b, s) :: rest =>
    streamBlockSalts ggmLeft ggmRight b.h b.p s ++ expandBlockSeeds ggmLeft ggmRight rest

theorem expandBlockSeeds_length {Seed : Type}
    (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (pos rem : Nat) (bs : List Peak) (bSeeds : List Seed)
    (ht : ValidTiling pos rem bs) (hlen : bSeeds.length = bs.length) :
    (expandBlockSeeds ggmLeft ggmRight (bs.zip bSeeds)).length = rem := by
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

theorem expandBlockSeeds_getElem {Seed : Type}
    (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (pos rem : Nat) (bs : List Peak) (bSeeds : List Seed)
    (ht : ValidTiling pos rem bs) (hlen : bSeeds.length = bs.length)
    (i : Nat) (hi : i < rem) :
    ∃ b s, (b, s) ∈ bs.zip bSeeds ∧ b.ContainsIndex (pos + i) ∧
      (expandBlockSeeds ggmLeft ggmRight (bs.zip bSeeds))[i]'(by
        rw [expandBlockSeeds_length ggmLeft ggmRight pos rem bs bSeeds ht hlen]; exact hi) =
        deriveSubseed ggmLeft ggmRight b.h b.p s 0 (pos + i) := by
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
          rw [streamBlockSalts_getElem ggmLeft ggmRight b.h b.p s i hlt, hp]
      · have hlenHead : (streamBlockSalts ggmLeft ggmRight b.h b.p s).length = b.size :=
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
def obtainBlockSeeds {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (wideCover : Option (List (Peak × Seed)))
    (bs : List Peak) (seeds : List Seed) : Option (List Seed × List Seed) :=
  match wideCover with
  | some cov =>
    match mapOption (deriveFromCover ggmLeft ggmRight cov) bs with
    | some bSeeds => some (bSeeds, seeds)
    | none => none
  | none =>
    if seeds.length < bs.length then none
    else some (seeds.take bs.length, seeds.drop bs.length)

theorem obtainBlockSeeds_length {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (wideCover : Option (List (Peak × Seed)))
    (bs : List Peak) (seeds bSeeds remSeeds : List Seed)
    (h : obtainBlockSeeds ggmLeft ggmRight wideCover bs seeds = some (bSeeds, remSeeds)) :
    bSeeds.length = bs.length := by
  unfold obtainBlockSeeds at h
  cases wideCover with
  | some cov =>
    cases hm : mapOption (deriveFromCover ggmLeft ggmRight cov) bs with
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
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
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
      match parseRuns ops resolve wideCover (pos + c) rest seeds remHashes entries with
      | none => none
      | some tail =>
        some { tail with blocks := curBlocks ++ tail.blocks }
  | (false, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    match obtainBlockSeeds ops.ggmLeft ops.ggmRight wideCover bs seeds with
    | none => none
    | some (bSeeds, remSeeds) =>
      if entries.length < c then none
      else
        let curEntries := entries.take c
        let remEntries := entries.drop c
        let curCov := bs.zip bSeeds
        let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight curCov
        let pairs := curEntries.zip salts
        let leafHashes := pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2)
        let curBlocks := unitBlocks pos leafHashes
        let curRevealed := (unitBlocks pos pairs).map (fun x => (x.1.p, x.2.1, x.2.2))
        match parseRuns ops resolve wideCover (pos + c) rest remSeeds hashes remEntries with
        | none => none
        | some tail =>
          some {
            tail with
            blocks := curBlocks ++ tail.blocks
            revealed := curRevealed ++ tail.revealed
            revealedCover := curCov ++ tail.revealedCover
          }

/-- Steps 1–3 of §5 Stateless Verification (public key, tree bounds, run sum = `n`). -/
def headerChecksOk {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : Bool :=
  ops.validPub proof.author &&
  decide (proof.height < 64) &&
  decide (proof.unwritten < 2 ^ proof.height) &&
  !proof.runLengths.isEmpty &&
  proof.runLengths.all (fun c => decide (1 ≤ c)) &&
  (sumLengths proof.runLengths == 2 ^ proof.height - proof.unwritten) &&
  !proof.entries.isEmpty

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
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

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
      if proof.height == treeHeight n && proof.entries.length == 1 &&
         (if n == 1 then
            !proof.firstHidden && proof.runLengths == [1] && proof.hashes.isEmpty
          else
            proof.firstHidden && proof.runLengths == [n - 1, 1]) then
        some (some [(stepBlock n, sStep)], [])
      else none
    | _ => none

/-- Implicit unwritten tail blocks `[n, 2^height)` with static `UNWRITTEN[h]` hashes (§5 Step 7). -/
def unwrittenBlocks {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (n unwritten : Nat) : List (Peak × Hash) :=
  (cover n unwritten).map (fun b => (b, unwrittenHash ops b.h))

theorem unwrittenBlocks_validTiling {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (n unwritten : Nat) :
    ValidTiling n unwritten ((unwrittenBlocks ops n unwritten).map Prod.fst) := by
  unfold unwrittenBlocks
  rw [List.map_map]
  have hcomp : (Prod.fst ∘ fun b : Peak => (b, unwrittenHash ops b.h)) = id := rfl
  rw [hcomp, List.map_id]
  exact cover_validTiling n unwritten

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
      match parseRuns ops resolve wideCover 0 runs initSeeds proof.hashes proof.entries with
      | none => none
      | some parsed =>
        if !parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty then
          none
        else
          let allBlocks := parsed.blocks ++ unwrittenBlocks ops n proof.unwritten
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
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (res : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve wideCover pos runs seeds hashes entries = some res) :
    ValidTiling pos (runs.foldr (fun rc acc => rc.2 + acc) 0) (res.blocks.map Prod.fst) ∧
      ∀ idx r salt, (idx, r, salt) ∈ res.revealed →
        (⟨0, idx⟩, ops.hashLeaf (resolve r) salt) ∈ res.blocks := by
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
        cases hrec : parseRuns ops resolve wideCover (pos + c) rest seeds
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
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight wideCover (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bsPair =>
        rcases bsPair with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp
        · cases hp
        · next hlenE =>
          cases hrec : parseRuns ops resolve wideCover (pos + c) rest remSeeds hashes
              (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec, Option.some.injEq] at hp
            subst hp
            rcases ih (pos + c) remSeeds hashes (entries.drop c) tail hrec with ⟨htTail, hrevTail⟩
            have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight wideCover
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsaltsLen : (expandBlockSeeds ops.ggmLeft ops.ggmRight
                ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hbLen
            have hcurELen : (entries.take c).length = c := by rw [List.length_take]; omega
            have hpairsLen : ((entries.take c).zip
                (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))).length = c := by
              rw [List.length_zip, hcurELen, hsaltsLen, Nat.min_self]
            refine ⟨?_, ?_⟩
            · dsimp only [List.foldr]
              rw [List.map_append]
              have hcurTiling := unitBlocks_validTiling pos
                (((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))).map
                  (fun rs => ops.hashLeaf (resolve rs.1) rs.2))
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
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (res : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve wideCover pos runs seeds hashes entries = some res)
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
      · cases hrec : parseRuns ops resolve wideCover (pos + c) rest seeds
            (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec, Option.some.injEq] at hp; subst hp
          exact ih (pos + c) seeds _ entries tail hrec hempty
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight wideCover (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bsPair =>
        rcases bsPair with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp
        · cases hp
        · next hlenE =>
          cases hrec : parseRuns ops resolve wideCover (pos + c) rest remSeeds hashes
              (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec, Option.some.injEq] at hp; subst hp
            have htail_eq := ih (pos + c) remSeeds hashes (entries.drop c) tail hrec hempty
            have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight wideCover
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsaltsLen : (expandBlockSeeds ops.ggmLeft ops.ggmRight
                ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hbLen
            have hcurELen : (entries.take c).length = c := by rw [List.length_take]; omega
            have hcur_map :
                ((unitBlocks pos ((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).map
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
  leaf_inj : ∀ d₁ s₁ d₂ s₂, ops.hashLeaf d₁ s₁ = ops.hashLeaf d₂ s₂ → d₁ = d₂ ∧ s₁ = s₂
  leaf_ne_unwritten : ∀ d s, ops.hashLeaf d s ≠ ops.hashUnwritten
  sign_inj : ∀ dom₁ r₁ s₁ h₁ dom₂ r₂ s₂ h₂,
    ops.hashSign dom₁ r₁ s₁ h₁ = ops.hashSign dom₂ r₂ s₂ h₂ →
      dom₁ = dom₂ ∧ r₁ = r₂ ∧ s₁ = s₂ ∧ h₁ = h₂

/-- Record of a tree honestly signed by `author` in `domain`. -/
structure SignedTree (Domain Digest Hash Seed SeqId PubKey : Type) where
  domain : Domain
  author : PubKey
  seqId  : SeqId
  n      : Nat
  height : Nat
  tree   : DyadicTree (TreeLeaf Digest Seed) height 0
  hn_le  : n ≤ 2 ^ height
  honest_unwritten : ∀ idx v, (idx, v) ∈ treeLeaves tree → n ≤ idx → v = .unwritten

/-- EUF-CMA unforgeability of signatures relative to `signedTrees`. -/
def EufCma {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (signedTrees : List (SignedTree Domain Digest Hash Seed SeqId PubKey)) : Prop :=
  ∀ pk msg sig,
    ops.validPub pk = true →
    ops.verify pk msg sig = true →
    ∃ st ∈ signedTrees,
      st.author = pk ∧
      msg = ops.hashSign st.domain (treeHash (hashTreeLeaf ops) ops.hashNode st.tree)
              st.seqId st.height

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
      root = treeHash (hashTreeLeaf ops) ops.hashNode st.tree ∧
      ∀ idx r salt, (idx, r, salt) ∈ revealed →
        idx < st.n ∧ (idx, TreeLeaf.written (resolve r) salt) ∈ treeLeaves st.tree := by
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
      cases hpr : parseRuns ops resolve wideCover 0
          (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries with
      | none => simp [hpr] at hver
      | some parsed =>
        simp only [hpr] at hver
        by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
        · simp [hrem] at hver
        · simp only [hrem] at hver
          cases hstk : feedBlocks ops.hashNode []
              ((parsed.blocks ++ unwrittenBlocks ops (2 ^ proof.height - proof.unwritten) proof.unwritten).map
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
                rcases hcr.sign_inj _ _ _ _ _ _ _ _ hmsg with ⟨hdom, hroot_eq, hseq, hheq⟩
                rcases st with ⟨sdom, sauth, sseq, sn, sh, stree, shn, shuw⟩
                dsimp at hdom hroot_eq hseq hheq hst_auth
                subst hdom; subst hseq; subst hheq
                refine ⟨⟨domain, sauth, proof.seqId, sn, proof.height, stree, shn, shuw⟩, hst_mem, rfl, hst_auth, rfl, rfl, hroot_eq, ?_⟩
                let n := 2 ^ proof.height - proof.unwritten
                let allBlocks := parsed.blocks ++ unwrittenBlocks ops n proof.unwritten
                rcases parseRuns_validTiling ops resolve wideCover 0
                    (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries
                    parsed hpr with ⟨htParsed, hrevMem⟩
                rw [sumLengths_expandRuns, hsum] at htParsed
                have htAll : ValidTiling 0 (2 ^ proof.height) (allBlocks.map Prod.fst) := by
                  have htU : ValidTiling (0 + n) proof.unwritten ((unwrittenBlocks ops n proof.unwritten).map Prod.fst) := by
                    simpa [Nat.zero_add] using unwrittenBlocks_validTiling ops n proof.unwritten
                  have htApp := ValidTiling.append htParsed htU
                  have heqSize : n + proof.unwritten = 2 ^ proof.height := by dsimp [n]; omega
                  rw [heqSize] at htApp
                  simpa [allBlocks, List.map_append] using htApp
                rcases validTiling_exists_eval ops.hashNode proof.height 0 (Nat.dvd_zero _) allBlocks htAll with
                  ⟨evalRoot, heval, hfb_eval⟩
                change feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) = [(proof.height, root)] at hstk
                rw [hstk] at hfb_eval
                injection hfb_eval with hhead_eq
                injection hhead_eq with _ hroot_match
                have heval_eq : evalRoot = treeHash (hashTreeLeaf ops) ops.hashNode stree := by
                  rw [← hroot_match, hroot_eq]
                have hsound := tilingEval_sound_against_tree (hashTreeLeaf ops) ops.hashNode
                  hcr.node_inj stree heval heval_eq
                intro idx ref salt hrm
                have hblkMem : (⟨0, idx⟩, ops.hashLeaf (resolve ref) salt) ∈ allBlocks :=
                  List.mem_append_left _ (hrevMem idx ref salt hrm)
                rcases hsound idx (ops.hashLeaf (resolve ref) salt) hblkMem with ⟨lv, hleaf_in, hsub_hash⟩
                cases lv with
                | unwritten =>
                  dsimp [hashTreeLeaf] at hsub_hash
                  exact absurd hsub_hash (hcr.leaf_ne_unwritten (resolve ref) salt)
                | written d₀ s₀ =>
                  dsimp [hashTreeLeaf] at hsub_hash
                  rcases hcr.leaf_inj (resolve ref) salt d₀ s₀ hsub_hash with ⟨rfl, rfl⟩
                  have hlt_n : idx < sn := by
                    refine Classical.byContradiction fun hge => ?_
                    have := shuw idx (.written (resolve ref) salt) hleaf_in (by omega)
                    cases this
                  exact ⟨hlt_n, hleaf_in⟩
              · simp [hcond] at hver

/-! ### Completeness of Canonical Full-Tree Proofs (for ANY `n`) (§4.2) -/

/-- Construct a canonical 0-hash full-tree proof for ANY `n` (`1 ≤ n ≤ 2^63`)! -/
def mkFullTreeProof {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (author : PubKey) (seqId : SeqId) (n : Nat)
    (prefixSeeds : List Seed) (entries : List DigestRef) (sig : Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig :=
  let h := treeHeight n
  { author      := author
    seqId       := seqId
    height      := h
    unwritten   := 2 ^ h - n
    firstHidden := false
    runLengths  := [n]
    seedMode    := .prefix
    seeds       := prefixSeeds
    hashes      := []
    entries     := entries
    signature   := sig }

/-- Helper: folding unit leaf hashes `[0, n)` + unwritten tail `[n, 2^H)` via `feedBlocks`
    reproduces `treeHash (buildSequenceTree leafFn n H)`. -/
theorem unitBlocks_match_sequenceTree {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (leafFn : Nat → Digest × Seed) (n H : Nat) (hle : n ≤ 2 ^ H)
    (leaves : List (Digest × Seed))
    (hlen : leaves.length = n)
    (hget : ∀ i (hi : i < n), leaves[i]'(by omega) = leafFn i) :
    let leafBlocks := unitBlocks 0 (leaves.map fun ds => ops.hashLeaf ds.1 ds.2)
    let allBlocks := leafBlocks ++ unwrittenBlocks ops n (2 ^ H - n)
    feedBlocks ops.hashNode [] (allBlocks.map fun bh => (bh.1.h, bh.2)) =
      [(H, treeHash (hashTreeLeaf ops) ops.hashNode (buildSequenceTree leafFn n H))] := by
  intro leafBlocks allBlocks
  have htLeaf : ValidTiling 0 n (leafBlocks.map Prod.fst) := by
    have := unitBlocks_validTiling 0 (leaves.map fun ds => ops.hashLeaf ds.1 ds.2)
    simpa [leafBlocks, List.length_map, hlen] using this
  have htAll : ValidTiling 0 (2 ^ H) (allBlocks.map Prod.fst) := by
    have htU : ValidTiling (0 + n) (2 ^ H - n) ((unwrittenBlocks ops n (2 ^ H - n)).map Prod.fst) := by
      simpa [Nat.zero_add] using unwrittenBlocks_validTiling ops n (2 ^ H - n)
    have h1 := ValidTiling.append htLeaf htU
    have heq : n + (2 ^ H - n) = 2 ^ H := by omega
    rw [heq] at h1
    simpa [allBlocks, List.map_append] using h1
  rcases validTiling_exists_eval ops.hashNode H 0 (Nat.dvd_zero _) allBlocks htAll with
    ⟨evalRoot, heval, hfb⟩
  rw [hfb]
  have hmatch : ∀ b x, (b, x) ∈ allBlocks →
      x = treeHash (hashTreeLeaf ops) ops.hashNode
        (buildTree (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) b.h b.p) := by
    intro b x hmem
    rw [List.mem_append] at hmem
    rcases hmem with hl | hu
    · rw [unitBlocks_mem_iff] at hl
      rcases hl with ⟨i, hi, rfl, hx⟩
      rw [List.length_map, hlen] at hi
      simp only [List.getElem_map] at hx
      rw [hget i hi] at hx
      simp only [Nat.zero_add, buildTree, treeHash, hi, ↓reduceIte, hashTreeLeaf]
      exact hx
    · dsimp [unwrittenBlocks] at hu
      rw [List.mem_map] at hu
      rcases hu with ⟨b', hb', heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hbnd := ValidTiling.mem_bounds (cover_validTiling n (2 ^ H - n)) hb'
      have htree_eq : ∀ (h₀ p₀ : Nat), n ≤ p₀ →
          buildTree (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) h₀ p₀ =
          buildTree (fun _ => (TreeLeaf.unwritten : TreeLeaf Digest Seed)) h₀ p₀ := by
        intro h₀
        induction h₀ with
        | zero =>
          intro p₀ hp₀
          have hnot : ¬ (p₀ < n) := by omega
          simp [buildTree, hnot]
        | succ c ih =>
          intro p₀ hp₀
          simp only [buildTree]
          rw [ih p₀ hp₀, ih (p₀ + 2 ^ c) (Nat.le_trans hp₀ (Nat.le_add_right p₀ (2 ^ c)))]
      rw [htree_eq b'.h b'.p hbnd.2.1, treeHash_unwritten]
  have heq_root := tilingEval_eq_buildTree (hashTreeLeaf ops) ops.hashNode
    (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) heval hmatch
  rw [heq_root]
  rfl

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
      (commits.getD i d0, deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 i)
    let root := treeHash (hashTreeLeaf ops) ops.hashNode (buildSequenceTree leafFn n h)
    let sig := ops.sign sk (ops.hashSign domain root seqId h)
    let prefixSeeds := (peaks n).map (fun b => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed b.h b.p)
    let proof := mkFullTreeProof (ops.pubOf sk) seqId n prefixSeeds commits sig
    verifyProofDetail ops domain proof id =
      some (root, (unitBlocks 0 (commits.zip ((List.range n).map
        (fun i => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 i)))).map
        (fun x => (x.1.p, x.2.1, x.2.2))) := by
  intro n h seqId d0 leafFn root sig prefixSeeds proof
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
    simp [hlaw.valid_pubOf, hh64', huw', hn1, hne_bool, hsub]
  have hwc : wideCoverForProof proof = some (some ((peaks n).zip prefixSeeds), []) := by
    unfold wideCoverForProof
    have hsub : 2 ^ h - (2 ^ h - n) = n := by omega
    dsimp only [proof, mkFullTreeProof]
    rw [hsub]
    simp [prefixSeeds, List.length_map]
  have hcov_root : ∀ anc sAnc, (anc, sAnc) ∈ (peaks n).zip prefixSeeds →
      anc.Aligned ∧ anc.endExcl ≤ 2 ^ 64 ∧
      sAnc = deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed anc.h anc.p := by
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
  have hmapM : mapOption (deriveFromCover ops.ggmLeft ops.ggmRight ((peaks n).zip prefixSeeds)) (cover 0 n) =
      some prefixSeeds := by
    have hlen_ps : prefixSeeds.length = (peaks n).length := List.length_map ..
    have hgo : ∀ bs, (∀ b ∈ bs, b ∈ peaks n) →
        mapOption (deriveFromCover ops.ggmLeft ops.ggmRight ((peaks n).zip prefixSeeds)) bs =
        some (bs.map (fun b => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed b.h b.p)) := by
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
        have hd := deriveFromCover_eq_root ops.ggmLeft ops.ggmRight
          ((peaks n).zip prefixSeeds) rootSeed b hcov_root
          ⟨b, prefixSeeds[i]'(by omega), hzip_mem, Nat.le_refl _, ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
        simp only [mapOption, hd, ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx)), List.map_cons]
    exact hgo (peaks n) (fun _ hx => hx)
  have hsalts_eq : expandBlockSeeds ops.ggmLeft ops.ggmRight ((peaks n).zip prefixSeeds) =
      (List.range n).map (fun i => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 i) := by
    apply List.ext_getElem
    · rw [expandBlockSeeds_length ops.ggmLeft ops.ggmRight 0 n (peaks n) prefixSeeds
            (cover_validTiling 0 n) (List.length_map ..), List.length_map, List.length_range]
    · intro i hi₁ hi₂
      rw [List.length_map, List.length_range] at hi₂
      rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight 0 n (peaks n) prefixSeeds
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
      exact deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨64, 0⟩ b ⟨0, i⟩ rootSeed
        (Nat.dvd_zero _) hbal (Nat.zero_le _) hb_le64 hleaf_sub hroot_sub
  unfold verifyProofDetail
  simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hwc]
  have hsub : 2 ^ h - (2 ^ h - n) = n := by omega
  have hnotlt : ¬ (commits.length < n) := by omega
  have hpr : parseRuns ops id (some ((peaks n).zip prefixSeeds)) 0
      (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries =
      some ⟨unitBlocks 0 ((commits.zip ((List.range n).map
              (fun i => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 i))).map
              fun rs => ops.hashLeaf rs.1 rs.2),
            (unitBlocks 0 (commits.zip ((List.range n).map
              (fun i => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 i)))).map
              fun x => (x.1.p, x.2.1, x.2.2),
            (peaks n).zip prefixSeeds,
            [], [], []⟩ := by
    dsimp only [proof, mkFullTreeProof, expandRuns, parseRuns, obtainBlockSeeds]
    rw [hmapM]
    have htake : commits.take n = commits := List.take_length
    have hdrop : commits.drop n = [] := List.drop_length
    simp only [hnotlt, ↓reduceIte, htake, hdrop, List.append_nil, id]
    have hsalts_cover : expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover 0 n).zip prefixSeeds) =
        (List.range n).map (fun i => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 i) :=
      hsalts_eq
    rw [hsalts_cover]
    rfl
  rw [hpr]
  dsimp only [proof, mkFullTreeProof]
  rw [hsub]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hfb := unitBlocks_match_sequenceTree ops leafFn n h hnle
    (commits.zip ((List.range n).map
      (fun i => deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 i)))
    (by rw [List.length_zip, List.length_map, List.length_range, Nat.min_self])
    (by
      intro i hi
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range, leafFn,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some])
  dsimp only [h] at hfb
  rw [hfb]
  simp [hlaw.verify_sign, sig, root, h]

/-- Construct a canonical loose-form proof (`SeedMode.looseStep`, `hashes = cover(0, k)`,
    `seeds = [seed(stepBlock(k + 1))]`) for leaf `k` (`n = k + 1 ≤ 2^63`) (§4.2). -/
def mkLooseTreeProof {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (author : PubKey) (seqId : SeqId) (k : Nat)
    (stepSeed : Seed) (leftHashes : List Hash) (entry : DigestRef) (sig : Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig :=
  let n := k + 1
  let h := treeHeight n
  { author      := author
    seqId       := seqId
    height      := h
    unwritten   := 2 ^ h - n
    firstHidden := k != 0
    runLengths  := if k == 0 then [1] else [k, 1]
    seedMode    := .looseStep
    seeds       := [stepSeed]
    hashes      := leftHashes
    entries     := [entry]
    signature   := sig }

/-- Convert a canonical loose-form proof to its §7.2 `SeedMode.revealed` fallback proof
    (`seeds = [salt[k]]`, keeping `hashes` and `unwritten` unchanged). -/
def convertLooseToFallback {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig :=
  let n := 2 ^ proof.height - proof.unwritten
  let sb := stepBlock n
  match proof.seeds with
  | [sStep] =>
    let saltK := deriveSubseed ggmLeft ggmRight sb.h sb.p sStep 0 (n - 1)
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
    (hsalt_k : (leafFn k).2 = deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 k) :
    let n := k + 1
    let h := treeHeight n
    let seqId := ops.hashSeq rootSeed
    let root := treeHash (hashTreeLeaf ops) ops.hashNode (buildSequenceTree leafFn n h)
    let sig := ops.sign sk (ops.hashSign domain root seqId h)
    let leftHashes := (peaks k).map (fun b =>
      treeHash (hashTreeLeaf ops) ops.hashNode
        (buildTree (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) b.h b.p))
    let sb := stepBlock n
    let stepSeed := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed sb.h sb.p
    let proof := mkLooseTreeProof (ops.pubOf sk) seqId k stepSeed leftHashes (leafFn k).1 sig
    verifyProofDetail ops domain proof id =
      some (root, [(k, (leafFn k).1, (leafFn k).2)]) := by
  intro n h seqId root sig leftHashes sb stepSeed proof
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
  have hder_k : deriveFromCover ops.ggmLeft ops.ggmRight [(sb, stepSeed)] ⟨0, k⟩ = some (leafFn k).2 := by
    have h1 := deriveFromCover_some_of_mem ops.ggmLeft ops.ggmRight [(sb, stepSeed)] ⟨0, k⟩ sb stepSeed
      (List.mem_cons_self ..) (Nat.zero_le _) hleaf_sub_sb
    rcases h1 with ⟨anc', sAnc', hmem', _, _, heq⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
    rcases hmem' with ⟨rfl, rfl⟩
    rw [heq, hsalt_k]
    dsimp only [stepSeed]
    rw [deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨64, 0⟩ sb ⟨0, k⟩ rootSeed
        (Nat.dvd_zero _) hsb_al (Nat.zero_le _) hsb_le64 hleaf_sub_sb hsb_sub64]
  have hcov_k1 : cover k 1 = [⟨0, k⟩] := cover_aligned_block ⟨0, k⟩ (Nat.one_dvd _)
  -- Helper: feeding `((peaks k).zip leftHashes) ++ [(⟨0, k⟩, hashLeaf d_k s_k)] ++ unwrittenBlocks`
  -- produces `[(h, root)]`!
  have hfb_loose :
      let allB := (peaks k).zip leftHashes ++ [(⟨0, k⟩, ops.hashLeaf (leafFn k).1 (leafFn k).2)] ++
                  unwrittenBlocks ops n (2 ^ h - n)
      feedBlocks ops.hashNode [] (allB.map fun bh => (bh.1.h, bh.2)) = [(h, root)] := by
    intro allB
    have hmapL : ((peaks k).zip leftHashes).map Prod.fst = peaks k :=
      List.map_fst_zip (by simp [leftHashes])
    have htL : ValidTiling 0 k (((peaks k).zip leftHashes).map Prod.fst) := by
      rw [hmapL]; exact cover_validTiling 0 k
    have htK : ValidTiling (0 + k) 1 ([Peak.mk 0 k]) := by
      simpa [Nat.zero_add, hcov_k1] using cover_validTiling k 1
    have htLK : ValidTiling 0 n ((((peaks k).zip leftHashes) ++ [(Peak.mk 0 k, ops.hashLeaf (leafFn k).1 (leafFn k).2)]).map Prod.fst) := by
      simpa [List.map_append, n] using ValidTiling.append htL htK
    have htU : ValidTiling (0 + n) (2 ^ h - n) ((unwrittenBlocks ops n (2 ^ h - n)).map Prod.fst) := by
      simpa [Nat.zero_add] using unwrittenBlocks_validTiling ops n (2 ^ h - n)
    have htAll : ValidTiling 0 (2 ^ h) (allB.map Prod.fst) := by
      have h1 := ValidTiling.append htLK htU
      have heq : n + (2 ^ h - n) = 2 ^ h := by omega
      rw [heq] at h1
      simpa [allB, List.map_append] using h1
    rcases validTiling_exists_eval ops.hashNode h 0 (Nat.dvd_zero _) allB htAll with
      ⟨evalRoot, heval, hfb⟩
    rw [hfb]
    have hmatch : ∀ b x, (b, x) ∈ allB →
        x = treeHash (hashTreeLeaf ops) ops.hashNode
          (buildTree (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) b.h b.p) := by
      intro b x hm
      dsimp only [allB] at hm
      rw [List.mem_append, List.mem_append] at hm
      rcases hm with (hL | hK) | hU
      · rcases List.mem_iff_getElem.mp hL with ⟨i, hi, heq⟩
        have hlen_l : leftHashes.length = (peaks k).length := List.length_map ..
        rw [List.length_zip, hlen_l, Nat.min_self] at hi
        rw [List.getElem_zip] at heq
        have hb_eq : b = (peaks k)[i] := congrArg Prod.fst heq.symm
        have hx_eq : x = leftHashes[i]'(by omega) := congrArg Prod.snd heq.symm
        rw [hx_eq, hb_eq]; simp [leftHashes]
      · simp only [List.mem_singleton, Prod.mk.injEq] at hK
        rcases hK with ⟨rfl, rfl⟩
        have hklt : k < n := by omega
        simp [buildTree, treeHash, hklt, hashTreeLeaf]
      · dsimp [unwrittenBlocks] at hU
        rw [List.mem_map] at hU
        rcases hU with ⟨b', hb', heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hbnd := ValidTiling.mem_bounds (cover_validTiling n (2 ^ h - n)) hb'
        have htree_eq : ∀ (h₀ p₀ : Nat), n ≤ p₀ →
            buildTree (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) h₀ p₀ =
            buildTree (fun _ => (TreeLeaf.unwritten : TreeLeaf Digest Seed)) h₀ p₀ := by
          intro h₀
          induction h₀ with
          | zero => intro p₀ hp₀; have hnot : ¬ (p₀ < n) := Nat.not_lt.mpr hp₀; simp [buildTree, hnot]
          | succ c ih => intro p₀ hp₀; simp only [buildTree]; rw [ih p₀ hp₀, ih (p₀ + 2 ^ c) (Nat.le_trans hp₀ (Nat.le_add_right _ _))]
        rw [htree_eq b'.h b'.p hbnd.2.1, treeHash_unwritten]
    have heq_r := tilingEval_eq_buildTree (hashTreeLeaf ops) ops.hashNode
      (fun i => if i < n then let ds := leafFn i; .written ds.1 ds.2 else .unwritten) heval hmatch
    rw [heq_r]
    rfl
  cases k with
  | zero =>
    have hh_eq : treeHeight 1 = 0 := by unfold treeHeight; simp
    have hhdr : headerChecksOk ops proof = true := by
      simp [headerChecksOk, proof, mkLooseTreeProof, sumLengths, n, hh_eq, hlaw.valid_pubOf]
    have hwc : wideCoverForProof proof = some (some [(sb, stepSeed)], []) := by
      unfold wideCoverForProof; dsimp only [proof, mkLooseTreeProof]
      simp only [Nat.zero_add, hh_eq]
      simp [sb, n, leftHashes, peaks, cover]
    have hpr0 : parseRuns ops id (some [(sb, stepSeed)]) 0
        (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries =
        some ⟨[(Peak.mk 0 0, ops.hashLeaf (leafFn 0).1 (leafFn 0).2)],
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
        (([(Peak.mk 0 0, ops.hashLeaf (leafFn 0).1 (leafFn 0).2)] ++ unwrittenBlocks ops (2 ^ treeHeight 1 - (2 ^ treeHeight 1 - 1)) (2 ^ treeHeight 1 - 1)).map
          fun bh => (bh.1.h, bh.2)) = [(treeHeight 1, root)] := by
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
      simp [hlaw.valid_pubOf, hh64', huw', hk1, hsub', hsum_k]
    have hwc : wideCoverForProof proof = some (some [(sb, stepSeed)], []) := by
      unfold wideCoverForProof; dsimp only [proof, mkLooseTreeProof]
      rw [hsub]
      simp [hk_ne, hk_bang, hn_ne1, sb, n]
    have hpr_s : parseRuns ops id (some [(sb, stepSeed)]) 0
        (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries =
        some ⟨(peaks (k' + 1)).zip leftHashes ++ [(⟨0, k' + 1⟩, ops.hashLeaf (leafFn (k' + 1)).1 (leafFn (k' + 1)).2)],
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
    rw [hsub]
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
          by_cases hcond : (proof.height == treeHeight (2 ^ proof.height - proof.unwritten) &&
              proof.entries.length == 1 &&
              (if 2 ^ proof.height - proof.unwritten == 1 then
                !proof.firstHidden && proof.runLengths == [1] && proof.hashes.isEmpty
               else
                proof.firstHidden && proof.runLengths == [2 ^ proof.height - proof.unwritten - 1, 1])) = true
          · simp only [hcond, ↓reduceIte, Option.some.injEq] at hwc_raw
            subst hwc_raw
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨_, hent1⟩, hshape⟩
            let n := 2 ^ proof.height - proof.unwritten
            have hn1 : 1 ≤ n := by dsimp [n]; omega
            let sb := stepBlock n
            let saltK := deriveSubseed ops.ggmLeft ops.ggmRight sb.h sb.p sStep 0 (n - 1)
            let fb := convertLooseToFallback ops.ggmLeft ops.ggmRight proof
            have hfb_eq : fb = { proof with seedMode := .revealed, seeds := [saltK] } := by
              simp [fb, convertLooseToFallback, hseeds, n, sb, saltK]
            change fb.seedMode = .revealed ∧ verifyProofDetail ops domain fb resolve = some (root, revealed)
            refine ⟨by rw [hfb_eq], ?_⟩
            have hhdr_fb : headerChecksOk ops { proof with seedMode := .revealed, seeds := [saltK] } = true := hhdr
            have hwc_fb : wideCoverForProof { proof with seedMode := .revealed, seeds := [saltK] } = some (none, [saltK]) := rfl
            have hcov1 : cover (n - 1) 1 = [⟨0, n - 1⟩] := cover_aligned_block ⟨0, n - 1⟩ (Nat.one_dvd _)
            have hder_sb : deriveFromCover ops.ggmLeft ops.ggmRight [(sb, sStep)] ⟨0, n - 1⟩ = some saltK := by
              rcases deriveFromCover_some_of_mem ops.ggmLeft ops.ggmRight [(sb, sStep)] ⟨0, n - 1⟩ sb sStep
                  (List.mem_cons_self ..) (Nat.zero_le _) (stepBlock_contains_last n hn1) with
                ⟨anc', sAnc', hmem', _, _, heq⟩
              simp only [List.mem_singleton, Prod.mk.injEq] at hmem'
              rcases hmem' with ⟨rfl, rfl⟩
              exact heq
            have hparse_eq :
                parseRuns ops resolve none 0 (expandRuns proof.firstHidden proof.runLengths)
                  [saltK] proof.hashes proof.entries =
                parseRuns ops resolve (some [(sb, sStep)]) 0 (expandRuns proof.firstHidden proof.runLengths)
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
                      obtainBlockSeeds ops.ggmLeft ops.ggmRight none (cover (n - 1) 1) [saltK] =
                      obtainBlockSeeds ops.ggmLeft ops.ggmRight (some [(sb, sStep)]) (cover (n - 1) 1) [] := by
                    dsimp only [obtainBlockSeeds]
                    rw [hcov1]
                    simp [mapOption, hder_sb]
                  change (match parseRuns ops resolve none (n - 1) [(false, 1)] [saltK] _ _ with
                    | none => none
                    | some tail => some { tail with blocks := _ ++ tail.blocks }) =
                    (match parseRuns ops resolve (some [(sb, sStep)]) (n - 1) [(false, 1)] [] _ _ with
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
