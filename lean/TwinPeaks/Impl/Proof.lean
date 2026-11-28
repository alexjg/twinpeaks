/-
  Log proofs for single root: per-peak openings, the bag of peaks (oldest
  first, with an optional left fold), one signature over `(domain, root, n)`,
  stateless verification, and collision-resistant + EUF-CMA soundness.

  A log of `n` commits is an MMR whose peaks are `peaks n`. Each peak is
  opened by explicit runs: a hidden run carries the hashes of its cover, a
  revealed run carries the seeds of its cover plus its entries. Runs need not
  alternate, so a revealed region spanning two writer sessions is just two
  adjacent revealed runs, and no seed ever spans a session boundary.
-/
import TwinPeaks.Impl.GGM
import TwinPeaks.Impl.Merkle

namespace TwinPeaks

/-- Abstract cryptographic operations, with application `Domain` separation on `hashSign`. -/
structure CryptoOps (Domain Digest Hash Seed PubKey PrivKey Sig : Type) where
  hashLeaf : Digest → Seed → Hash
  hashNode : Hash → Hash → Hash
  hashBag  : Hash → Hash → Hash
  hashSign : Domain → Hash → Nat → Hash
  ggmLeft  : Seed → Nat → Nat → Seed
  ggmRight : Seed → Nat → Nat → Seed
  pubOf    : PrivKey → PubKey
  validPub : PubKey → Bool
  sign     : PrivKey → Hash → Sig
  verify   : PubKey → Hash → Sig → Bool

/-- Standard correctness of `sign` / `verify` for valid keypairs. -/
structure LawfulCrypto {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig) : Prop where
  valid_pubOf : ∀ sk, ops.validPub (ops.pubOf sk) = true
  verify_sign : ∀ sk msg, ops.verify (ops.pubOf sk) msg (ops.sign sk msg) = true

/-! ### Runs -/

/-- Total length of `(isHidden, length)` runs. -/
def runsLen (runs : List (Bool × Nat)) : Nat :=
  runs.foldr (fun rc acc => rc.2 + acc) 0

/-- Pair consecutive leaf indices \`pos, pos + 1, ...\` with values into height-0 peaks. -/
def unitBlocks {α : Type} (pos : Nat) : List α → List (Peak × α)
  | [] => []
  | x :: xs => (⟨0, pos⟩, x) :: unitBlocks (pos + 1) xs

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

/-- State threaded left-to-right across runs during §5 verification. -/
structure ParseResult (Hash DigestRef Seed : Type) where
  blocks     : List (Peak × Hash)
  revealed   : List (Nat × DigestRef × Seed)
  remSeeds   : List Seed
  remHashes  : List Hash
  remEntries : List DigestRef

/-- Stream salts across a list of \`(Peak, Seed)\` pairs. -/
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

theorem unitBlocks_decomp_buildTree {Digest Hash Seed : Type}
    (hashLeaf : Digest → Seed → Hash) (hashNode : Hash → Hash → Hash)
    (f : Nat → Digest × Seed) (h p : Nat) :
    Decomp (fun ds => hashLeaf ds.1 ds.2) hashNode (buildTree f h p)
      (unitBlocks p ((List.range (2 ^ h)).map (fun i =>
        let ds := f (p + i)
        hashLeaf ds.1 ds.2))) := by
  induction h generalizing p with
  | zero =>
    simp only [Nat.pow_zero, List.range_one, List.map_cons, List.map_nil, Nat.add_zero, unitBlocks,
      buildTree]
    exact Decomp.single _
  | succ c ih =>
    have htwo : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by rw [Nat.pow_succ]; omega
    rw [htwo, List.range_add, List.map_append]
    have unit_append : ∀ (q : Nat) (xs ys : List Hash),
        unitBlocks q (xs ++ ys) = unitBlocks q xs ++ unitBlocks (q + xs.length) ys := by
      intro q xs ys
      induction xs generalizing q with
      | nil => simp [unitBlocks]
      | cons x xs' ihu =>
        simp only [List.cons_append, unitBlocks, ihu (q + 1), List.length_cons]
        have heq : q + 1 + xs'.length = q + (xs'.length + 1) := by omega
        rw [heq]
    rw [unit_append]
    simp only [List.length_map, List.length_range, List.map_map]
    have hr_eq : ((List.range (2 ^ c)).map ((fun i =>
        let ds := f (p + i); hashLeaf ds.1 ds.2) ∘ (2 ^ c + ·))) =
      (List.range (2 ^ c)).map (fun i =>
        let ds := f ((p + 2 ^ c) + i); hashLeaf ds.1 ds.2) := by
      apply List.map_congr_left
      intro i _
      dsimp [Function.comp]
      have ha : p + (2 ^ c + i) = p + 2 ^ c + i := by omega
      rw [ha]
    rw [hr_eq]
    exact Decomp.split (ih p) (ih (p + 2 ^ c))

/-- Parse and hash runs left to right, starting at leaf position `pos`. A hidden
    run consumes one hash per block of its cover; a revealed run consumes one
    seed per block of its cover and one entry per leaf. -/
def parseRuns {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pos : Nat) :
    List (Bool × Nat) → List Seed → List Hash → List DigestRef →
      Option (ParseResult Hash DigestRef Seed)
  | [], seeds, hashes, entries =>
    some ⟨[], [], seeds, hashes, entries⟩
  | (true, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    if hashes.length < bs.length then none
    else
      match parseRuns ops resolve (pos + c) rest seeds (hashes.drop bs.length) entries with
      | none => none
      | some tail =>
        some { tail with blocks := bs.zip (hashes.take bs.length) ++ tail.blocks }
  | (false, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    if seeds.length < bs.length then none
    else if entries.length < c then none
    else
      let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight (bs.zip (seeds.take bs.length))
      let pairs := (entries.take c).zip salts
      let leafHashes := pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2)
      match parseRuns ops resolve (pos + c) rest (seeds.drop bs.length) hashes
          (entries.drop c) with
      | none => none
      | some tail =>
        some {
          tail with
          blocks := unitBlocks pos leafHashes ++ tail.blocks
          revealed := (unitBlocks pos pairs).map (fun x => (x.1.p, x.2.1, x.2.2)) ++ tail.revealed
        }

theorem parseRuns_validTiling {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (res : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve pos runs seeds hashes entries = some res) :
    ValidTiling pos (runsLen runs) (res.blocks.map Prod.fst) ∧
      ∀ idx r salt, (idx, r, salt) ∈ res.revealed →
        (⟨0, idx⟩, ops.hashLeaf (resolve r) salt) ∈ res.blocks := by
  induction runs generalizing pos seeds hashes entries res with
  | nil =>
    simp only [parseRuns, Option.some.injEq] at hp
    subst hp
    exact ⟨ValidTiling.nil pos, by intro _ _ _ hm; cases hm⟩
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp only [parseRuns] at hp
      split at hp
      · cases hp
      next hlen_ok =>
      cases hrec : parseRuns ops resolve (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) seeds _ entries tail hrec with ⟨ht_tail, hrev_tail⟩
        refine ⟨?_, fun idx r salt hm => List.mem_append_right _ (hrev_tail idx r salt hm)⟩
        simp only [List.map_append]
        have hzip_fst : ((cover pos c).zip (hashes.take (cover pos c).length)).map Prod.fst =
            cover pos c := by
          rw [List.map_fst_zip]
          simp [Nat.not_lt.mp hlen_ok]
        rw [hzip_fst]
        exact (cover_validTiling pos c).append ht_tail
    | false =>
      dsimp only [parseRuns] at hp
      split at hp
      · cases hp
      next hseeds_ok =>
      split at hp
      · cases hp
      next hent_ok =>
      cases hrec : parseRuns ops resolve (pos + c) rest (seeds.drop (cover pos c).length) hashes
          (entries.drop c) with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec, Option.some.injEq] at hp
        subst hp
        rcases ih (pos + c) _ hashes _ tail hrec with ⟨ht_tail, hrev_tail⟩
        have hbSeeds_len : (seeds.take (cover pos c).length).length = (cover pos c).length := by
          rw [List.length_take]; omega
        have hsalts_len := expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c
          (cover pos c) _ (cover_validTiling pos c) hbSeeds_len
        refine ⟨?_, ?_⟩
        · simp only [List.map_append]
          have hvt_cur := unitBlocks_validTiling pos
            (((entries.take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight
              ((cover pos c).zip (seeds.take (cover pos c).length)))).map
              (fun rs => ops.hashLeaf (resolve rs.1) rs.2))
          have hlen_cur : (((entries.take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight
              ((cover pos c).zip (seeds.take (cover pos c).length)))).map
              (fun rs => ops.hashLeaf (resolve rs.1) rs.2)).length = c := by
            simp only [List.length_map, List.length_zip, List.length_take, hsalts_len]
            omega
          rw [hlen_cur] at hvt_cur
          exact hvt_cur.append ht_tail
        · intro idx r salt hm
          simp only [List.mem_append] at hm
          rcases hm with hm_cur | hm_tail
          · rw [List.mem_map] at hm_cur
            rcases hm_cur with ⟨⟨blk, ⟨r', salt'⟩⟩, hblk_mem, heq_tr⟩
            simp only [Prod.mk.injEq] at heq_tr
            rcases heq_tr with ⟨rfl, rfl, rfl⟩
            rw [unitBlocks_mem_iff] at hblk_mem
            rcases hblk_mem with ⟨i, hi, rfl, hp_i⟩
            apply List.mem_append_left
            rw [unitBlocks_mem_iff]
            refine ⟨i, by rw [List.length_map]; exact hi, rfl, ?_⟩
            rw [List.getElem_map, ← hp_i]
          · exact List.mem_append_right _ (hrev_tail idx r salt hm_tail)

/-! ### Peak openings -/

/-- Opening of one peak: explicit runs tiling the peak, the seeds of revealed
    runs' covers, the hashes of hidden runs' covers, and revealed entries. -/
structure PeakOpening (Seed Hash DigestRef : Type) where
  runs    : List (Bool × Nat)
  seeds   : List Seed
  hashes  : List Hash
  entries : List DigestRef
  deriving Repr

/-- Verify one opening against peak `pk`, returning the peak root and the
    revealed `(index, ref, salt)` triples. No signature is involved. -/
def verifyOpening {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pk : Peak) (o : PeakOpening Seed Hash DigestRef) :
    Option (Hash × List (Nat × DigestRef × Seed)) :=
  if runsLen o.runs != 2 ^ pk.h then none
  else
    match parseRuns ops resolve pk.p o.runs o.seeds o.hashes o.entries with
    | none => none
    | some parsed =>
      if !parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty ||
          !parsed.remEntries.isEmpty then none
      else
        match feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
        | [(topH, root)] => if topH == pk.h then some (root, parsed.revealed) else none
        | _ => none

/-- Verify openings against peaks pairwise, collecting peak roots and revealed triples. -/
def verifyOpenings {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) :
    List Peak → List (PeakOpening Seed Hash DigestRef) →
      Option (List Hash × List (Nat × DigestRef × Seed))
  | [], [] => some ([], [])
  | pk :: pks, o :: os =>
    match verifyOpening ops resolve pk o, verifyOpenings ops resolve pks os with
    | some (r, rev), some (rs, revs) => some (r :: rs, rev ++ revs)
    | _, _ => none
  | _, _ => none

/-! ### Bagging the peaks -/

/-- Bag peak roots oldest first. `left` is an already-bagged prefix (the left
    fold); without one, the first root starts the bag. -/
def bagFrom {Hash : Type} (hashBag : Hash → Hash → Hash) : Option Hash → List Hash → Option Hash
  | none, [] => none
  | none, x :: xs => some (xs.foldl hashBag x)
  | some l, xs => some (xs.foldl hashBag l)

/-! ### Log proofs -/

/-- A proof for some commits of `author`'s log, against the one signature over
    the first `n` leaves. `left` bags the peaks before the first opening;
    `openings` open the remaining peaks in order. `redacted` marks a proof that
    may never be reunited. -/
structure LogProof (PubKey Seed Hash DigestRef Sig : Type) where
  author    : PubKey
  n         : Nat
  left      : Option Hash
  openings  : List (PeakOpening Seed Hash DigestRef)
  redacted  : Bool
  signature : Sig
  deriving Repr

/-- Exclusive upper bound `2^64` on unsigned 64-bit leaf counts. -/
def maxLeafBound : Nat := 1 <<< 64

theorem maxLeafBound_eq : maxLeafBound = 2 ^ 64 := by
  unfold maxLeafBound
  exact Nat.one_shiftLeft 64

/-- Stateless verification under `domain`: returns the bagged root and the
    revealed `(index, ref, salt)` triples. -/
def verifyLogDetail {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain)
    (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) :
    Option (Hash × List (Nat × DigestRef × Seed)) :=
  if !ops.validPub proof.author || !decide (proof.n < maxLeafBound) then none
  else
    let pks := peaks proof.n
    let j := pks.length - proof.openings.length
    if pks.length < proof.openings.length then none
    else if proof.left.isSome != decide (0 < j) then none
    else
      match verifyOpenings ops resolve (pks.drop j) proof.openings with
      | none => none
      | some (roots, revealed) =>
        if revealed.isEmpty then none
        else
          match bagFrom ops.hashBag proof.left roots with
          | none => none
          | some root =>
            if ops.verify proof.author (ops.hashSign domain root proof.n) proof.signature then
              some (root, revealed)
            else none

/-! ### Honest logs and soundness -/

/-- Honest root of the peak `pk` over leaves `(digest, salt) = leaf i`. -/
def peakRoot {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (leaf : Nat → Digest × Seed) (pk : Peak) : Hash :=
  treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode (buildTree leaf pk.h pk.p)

/-- Honest bagged root of the first `n` leaves. -/
def logRoot {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (leaf : Nat → Digest × Seed) (n : Nat) : Option Hash :=
  bagFrom ops.hashBag none ((peaks n).map (peakRoot ops leaf))

/-- Record of one honest signature: `author` signed the first `n` leaves of its
    log in `domain`, where leaf `i` blinds digest `(leaf i).1` with salt `(leaf i).2`. -/
structure SignedLog (Domain Digest Seed PubKey : Type) where
  domain : Domain
  author : PubKey
  n      : Nat
  leaf   : Nat → Digest × Seed

/-- Collision resistance of every hash role, plus EUF-CMA: every verifying
    signature is one an honest author produced over its log's root. -/
structure SoundCrypto {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (signedPool : List (SignedLog Domain Digest Seed PubKey)) : Prop where
  leaf_inj : ∀ d₁ s₁ d₂ s₂, ops.hashLeaf d₁ s₁ = ops.hashLeaf d₂ s₂ → d₁ = d₂ ∧ s₁ = s₂
  node_inj : ∀ a₁ b₁ a₂ b₂, ops.hashNode a₁ b₁ = ops.hashNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  bag_inj  : ∀ a₁ b₁ a₂ b₂, ops.hashBag a₁ b₁ = ops.hashBag a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  sign_inj : ∀ dom₁ r₁ n₁ dom₂ r₂ n₂,
    ops.hashSign dom₁ r₁ n₁ = ops.hashSign dom₂ r₂ n₂ → dom₁ = dom₂ ∧ r₁ = r₂ ∧ n₁ = n₂
  euf_cma  : ∀ author msg sig,
    ops.verify author msg sig = true →
      ∃ sl ∈ signedPool, sl.author = author ∧
        ∃ root, logRoot ops sl.leaf sl.n = some root ∧ msg = ops.hashSign sl.domain root sl.n

/-- An opening that verifies to a peak's honest root reveals only that peak's
    honest leaves, at indices inside the peak. -/
theorem verifyOpening_sound {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (hleaf : ∀ d₁ s₁ d₂ s₂, ops.hashLeaf d₁ s₁ = ops.hashLeaf d₂ s₂ → d₁ = d₂ ∧ s₁ = s₂)
    (hnode : ∀ a₁ b₁ a₂ b₂, ops.hashNode a₁ b₁ = ops.hashNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (resolve : DigestRef → Digest) (leaf : Nat → Digest × Seed)
    (pk : Peak) (hal : 2 ^ pk.h ∣ pk.p) (o : PeakOpening Seed Hash DigestRef)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hv : verifyOpening ops resolve pk o = some (root, revealed))
    (hroot : root = peakRoot ops leaf pk) :
    ∀ idx ref salt, (idx, ref, salt) ∈ revealed →
      (resolve ref, salt) = leaf idx ∧ pk.ContainsIndex idx := by
  unfold verifyOpening at hv
  split at hv
  · cases hv
  next hlen =>
  have hlen' : runsLen o.runs = 2 ^ pk.h := by simpa [bne_iff_ne] using hlen
  cases hp : parseRuns ops resolve pk.p o.runs o.seeds o.hashes o.entries with
  | none => simp [hp] at hv
  | some parsed =>
    simp only [hp] at hv
    split at hv
    · cases hv
    rcases parseRuns_validTiling ops resolve pk.p o.runs o.seeds o.hashes o.entries parsed hp with
      ⟨hvt, hrev_in⟩
    rw [hlen'] at hvt
    rcases validTiling_exists_eval ops.hashNode pk.h pk.p hal parsed.blocks hvt with
      ⟨evalRoot, hev, hfeed⟩
    simp only [hfeed, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl⟩
    intro idx ref salt hrev
    have hblk := hrev_in idx ref salt hrev
    rcases tilingEval_sound_against_tree (fun ds : Digest × Seed => ops.hashLeaf ds.1 ds.2)
      ops.hashNode hnode (buildTree leaf pk.h pk.p) hev hroot idx _ hblk with ⟨v, hv_mem, hv_eq⟩
    have hbounds := (hev.validTiling hal).mem_bounds
      (List.mem_map_of_mem (f := Prod.fst) hblk)
    dsimp [Peak.endExcl, Peak.size] at hbounds
    have hcanon := buildTree_leaf_mem leaf pk.h pk.p idx hbounds.2.1 (by omega)
    have hv_leaf := treeLeaves_unique_idx _ hv_mem hcanon
    subst hv_leaf
    rcases hleaf _ _ _ _ hv_eq with ⟨hd, hs⟩
    refine ⟨Prod.ext hd hs, ?_⟩
    dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size]
    omega

theorem verifyOpenings_length {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (pks : List Peak) (os : List (PeakOpening Seed Hash DigestRef))
    (roots : List Hash) (revealed : List (Nat × DigestRef × Seed))
    (hv : verifyOpenings ops resolve pks os = some (roots, revealed)) :
    roots.length = pks.length ∧ os.length = pks.length := by
  induction pks generalizing os roots revealed with
  | nil =>
    cases os with
    | nil =>
      simp only [verifyOpenings, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      simp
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
          rcases x with ⟨r, rev⟩
          rcases y with ⟨rs, revs⟩
          simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          rcases ih os rs revs h₂ with ⟨h₃, h₄⟩
          simp [h₃, h₄]

/-- Openings verified against peaks whose honest roots they reproduce reveal
    only honest leaves, at indices inside those peaks. -/
theorem verifyOpenings_sound {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (hleaf : ∀ d₁ s₁ d₂ s₂, ops.hashLeaf d₁ s₁ = ops.hashLeaf d₂ s₂ → d₁ = d₂ ∧ s₁ = s₂)
    (hnode : ∀ a₁ b₁ a₂ b₂, ops.hashNode a₁ b₁ = ops.hashNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (resolve : DigestRef → Digest) (leaf : Nat → Digest × Seed)
    (pks : List Peak) (hal : ∀ pk ∈ pks, 2 ^ pk.h ∣ pk.p)
    (os : List (PeakOpening Seed Hash DigestRef))
    (roots : List Hash) (revealed : List (Nat × DigestRef × Seed))
    (hv : verifyOpenings ops resolve pks os = some (roots, revealed))
    (hroots : roots = pks.map (peakRoot ops leaf)) :
    ∀ idx ref salt, (idx, ref, salt) ∈ revealed →
      (resolve ref, salt) = leaf idx ∧ ∃ pk ∈ pks, pk.ContainsIndex idx := by
  induction pks generalizing os roots revealed with
  | nil =>
    cases os with
    | nil =>
      simp only [verifyOpenings, Option.some.injEq, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      intro _ _ _ hm; cases hm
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
          rcases x with ⟨r, rev⟩
          rcases y with ⟨rs, revs⟩
          simp only [h₁, h₂, Option.some.injEq, Prod.mk.injEq] at hv
          rcases hv with ⟨rfl, rfl⟩
          simp only [List.map_cons, List.cons.injEq] at hroots
          intro idx ref salt hm
          rcases List.mem_append.mp hm with hm | hm
          · rcases verifyOpening_sound ops hleaf hnode resolve leaf pk
              (hal pk (List.mem_cons_self ..)) o r rev h₁ hroots.1 idx ref salt hm with ⟨h₃, h₄⟩
            exact ⟨h₃, pk, List.mem_cons_self .., h₄⟩
          · rcases ih (fun q hq => hal q (List.mem_cons_of_mem _ hq)) os rs revs h₂ hroots.2
              idx ref salt hm with ⟨h₃, q, hq, h₄⟩
            exact ⟨h₃, q, List.mem_cons_of_mem _ hq, h₄⟩

/-- Folding an injective binary operation from the right is injective in
    both the seed and the (equal-length) list. -/
theorem foldr_inj {α β : Type} (g : α → β → β)
    (hinj : ∀ x₁ y₁ x₂ y₂, g x₁ y₁ = g x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂) :
    ∀ (xs ys : List α) (a b : β), xs.length = ys.length →
      xs.foldr g a = ys.foldr g b → a = b ∧ xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys a b hlen h
    cases ys with
    | nil => exact ⟨h, rfl⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys a b hlen h
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.foldr_cons] at h
      rcases hinj _ _ _ _ h with ⟨rfl, h'⟩
      rcases ih ys a b (by simpa using hlen) h' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- Folding an injective binary operation from the left is injective in both
    the seed and the (equal-length) list. -/
theorem foldl_inj {α β : Type} (f : β → α → β)
    (hinj : ∀ a₁ x₁ a₂ x₂, f a₁ x₁ = f a₂ x₂ → a₁ = a₂ ∧ x₁ = x₂) :
    ∀ (xs ys : List α) (a b : β), xs.length = ys.length →
      xs.foldl f a = ys.foldl f b → a = b ∧ xs = ys := by
  intro xs ys a b hlen h
  rw [List.foldl_eq_foldr_reverse, List.foldl_eq_foldr_reverse] at h
  rcases foldr_inj (fun x y => f y x) (fun x₁ y₁ x₂ y₂ hxy => (hinj _ _ _ _ hxy).symm)
    xs.reverse ys.reverse a b (by simpa using hlen) h with ⟨h₁, h₂⟩
  exact ⟨h₁, List.reverse_inj.mp h₂⟩

/-- With an injective `hashBag`, a bag that starts from a left fold of the
    first `j` roots and continues with `roots` matches the full bag `hs` only
    when `roots` are exactly the last roots of `hs`. -/
theorem bagFrom_suffix {Hash : Type} (hashBag : Hash → Hash → Hash)
    (hinj : ∀ a₁ b₁ a₂ b₂, hashBag a₁ b₁ = hashBag a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (left : Option Hash) (roots hs : List Hash) (j : Nat)
    (hlen : j + roots.length = hs.length) (hleft : left.isSome = decide (0 < j))
    (root : Hash) (h₁ : bagFrom hashBag left roots = some root)
    (h₂ : bagFrom hashBag none hs = some root) :
    roots = hs.drop j := by
  cases left with
  | none =>
    have hj : j = 0 := by simp at hleft; omega
    subst hj
    cases roots with
    | nil => simp [bagFrom] at h₁
    | cons x xs =>
      cases hs with
      | nil => simp at hlen
      | cons y ys =>
        simp only [bagFrom, Option.some.injEq] at h₁ h₂
        rcases foldl_inj hashBag hinj xs ys x y (by simpa using hlen) (h₁.trans h₂.symm) with
          ⟨rfl, rfl⟩
        rfl
  | some l =>
    have hj : 0 < j := by simpa using hleft
    cases hs with
    | nil => simp at hlen; omega
    | cons y ys =>
      simp only [bagFrom, Option.some.injEq] at h₁ h₂
      rw [← List.take_append_drop (j - 1) ys, List.foldl_append] at h₂
      have hlen' : roots.length = (ys.drop (j - 1)).length := by
        simp only [List.length_drop]; simp at hlen; omega
      rcases foldl_inj hashBag hinj _ _ _ _ hlen' (h₁.trans h₂.symm) with ⟨_, hr⟩
      rw [hr]
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      simp

/-- **Authenticity, Domain Separation & Unforgeability:**
    If any untrusted `LogProof` verifies under `domain`, an honest signature
    `sl ∈ signedPool` by the same author, in the same domain, over the same
    leaf count exists, and every revealed `(index, ref, salt)` is exactly that
    log's honest digest and salt at an index below `n`. -/
theorem verifyLog_sound {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (signedPool : List (SignedLog Domain Digest Seed PubKey))
    (hsound : SoundCrypto ops signedPool)
    (domain : Domain)
    (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, revealed)) :
    ∃ sl ∈ signedPool,
      sl.domain = domain ∧ sl.author = proof.author ∧ sl.n = proof.n ∧
      ∀ idx ref salt, (idx, ref, salt) ∈ revealed →
        (resolve ref, salt) = sl.leaf idx ∧ idx < sl.n := by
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
    rcases pair with ⟨roots, rev⟩
    simp only [hops] at hv
    split at hv
    · cases hv
    cases hbag : bagFrom ops.hashBag proof.left roots with
    | none => simp [hbag] at hv
    | some bagRoot =>
      simp only [hbag] at hv
      split at hv
      · next hsig =>
        injection hv with hpair
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        rcases hsound.euf_cma _ _ _ hsig with ⟨sl, hmem, hauth, hr, hlogroot, hmsg⟩
        rcases hsound.sign_inj _ _ _ _ _ _ hmsg with ⟨hdom, hroot_eq, hn⟩
        refine ⟨sl, hmem, hdom.symm, hauth, hn.symm, ?_⟩
        subst hroot_eq
        let j := (peaks proof.n).length - proof.openings.length
        have hlen := verifyOpenings_length ops resolve _ _ _ _ hops
        have hleft' : proof.left.isSome = decide (0 < j) := by
          simpa [bne_iff_ne] using hleft
        have hroots : roots = ((peaks proof.n).map (peakRoot ops sl.leaf)).drop j := by
          refine bagFrom_suffix ops.hashBag hsound.bag_inj proof.left roots _ j ?_ hleft'
            bagRoot hbag ?_
          · rw [hlen.1, List.length_drop, List.length_map]; omega
          · rw [← hn] at hlogroot; exact hlogroot
        rw [← List.map_drop] at hroots
        have hal : ∀ pk ∈ (peaks proof.n).drop j, 2 ^ pk.h ∣ pk.p := fun pk hpk =>
          ((cover_validTiling 0 proof.n).mem_bounds (List.mem_of_mem_drop hpk)).1
        intro idx ref salt hrev
        rcases verifyOpenings_sound ops hsound.leaf_inj hsound.node_inj resolve sl.leaf _ hal
          _ _ _ hops hroots idx ref salt hrev with ⟨hleaf_eq, pk, hpk, hcont⟩
        refine ⟨hleaf_eq, ?_⟩
        have hb := (cover_validTiling 0 proof.n).mem_bounds (List.mem_of_mem_drop hpk)
        dsimp [Peak.ContainsIndex] at hcont
        rw [← hn]
        omega
      · cases hv

/-! ### Completeness of leaf-by-leaf openings -/

theorem cover_one (pos : Nat) : cover pos 1 = [⟨0, pos⟩] := by
  unfold cover
  simp only [Nat.one_ne_zero, ↓reduceIte, stepHeight, Nat.one_lt_two, Nat.pow_zero,
    Nat.sub_self, List.cons.injEq, true_and]
  unfold cover
  simp

/-- Leaf positions `q, q + 1, …, q + k - 1`. -/
def span (q k : Nat) : List Nat := (List.range k).map (q + ·)

theorem span_succ (q k : Nat) : span q (k + 1) = q :: span (q + 1) k := by
  simp only [span, List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map,
    List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, Nat.succ_eq_add_one]
  omega

theorem span_length (q k : Nat) : (span q k).length = k := by simp [span]

/-- Open peak `pk` leaf by leaf: every position is its own run, revealed (with
    its salt as a one-leaf seed) when `reveal` holds and hidden (with its leaf
    hash) otherwise. Entries are the digests themselves. -/
def unitOpening {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (leaf : Nat → Digest × Seed) (reveal : Nat → Bool) (pk : Peak) :
    PeakOpening Seed Hash Digest where
  runs    := (span pk.p (2 ^ pk.h)).map (fun i => (!reveal i, 1))
  seeds   := ((span pk.p (2 ^ pk.h)).filter reveal).map (fun i => (leaf i).2)
  hashes  := ((span pk.p (2 ^ pk.h)).filter (fun i => !reveal i)).map
    (fun i => ops.hashLeaf (leaf i).1 (leaf i).2)
  entries := ((span pk.p (2 ^ pk.h)).filter reveal).map (fun i => (leaf i).1)

theorem parseRuns_units {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (leaf : Nat → Digest × Seed) (reveal : Nat → Bool) (q k : Nat)
    (S : List Seed) (H : List Hash) (E : List Digest) :
    parseRuns ops id q ((span q k).map (fun i => (!reveal i, 1)))
      ((((span q k).filter reveal).map (fun i => (leaf i).2)) ++ S)
      ((((span q k).filter (fun i => !reveal i)).map
        (fun i => ops.hashLeaf (leaf i).1 (leaf i).2)) ++ H)
      ((((span q k).filter reveal).map (fun i => (leaf i).1)) ++ E) =
    some { blocks := unitBlocks q ((span q k).map (fun i => ops.hashLeaf (leaf i).1 (leaf i).2))
           revealed := ((span q k).filter reveal).map (fun i => (i, (leaf i).1, (leaf i).2))
           remSeeds := S, remHashes := H, remEntries := E } := by
  induction k generalizing q with
  | zero => simp [span, parseRuns, unitBlocks]
  | succ k ih =>
    rw [span_succ]
    cases hr : reveal q <;>
      simp [hr, parseRuns, cover_one, expandBlockSeeds, streamBlockSalts,
        unitBlocks, ih]

theorem runsLen_units (xs : List Nat) (b : Nat → Bool) :
    runsLen (xs.map (fun i => (b i, 1))) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [runsLen, List.map_cons, List.foldr_cons, List.length_cons] at ih ⊢
    omega

/-- A leaf-by-leaf opening of an aligned peak verifies to the peak's honest
    root and reveals exactly the selected positions, in order. -/
theorem verifyOpening_unit {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (leaf : Nat → Digest × Seed) (reveal : Nat → Bool) (pk : Peak) :
    verifyOpening ops id pk (unitOpening ops leaf reveal pk) =
      some (peakRoot ops leaf pk,
        ((span pk.p (2 ^ pk.h)).filter reveal).map (fun i => (i, (leaf i).1, (leaf i).2))) := by
  have hparse := parseRuns_units ops leaf reveal pk.p (2 ^ pk.h) [] [] []
  simp only [List.append_nil] at hparse
  have hdecomp := feedBlocks_decomp_nil (fun ds : Digest × Seed => ops.hashLeaf ds.1 ds.2)
    ops.hashNode (unitBlocks_decomp_buildTree ops.hashLeaf ops.hashNode leaf pk.h pk.p)
  have hspan : (span pk.p (2 ^ pk.h)).map (fun i => ops.hashLeaf (leaf i).1 (leaf i).2) =
      (List.range (2 ^ pk.h)).map (fun i =>
        let ds := leaf (pk.p + i)
        ops.hashLeaf ds.1 ds.2) := by
    simp [span, List.map_map, Function.comp]
  unfold verifyOpening unitOpening
  simp only [runsLen_units, span_length, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [hparse]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [hspan, hdecomp]
  simp [peakRoot]

/-- A log proof for the first `n` leaves that opens every peak leaf by leaf,
    revealing the positions selected by `reveal`. -/
def unitLogProof {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (author : PubKey) (leaf : Nat → Digest × Seed) (n : Nat) (reveal : Nat → Bool)
    (redacted : Bool) (sig : Sig) : LogProof PubKey Seed Hash Digest Sig where
  author    := author
  n         := n
  left      := none
  openings  := (peaks n).map (unitOpening ops leaf reveal)
  redacted  := redacted
  signature := sig

theorem span_add (q a b : Nat) : span q (a + b) = span q a ++ span (q + a) b := by
  simp only [span, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  omega

theorem validTiling_span {pos rem : Nat} {bs : List Peak} (ht : ValidTiling pos rem bs) :
    bs.flatMap (fun pk => span pk.p (2 ^ pk.h)) = span pos rem := by
  induction ht with
  | nil _ => simp [span]
  | @cons p r b rest hp _ hle _ ih =>
    rw [List.flatMap_cons, ih, hp]
    have hsplit : r = b.size + (r - b.size) := by omega
    conv => rhs; rw [hsplit]
    rw [span_add]
    rfl

theorem flatMap_filter_map {α β γ : Type} (xs : List α) (f : α → List β) (p : β → Bool)
    (g : β → γ) :
    xs.flatMap (fun x => ((f x).filter p).map g) = ((xs.flatMap f).filter p).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem verifyOpenings_unit {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (leaf : Nat → Digest × Seed) (reveal : Nat → Bool) (pks : List Peak) :
    verifyOpenings ops id pks (pks.map (unitOpening ops leaf reveal)) =
      some (pks.map (peakRoot ops leaf),
        pks.flatMap (fun pk =>
          ((span pk.p (2 ^ pk.h)).filter reveal).map (fun i => (i, (leaf i).1, (leaf i).2)))) := by
  induction pks with
  | nil => rfl
  | cons pk pks ih => simp [verifyOpenings, verifyOpening_unit, ih]

/-- **Completeness:** a leaf-by-leaf log proof revealing at least one leaf
    verifies whenever its signature is valid over the honest root, and it
    reveals exactly the selected leaves in order. -/
theorem verifyLog_unit {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) (hpub : ops.validPub author = true)
    (leaf : Nat → Digest × Seed) (n : Nat) (hn : n < 2 ^ 64)
    (reveal : Nat → Bool) (hsel : ∃ i < n, reveal i = true)
    (redacted : Bool) (sig : Sig) (root : Hash)
    (hroot : logRoot ops leaf n = some root)
    (hsig : ops.verify author (ops.hashSign domain root n) sig = true) :
    verifyLogDetail ops domain (unitLogProof ops author leaf n reveal redacted sig) id =
      some (root, ((span 0 n).filter reveal).map (fun i => (i, (leaf i).1, (leaf i).2))) := by
  have hall := verifyOpenings_unit ops leaf reveal (peaks n)
  rw [flatMap_filter_map, show peaks n = cover 0 n from rfl,
    validTiling_span (cover_validTiling 0 n)] at hall
  rw [show cover 0 n = peaks n from rfl] at hall
  have hne : (((span 0 n).filter reveal).map (fun i => (i, (leaf i).1, (leaf i).2))).isEmpty =
      false := by
    rcases hsel with ⟨i, hi, hri⟩
    have hmem : i ∈ (span 0 n).filter reveal := by
      simp [span, List.mem_filter, hi, hri]
    cases hl : (span 0 n).filter reveal with
    | nil => rw [hl] at hmem; cases hmem
    | cons _ _ => rfl
  unfold verifyLogDetail unitLogProof
  simp only [hpub, maxLeafBound_eq, hn, decide_true, Bool.not_true, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, List.length_map, Nat.sub_self, Nat.lt_irrefl,
    List.drop_zero, Option.isSome_none, decide_false, bne_self_eq_false]
  rw [hall]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  unfold logRoot at hroot
  rw [hroot]
  simp [hsig]

end TwinPeaks
