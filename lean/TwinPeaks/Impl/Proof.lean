/-
  \`PeakProof\`, domain-separated §5 stateless single-pass verification, completeness of
  full/reunited peaks (§4.2, §8.2), and collision-resistant + EUF-CMA soundness (§9.1).
-/
import TwinPeaks.Impl.GGM
import TwinPeaks.Impl.Merkle

namespace TwinPeaks

/-- Abstract cryptographic operations (§2), including application \`Domain\` separation on \`hashSign\`. -/
structure CryptoOps (Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type) where
  hashLeaf : Digest → Seed → Hash
  hashNode : Hash → Hash → Hash
  hashSign : Domain → Hash → SeqId → Nat → Nat → Hash
  hashSeq  : Seed → SeqId
  ggmLeft  : Seed → Nat → Nat → Seed
  ggmRight : Seed → Nat → Nat → Seed
  pubOf    : PrivKey → PubKey
  validPub : PubKey → Bool
  sign     : PrivKey → Hash → Sig
  verify   : PubKey → Hash → Sig → Bool

/-- Standard correctness of \`sign\` / \`verify\` for valid keypairs. -/
structure LawfulCrypto {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) : Prop where
  valid_pubOf : ∀ sk, ops.validPub (ops.pubOf sk) = true
  verify_sign : ∀ sk msg, ops.verify (ops.pubOf sk) msg (ops.sign sk msg) = true

/-- Logical \`PeakProof\` structure (§4.1). -/
structure PeakProof (PubKey SeqId Seed Hash DigestRef Sig : Type) where
  author      : PubKey
  seqId       : SeqId
  height      : Nat
  start       : Nat
  firstHidden : Bool
  runLengths  : List Nat
  wideSeeds   : Bool
  seeds       : List Seed
  hashes      : List Hash
  entries     : List DigestRef
  signature   : Sig
  deriving Repr

/-- Expand \`(firstHidden, runLengths)\` into alternating \`(isHidden, length)\` runs. -/
def expandRuns : Bool → List Nat → List (Bool × Nat)
  | _, [] => []
  | isHid, c :: cs => (isHid, c) :: expandRuns (!isHid) cs

def sumLengths : List Nat → Nat
  | [] => 0
  | c :: cs => c + sumLengths cs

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

/-- Derive (\`wide_seeds = true\`) or consume (\`wide_seeds = false\`) block seeds for a revealed run. -/
def obtainBlockSeeds {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (height start : Nat) (wideRoot : Option Seed)
    (bs : List Peak) (seeds : List Seed) : Option (List Seed × List Seed) :=
  match wideRoot with
  | some sRoot =>
    some (bs.map (fun b => deriveSubseed ggmLeft ggmRight height start sRoot b.h b.p), seeds)
  | none =>
    if seeds.length < bs.length then none
    else some (seeds.take bs.length, seeds.drop bs.length)

theorem obtainBlockSeeds_length {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (height start : Nat) (wideRoot : Option Seed)
    (bs : List Peak) (seeds bSeeds remSeeds : List Seed)
    (h : obtainBlockSeeds ggmLeft ggmRight height start wideRoot bs seeds =
      some (bSeeds, remSeeds)) :
    bSeeds.length = bs.length := by
  unfold obtainBlockSeeds at h
  cases wideRoot with
  | some sRoot =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, List.length_map]
  | none =>
    by_cases hlt : seeds.length < bs.length
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.length_take]
      omega

/-- Parse and hash all runs of a \`PeakProof\` left-to-right (§5 Step 5). -/
def parseRuns {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (height start : Nat)
    (wideRoot : Option Seed)
    (pos : Nat) :
    List (Bool × Nat) → List Seed → List Hash → List DigestRef →
      Option (ParseResult Hash DigestRef Seed)
  | [], seeds, hashes, entries =>
    some ⟨[], [], seeds, hashes, entries⟩
  | (true, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    if hashes.length < bs.length then none
    else
      let curHashes := hashes.take bs.length
      let remHashes := hashes.drop bs.length
      let curBlocks := bs.zip curHashes
      match parseRuns ops resolve height start wideRoot (pos + c) rest seeds remHashes entries with
      | none => none
      | some tail =>
        some { tail with blocks := curBlocks ++ tail.blocks }
  | (false, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    match obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot bs seeds with
    | none => none
    | some (bSeeds, remSeeds) =>
      if entries.length < c then none
      else
        let curEntries := entries.take c
        let remEntries := entries.drop c
        let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight (bs.zip bSeeds)
        let pairs := curEntries.zip salts
        let leafHashes := pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2)
        let curBlocks := unitBlocks pos leafHashes
        let curRevealed := (unitBlocks pos pairs).map (fun x => (x.1.p, x.2.1, x.2.2))
        match parseRuns ops resolve height start wideRoot (pos + c)
            rest remSeeds hashes remEntries with
        | none => none
        | some tail =>
          some {
            tail with
            blocks := curBlocks ++ tail.blocks
            revealed := curRevealed ++ tail.revealed
          }

/-- Exclusive upper bound \`2^64\` (\`1 <<< 64\`) on unsigned 64-bit leaf indices (§1, §5 Step 2). -/
def maxLeafBound : Nat := 1 <<< 64

theorem maxLeafBound_eq : maxLeafBound = 2 ^ 64 := by
  unfold maxLeafBound
  exact Nat.one_shiftLeft 64

/-- Steps 1–3 of §5 Stateless Verification (public key, peak alignment/bounds, and runs). -/
def headerChecksOk {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : Bool :=
  ops.validPub proof.author &&
  decide (proof.height < 64) &&
  (proof.start % (2 ^ proof.height) == 0) &&
  decide (proof.start + 2 ^ proof.height < maxLeafBound) &&
  !proof.runLengths.isEmpty &&
  proof.runLengths.all (fun c => decide (1 ≤ c)) &&
  (sumLengths proof.runLengths == 2 ^ proof.height) &&
  !proof.entries.isEmpty

theorem headerChecksOk_unpack {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (h : headerChecksOk ops proof = true) :
    ops.validPub proof.author = true ∧
    proof.height < 64 ∧
    (2 ^ proof.height ∣ proof.start) ∧
    proof.start + 2 ^ proof.height < 2 ^ 64 ∧
    sumLengths proof.runLengths = 2 ^ proof.height := by
  unfold headerChecksOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, _⟩, h7⟩, _⟩
  rw [maxLeafBound_eq] at h4
  exact ⟨h1, h2, Nat.dvd_of_mod_eq_zero h3, h4, h7⟩

/-- Exact §5 Stateless Verification of a \`PeakProof\` under \`domain\` (returning the verified
    Merkle root and revealed \`(index, ref, salt)\` triples when valid). -/
def verifyProofDetail {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) :
    Option (Hash × List (Nat × DigestRef × Seed)) :=
  if !headerChecksOk ops proof then none
  else
    let optWide : Option (Option Seed × List Seed) :=
      if proof.wideSeeds then
        match proof.seeds with
        | [sRoot] => some (some sRoot, [])
        | _ => none
      else
        some (none, proof.seeds)
    match optWide with
    | none => none
    | some (wideRoot, initSeeds) =>
      let runs := expandRuns proof.firstHidden proof.runLengths
      match parseRuns ops resolve proof.height proof.start wideRoot
          proof.start runs initSeeds proof.hashes proof.entries with
      | none => none
      | some parsed =>
        if !parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty then
          none
        else
          let finalStack := feedBlocks ops.hashNode []
            (parsed.blocks.map fun bh => (bh.1.h, bh.2))
          match finalStack with
          | [(topH, root)] =>
            if topH == proof.height &&
               ops.verify proof.author
                 (ops.hashSign domain root proof.seqId proof.height proof.start)
                 proof.signature then
              some (root, parsed.revealed)
            else none
          | _ => none

/-- Boolean §5 stateless verifier under \`domain\`. -/
def verifyProof {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) : Bool :=
  (verifyProofDetail ops domain proof resolve).isSome

/-! ### Core Lemmas on \`parseRuns\` -/

theorem sumLengths_expandRuns (isHid : Bool) (ls : List Nat) :
    (expandRuns isHid ls).foldr (fun rc acc => rc.2 + acc) 0 = sumLengths ls := by
  induction ls generalizing isHid with
  | nil => rfl
  | cons c cs ih =>
    simp [expandRuns, sumLengths, ih (!isHid)]

theorem parseRuns_validTiling {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (res : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve height start wideRoot pos runs seeds hashes entries = some res) :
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
        cases hrec : parseRuns ops resolve height start wideRoot (pos + c)
            rest seeds (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec] at hp
          injection hp with hres
          subst hres
          rcases ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec with
            ⟨ht_tail, hrev_tail⟩
          refine ⟨?_, ?_⟩
          · simp only [List.map_append]
            have hzip_fst : ((cover pos c).zip (hashes.take (cover pos c).length)).map Prod.fst =
                cover pos c := by
              rw [List.map_fst_zip]
              simp [Nat.not_lt.mp hlen_ok]
            rw [hzip_fst]
            exact (cover_validTiling pos c).append ht_tail
          · intro idx r salt hm
            exact List.mem_append_right _ (hrev_tail idx r salt hm)
    | false =>
      dsimp [parseRuns] at hp
      cases hopt : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot
          (cover pos c) seeds with
      | none => simp [hopt] at hp
      | some seedPair =>
        rcases seedPair with ⟨bSeeds, remSeeds⟩
        simp only [hopt] at hp
        have hbSeeds_len : bSeeds.length = (cover pos c).length :=
          obtainBlockSeeds_length _ _ _ _ _ _ _ _ _ hopt
        split at hp
        · cases hp
        · next hent_ok =>
          cases hrec : parseRuns ops resolve height start wideRoot (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with hres
            subst hres
            rcases ih (pos + c) remSeeds hashes (entries.drop c) tail hrec with
              ⟨ht_tail, hrev_tail⟩
            let curEntries := entries.take c
            let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)
            have hcur_len : curEntries.length = c := by
              dsimp [curEntries]; rw [List.length_take]; omega
            have hsalts_len : salts.length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c
                (cover pos c) bSeeds (cover_validTiling pos c) hbSeeds_len
            let pairs := curEntries.zip salts
            have hpairs_len : pairs.length = c := by
              dsimp [pairs]; simp [hcur_len, hsalts_len]
            let leafHashes := pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2)
            have hleaf_len : leafHashes.length = c := by
              dsimp [leafHashes]; rw [List.length_map, hpairs_len]
            refine ⟨?_, ?_⟩
            · simp only [List.map_append]
              have hvt_cur := unitBlocks_validTiling pos leafHashes
              rw [hleaf_len] at hvt_cur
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

/-! ### Cryptographic Soundness / Unforgeability Theorem (§9.1) -/

/-- Record of an honest peak signed by \`author\` under \`(domain, seqId, height, start)\`. -/
structure SignedPeak (Domain Digest Seed SeqId PubKey : Type) where
  domain  : Domain
  author  : PubKey
  seqId   : SeqId
  height  : Nat
  start   : Nat
  sRoot   : Seed
  digests : Nat → Digest

/-- Cryptographic collision-resistance + EUF-CMA assumptions (§9.1). -/
structure SoundCrypto {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (signedPool : List (SignedPeak Domain Digest Seed SeqId PubKey)) : Prop where
  leaf_inj : ∀ d₁ s₁ d₂ s₂, ops.hashLeaf d₁ s₁ = ops.hashLeaf d₂ s₂ → d₁ = d₂ ∧ s₁ = s₂
  node_inj : ∀ a₁ b₁ a₂ b₂, ops.hashNode a₁ b₁ = ops.hashNode a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂
  sign_inj : ∀ dom₁ r₁ id₁ h₁ p₁ dom₂ r₂ id₂ h₂ p₂,
    ops.hashSign dom₁ r₁ id₁ h₁ p₁ = ops.hashSign dom₂ r₂ id₂ h₂ p₂ →
      dom₁ = dom₂ ∧ r₁ = r₂ ∧ id₁ = id₂ ∧ h₁ = h₂ ∧ p₁ = p₂
  euf_cma  : ∀ author msg sig,
    ops.verify author msg sig = true →
      ∃ sm ∈ signedPool,
        sm.author = author ∧
        let honestTree := buildTree
          (fun idx => (sm.digests idx,
            deriveSubseed ops.ggmLeft ops.ggmRight sm.height sm.start sm.sRoot 0 idx))
          sm.height sm.start
        let honestRoot := treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode honestTree
        msg = ops.hashSign sm.domain honestRoot sm.seqId sm.height sm.start

/-- **Main Authenticity, Domain-Separation & Unforgeability Theorem (§9.1):**
    If *any* untrusted \`PeakProof\` passes \`verifyProofDetail\` under \`domain\`, then
    \`(domain, author, seqId, height, start)\` matches a genuinely signed peak \`sm ∈ signedPool\`
    — ruling out cross-protocol replay, height confusion, position shift, and cross-sequence
    replay — AND every revealed \`(idx, ref, salt)\` resolves to the exact honest digest
    \`sm.digests idx\` and exact honest blinding salt at \`idx\`! -/
theorem verifyProof_sound {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (signedPool : List (SignedPeak Domain Digest Seed SeqId PubKey))
    (hsound : SoundCrypto ops signedPool)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest)
    (root : Hash) (revealed : List (Nat × DigestRef × Seed))
    (hv : verifyProofDetail ops domain proof resolve = some (root, revealed)) :
    ∃ sm ∈ signedPool,
      sm.domain = domain ∧
      sm.author = proof.author ∧
      sm.seqId = proof.seqId ∧
      sm.height = proof.height ∧
      sm.start = proof.start ∧
      ∀ idx ref salt, (idx, ref, salt) ∈ revealed →
        resolve ref = sm.digests idx ∧
        salt = deriveSubseed ops.ggmLeft ops.ggmRight sm.height sm.start sm.sRoot 0 idx := by
  unfold verifyProofDetail at hv
  split at hv; · cases hv
  next hnot_hdr =>
    have hhdr : headerChecksOk ops proof = true := by
      cases hb : headerChecksOk ops proof <;> simp [hb] at hnot_hdr <;> rfl
    rcases headerChecksOk_unpack ops proof hhdr with ⟨_, _, hdvd, _, hsum⟩
    cases hopt : (if proof.wideSeeds then
          match proof.seeds with
          | [sRoot] => some (some sRoot, ([] : List Seed))
          | _ => none
        else some (none, proof.seeds)) with
      | none => simp [hopt] at hv
      | some widePair =>
        rcases widePair with ⟨wideRoot, initSeeds⟩
        simp only [hopt] at hv
        cases hp : parseRuns ops resolve proof.height proof.start wideRoot
            proof.start (expandRuns proof.firstHidden proof.runLengths)
            initSeeds proof.hashes proof.entries with
        | none => simp [hp] at hv
        | some parsed =>
          simp only [hp] at hv
          split at hv; · cases hv
          rcases parseRuns_validTiling ops resolve proof.height proof.start wideRoot
            proof.start (expandRuns proof.firstHidden proof.runLengths)
            initSeeds proof.hashes proof.entries parsed hp with ⟨hvt, hrev_in_blocks⟩
          rw [sumLengths_expandRuns, hsum] at hvt
          rcases validTiling_exists_eval ops.hashNode proof.height proof.start hdvd
            parsed.blocks hvt with ⟨evalRoot, hev, hfeed_eq⟩
          simp only [hfeed_eq] at hv
          split at hv
          · next hcheck =>
            injection hv with hpair
            rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
            rcases hcheck with ⟨_, hsig_ok⟩
            rcases hsound.euf_cma proof.author _ proof.signature hsig_ok with
              ⟨sm, hsm_mem, hsm_auth, hmsg_eq⟩
            rcases hsound.sign_inj _ _ _ _ _ _ _ _ _ _ hmsg_eq with
              ⟨hdom_eq, hroot_eq, hseq_eq, hh_eq, hp_eq⟩
            refine ⟨sm, hsm_mem, hdom_eq.symm, hsm_auth, hseq_eq.symm, hh_eq.symm, hp_eq.symm, ?_⟩
            intro idx ref salt hrev
            have hblk := hrev_in_blocks idx ref salt hrev
            rw [hh_eq, hp_eq] at hev hdvd
            let honestTree := buildTree
              (fun i => (sm.digests i,
                deriveSubseed ops.ggmLeft ops.ggmRight sm.height sm.start sm.sRoot 0 i))
              sm.height sm.start
            rcases tilingEval_sound_against_tree
              (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode hsound.node_inj
              honestTree hev hroot_eq idx (ops.hashLeaf (resolve ref) salt) hblk with
              ⟨⟨dHon, sHon⟩, hmem_leaves, hleaf_eq⟩
            have hmem_fst : (⟨0, idx⟩ : Peak) ∈ parsed.blocks.map Prod.fst :=
              List.mem_map_of_mem (f := Prod.fst) hblk
            have hbounds_blk := (hev.validTiling hdvd).mem_bounds hmem_fst
            dsimp [Peak.endExcl, Peak.size] at hbounds_blk
            have hcanon_mem := buildTree_leaf_mem
              (fun i => (sm.digests i,
                deriveSubseed ops.ggmLeft ops.ggmRight sm.height sm.start sm.sRoot 0 i))
              sm.height sm.start idx hbounds_blk.2.1 (by omega)
            have hpair_eq := treeLeaves_unique_idx honestTree hmem_leaves hcanon_mem
            rcases Prod.mk.inj hpair_eq with ⟨rfl, rfl⟩
            exact hsound.leaf_inj _ _ _ _ hleaf_eq
          · cases hv

/-! ### Full-Peak & Reunited-Peak Completeness (§4.2, §8.2) -/

/-- Construct a canonical 80-octet Full-Peak proof (\`wide_seeds = true\`, \`hashes = []\`) (§4.2). -/
def mkFullPeakProof {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (author : PubKey) (seqId : SeqId) (height start : Nat)
    (sRoot : Seed) (entries : List DigestRef) (signature : Sig) :
    PeakProof PubKey SeqId Seed Hash DigestRef Sig where
  author      := author
  seqId       := seqId
  height      := height
  start       := start
  firstHidden := false
  runLengths  := [2 ^ height]
  wideSeeds   := true
  seeds       := [sRoot]
  hashes      := []
  entries     := entries
  signature   := signature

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

/-- Keyless verification lemma: ANY \`mkFullPeakProof\` whose \`signature\` verifies over
    \`hashSign domain root seqId height start\` passes \`verifyProof\`! -/
theorem mkFullPeakProof_verifies_of_sig {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (author : PubKey) (hpub_ok : ops.validPub author = true)
    (seqId : SeqId) (height start : Nat)
    (hh_lt : height < 64) (hdvd : 2 ^ height ∣ start)
    (hub : start + 2 ^ height < 2 ^ 64)
    (sRoot : Seed) (digests : List Digest) (hlen : digests.length = 2 ^ height)
    (sig : Sig)
    (hsig_ok :
      let f : Nat → Digest × Seed := fun idx =>
        if h : idx - start < digests.length then
          (digests[idx - start],
            deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot 0 idx)
        else
          (digests[0]'(by rw [hlen]; exact Nat.two_pow_pos height), sRoot)
      let root := treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
        (buildTree f height start)
      ops.verify author (ops.hashSign domain root seqId height start) sig = true) :
    let getDigest : Fin digests.length → Digest := fun i => digests[i]
    let entries : List (Fin digests.length) := List.finRange digests.length
    let proof := mkFullPeakProof (Hash := Hash) author seqId height start sRoot entries sig
    verifyProof ops domain proof getDigest = true := by
  intro getDigest entries proof
  unfold verifyProof verifyProofDetail
  have hpow_pos : 0 < 2 ^ height := Nat.two_pow_pos height
  have hent_ne : proof.entries.isEmpty = false := by
    dsimp [proof, mkFullPeakProof, entries]
    cases hd : List.finRange digests.length with
    | nil =>
      have h0 := congrArg List.length hd
      simp [hlen] at h0
    | cons _ _ => rfl
  have hhdr : headerChecksOk ops proof = true := by
    unfold headerChecksOk
    have hmod : proof.start % (2 ^ proof.height) = 0 :=
      Nat.mod_eq_zero_of_dvd hdvd
    have hub' : start + 2 ^ height < maxLeafBound := by
      rw [maxLeafBound_eq]; exact hub
    have h1le : decide (1 ≤ 2 ^ height) = true := decide_eq_true (by omega)
    dsimp only [proof, mkFullPeakProof, sumLengths] at hent_ne hmod ⊢
    simp only [hpub_ok, hh_lt, decide_true, hmod, beq_self_eq_true, hub', hent_ne,
      List.isEmpty_cons, Bool.not_false, List.all_cons, List.all_nil, h1le, Nat.add_zero,
      Bool.and_self]
  rw [hhdr]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [proof, mkFullPeakProof]
  simp only [↓reduceIte]
  dsimp [expandRuns, parseRuns, obtainBlockSeeds]
  have hcov : cover start (2 ^ height) = [⟨height, start⟩] :=
    cover_aligned_block ⟨height, start⟩ hdvd
  rw [hcov]
  have hent_len : entries.length = 2 ^ height := by
    dsimp [entries]; rw [List.length_finRange, hlen]
  have hnot_lt : ¬ (entries.length < 2 ^ height) := by omega
  simp only [hnot_lt, ↓reduceIte, List.map_cons, List.map_nil]
  have hself_seed :
      deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot height start = sRoot := by
    rw [deriveSubseed.eq_def]; simp
  rw [hself_seed]
  have hzip_one : ([⟨height, start⟩] : List Peak).zip [sRoot] = [(⟨height, start⟩, sRoot)] := rfl
  rw [hzip_one]
  dsimp [expandBlockSeeds]
  simp only [List.append_nil]
  have htake_ent : entries.take (2 ^ height) = entries :=
    List.take_of_length_le (by omega)
  have hdrop_ent : entries.drop (2 ^ height) = [] :=
    List.drop_eq_nil_of_le (by omega)
  rw [htake_ent, hdrop_ent]
  simp only [List.isEmpty_nil, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  let f : Nat → Digest × Seed := fun idx =>
    if h : idx - start < digests.length then
      (digests[idx - start],
        deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot 0 idx)
    else
      (digests[0]'(by rw [hlen]; exact hpow_pos), sRoot)
  have hleaves_eq :
      (entries.zip (streamBlockSalts ops.ggmLeft ops.ggmRight height start sRoot)).map
          (fun rs => ops.hashLeaf (getDigest rs.1) rs.2) =
        (List.range (2 ^ height)).map (fun i =>
          let ds := f (start + i); ops.hashLeaf ds.1 ds.2) := by
    apply List.ext_getElem
    · simp [entries, streamBlockSalts_length, hlen]
    · intro i hi₁ hi₂
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range]
      have hi_lt : i < 2 ^ height := by simp at hi₂; exact hi₂
      have hi_dig : i < digests.length := by rw [hlen]; exact hi_lt
      have hent_i : entries[i]'(by rw [hent_len]; exact hi_lt) = ⟨i, hi_dig⟩ := by
        dsimp [entries]; simp
      have hsalt_i := streamBlockSalts_getElem ops.ggmLeft ops.ggmRight height start sRoot i hi_lt
      rw [hent_i, hsalt_i]
      dsimp [getDigest, f]
      have hsub : start + i - start = i := by omega
      simp [hsub, hi_dig]
  rw [hleaves_eq]
  have hdecomp := unitBlocks_decomp_buildTree ops.hashLeaf ops.hashNode f height start
  have hfeed := feedBlocks_decomp_nil (fun (ds : Digest × Seed) => ops.hashLeaf ds.1 ds.2) ops.hashNode hdecomp
  rw [hfeed]
  simp only [beq_self_eq_true, Bool.true_and]
  have hsig_ok' : ops.verify author
      (ops.hashSign domain (treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
        (buildTree f height start)) seqId height start) sig = true := hsig_ok
  rw [hsig_ok']
  rfl

/-- **Full-Peak Completeness Theorem (§4.2):** An honestly signed full peak always verifies. -/
theorem fullPeakProof_verifies {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (domain : Domain)
    (sk : PrivKey) (seqId : SeqId) (height start : Nat)
    (hh_lt : height < 64) (hdvd : 2 ^ height ∣ start)
    (hub : start + 2 ^ height < 2 ^ 64)
    (sRoot : Seed) (digests : List Digest) (hlen : digests.length = 2 ^ height) :
    let getDigest : Fin digests.length → Digest := fun i => digests[i]
    let entries : List (Fin digests.length) := List.finRange digests.length
    let f : Nat → Digest × Seed := fun idx =>
      if h : idx - start < digests.length then
        (digests[idx - start],
          deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot 0 idx)
      else
        (digests[0]'(by rw [hlen]; exact Nat.two_pow_pos height), sRoot)
    let root := treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
      (buildTree f height start)
    let sig := ops.sign sk (ops.hashSign domain root seqId height start)
    let proof := mkFullPeakProof (Hash := Hash) (ops.pubOf sk) seqId height start
      sRoot entries sig
    verifyProof ops domain proof getDigest = true := by
  exact mkFullPeakProof_verifies_of_sig ops domain (ops.pubOf sk) (hlawful.valid_pubOf sk)
    seqId height start hh_lt hdvd hub sRoot digests hlen _ (hlawful.verify_sign sk _)

theorem buildTree_congr_range {L : Type} (f₁ f₂ : Nat → L) (h p : Nat)
    (heq : ∀ idx, p ≤ idx → idx < p + 2 ^ h → f₁ idx = f₂ idx) :
    buildTree f₁ h p = buildTree f₂ h p := by
  induction h generalizing p with
  | zero =>
    dsimp [buildTree]
    rw [heq p (Nat.le_refl _) (by simp)]
  | succ c ih =>
    dsimp [buildTree]
    have hl := ih p (fun idx hlo hhi => heq idx hlo (by rw [Nat.pow_succ]; omega))
    have hr := ih (p + 2 ^ c) (fun idx hlo hhi =>
      heq idx (by omega) (by rw [Nat.pow_succ]; omega))
    rw [hl, hr]

/-- **Keyless Boundary-Slice Reunification Theorem (§8.2 Step 1):**
    Given *any* verified boundary-sliced proof (\`wideSeeds = true\`) for peak \`(height, start)\`
    whose root seed is \`sRoot\` and whose full \`2^height\` leaf digests have been gathered across
    constituent fragments, a third-party compactor **without any private key** can reunite them
    into a single 80-octet \`mkFullPeakProof\` that is guaranteed to pass \`verifyProof\`! -/
theorem reunitePeak_verifies {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (signedPool : List (SignedPeak Domain Digest Seed SeqId PubKey))
    (hsound : SoundCrypto ops signedPool)
    (domain : Domain)
    (sliceProof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolveSlice : DigestRef → Digest)
    (sliceRoot : Hash) (sliceRev : List (Nat × DigestRef × Seed))
    (hv : verifyProofDetail ops domain sliceProof resolveSlice = some (sliceRoot, sliceRev))
    (sRoot : Seed) (digests : List Digest) (hlen : digests.length = 2 ^ sliceProof.height)
    (hmatch_pool : ∀ sm ∈ signedPool,
      sm.domain = domain →
      sm.author = sliceProof.author →
      sm.seqId = sliceProof.seqId →
      sm.height = sliceProof.height →
      sm.start = sliceProof.start →
      sm.sRoot = sRoot ∧
        ∀ i : Nat, (hi : i < digests.length) → digests[i] = sm.digests (sliceProof.start + i)) :
    let getDigest : Fin digests.length → Digest := fun i => digests[i]
    let entries : List (Fin digests.length) := List.finRange digests.length
    let reunited := mkFullPeakProof (Hash := Hash)
      sliceProof.author sliceProof.seqId sliceProof.height sliceProof.start
      sRoot entries sliceProof.signature
    verifyProof ops domain reunited getDigest = true := by
  have hv_copy := hv
  unfold verifyProofDetail at hv_copy
  split at hv_copy; · cases hv_copy
  next hnot_hdr =>
  have hhdr : headerChecksOk ops sliceProof = true := by
    cases hb : headerChecksOk ops sliceProof <;> simp [hb] at hnot_hdr <;> rfl
  rcases headerChecksOk_unpack ops sliceProof hhdr with ⟨hpub_ok, hh_lt, hdvd, hub, _⟩
  cases hopt : (if sliceProof.wideSeeds then
      match sliceProof.seeds with
      | [sr] => some (some sr, ([] : List Seed))
      | _ => none
    else some (none, sliceProof.seeds)) with
  | none => simp [hopt] at hv_copy
  | some wp =>
    simp only [hopt] at hv_copy
    cases hp_run : parseRuns ops resolveSlice sliceProof.height sliceProof.start wp.1
        sliceProof.start (expandRuns sliceProof.firstHidden sliceProof.runLengths)
        wp.2 sliceProof.hashes sliceProof.entries with
    | none => simp [hp_run] at hv_copy
    | some parsed =>
      simp only [hp_run] at hv_copy
      split at hv_copy; · cases hv_copy
      cases hstack : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
      | nil => simp [hstack] at hv_copy
      | cons top rest =>
        cases rest with
        | cons _ _ => simp [hstack] at hv_copy
        | nil =>
          simp only [hstack] at hv_copy
          split at hv_copy
          · next hsig_both =>
            injection hv_copy with hpair
            rcases Prod.mk.inj hpair with ⟨htop_r, _⟩
            subst htop_r
            simp only [Bool.and_eq_true, beq_iff_eq] at hsig_both
            rcases hsig_both with ⟨_, hsig_ok⟩
            rcases hsound.euf_cma sliceProof.author _ sliceProof.signature hsig_ok with
              ⟨sm, hsm_mem, hauth, hmsg⟩
            rcases hsound.sign_inj _ _ _ _ _ _ _ _ _ _ hmsg with
              ⟨hdom_eq, hroot_eq, hseq_eq, hh_eq, hp_eq⟩
            rcases hmatch_pool sm hsm_mem hdom_eq.symm hauth hseq_eq.symm hh_eq.symm hp_eq.symm with
              ⟨hsRoot_eq, hdig_eq⟩
            apply mkFullPeakProof_verifies_of_sig ops domain sliceProof.author hpub_ok
              sliceProof.seqId sliceProof.height sliceProof.start hh_lt hdvd hub
              sRoot digests hlen sliceProof.signature
            dsimp
            have htree_eq :
                buildTree
                  (fun idx =>
                    if h : idx - sliceProof.start < digests.length then
                      (digests[idx - sliceProof.start],
                        deriveSubseed ops.ggmLeft ops.ggmRight
                          sliceProof.height sliceProof.start sRoot 0 idx)
                    else
                      (digests[0]'(by rw [hlen]; exact Nat.two_pow_pos sliceProof.height), sRoot))
                  sliceProof.height sliceProof.start =
                buildTree
                  (fun idx => (sm.digests idx,
                    deriveSubseed ops.ggmLeft ops.ggmRight
                      sliceProof.height sliceProof.start sm.sRoot 0 idx))
                  sliceProof.height sliceProof.start := by
              apply buildTree_congr_range
              intro idx hlo hhi
              have hlt_len : idx - sliceProof.start < digests.length := by omega
              simp only [hlt_len, ↓reduceDIte]
              have hdig_i := hdig_eq (idx - sliceProof.start) hlt_len
              have hadd : sliceProof.start + (idx - sliceProof.start) = idx := by omega
              rw [hdig_i, hadd, hsRoot_eq]
            rw [htree_eq]
            have hroot_eq' : top.2 =
                treeHash (fun (ds : Digest × Seed) => ops.hashLeaf ds.1 ds.2) ops.hashNode
                  (buildTree
                    (fun idx => (sm.digests idx,
                      deriveSubseed ops.ggmLeft ops.ggmRight
                        sliceProof.height sliceProof.start sm.sRoot 0 idx))
                    sliceProof.height sliceProof.start) := by
              cases sm
              dsimp at hh_eq hp_eq hroot_eq ⊢
              subst hh_eq hp_eq
              exact hroot_eq
            rw [← hroot_eq']
            exact hsig_ok
          · cases hv_copy

end TwinPeaks
