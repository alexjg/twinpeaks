/-
  The Twin Peaks verifier, as definitions only.

  This file is `verifyProofDetail` (design/spec.md §5, stateless verification) together with
  every definition it depends on, and nothing else. It imports nothing beyond Lean's core
  library and contains no theorem. The only proof terms are the two `decreasing_by` clauses
  that show `cover` and `treeHeight` terminate.

  `Impl/VerusSpecProofs.lean` proves that `verifyProofDetail` equals a Lean copy of the Verus
  specification in `src/spec.rs` (see `verification/CORRESPONDENCE.md`). The other theorems
  about these definitions are in the files named in the section headings below, which import
  this one.
-/
namespace TwinPeaks

/-! ## From `Impl/Blocks.lean` -/

/-- An aligned dyadic interval `[p, p + 2^h)` (a "peak" or aligned block). -/
structure Peak where
  h : Nat
  p : Nat
  deriving DecidableEq, Repr

namespace Peak

def size (b : Peak) : Nat := 2 ^ b.h

def endExcl (b : Peak) : Nat := b.p + b.size

def SubsetOf (sub anc : Peak) : Prop :=
  anc.p ≤ sub.p ∧ sub.endExcl ≤ anc.endExcl

end Peak

/-- Largest `h` such that `2^h ∣ pos` and `2^h ≤ rem` (for `rem ≥ 1`). -/
def stepHeight (pos rem : Nat) : Nat :=
  if rem < 2 then 0
  else if pos % 2 == 0 then 1 + stepHeight (pos / 2) (rem / 2)
  else 0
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

/-- Smallest tree height `H` such that `n ≤ 2 ^ H` (for `n ≥ 1`; `0` for `n ≤ 1`). -/
def treeHeight (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + treeHeight ((n + 1) / 2)
termination_by n
decreasing_by omega

/-- Newly completed aligned dyadic block ending at `n`: `(ctz(n), n - 2^ctz(n))` (for `n ≥ 1`). -/
def stepBlock (n : Nat) : Peak :=
  let h := stepHeight n n
  ⟨h, n - 2 ^ h⟩

/-! ## From `Impl/GGM.lean` -/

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

/-! ## From `Impl/Merkle.lean` -/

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

/-! ## From `Impl/Proof.lean` -/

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

/-- Expand `(firstHidden, runLengths)` into alternating `(isHidden, length)` runs. -/
def expandRuns : Bool → List Nat → List (Bool × Nat)
  | _, [] => []
  | isHid, c :: cs => (isHid, c) :: expandRuns (!isHid) cs

def sumLengths : List Nat → Nat
  | [] => 0
  | c :: cs => c + sumLengths cs

/-- Pair consecutive leaf indices `pos, pos + 1, ...` with values into height-0 peaks. -/
def unitBlocks {α : Type} (pos : Nat) : List α → List (Peak × α)
  | [] => []
  | x :: xs => (⟨0, pos⟩, x) :: unitBlocks (pos + 1) xs

/-- Look up an ancestor `(anc, sAnc)` in `coverSeeds` containing `target` and derive `seed(target)`. -/
def deriveFromCover {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (coverSeeds : List (Peak × Seed)) (target : Peak) : Option Seed :=
  match coverSeeds.find? (fun bs => decide (target.h ≤ bs.1.h ∧ bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) with
  | some (anc, sAnc) => some (deriveSubseed ggmLeft ggmRight sid anc.h anc.p sAnc target.h target.p)
  | none => none

/-- Stream salts across a list of `(Peak, Seed)` pairs. -/
def expandBlockSeeds {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId) :
    List (Peak × Seed) → List Seed
  | [] => []
  | (b, s) :: rest =>
    streamBlockSalts ggmLeft ggmRight sid b.h b.p s ++ expandBlockSeeds ggmLeft ggmRight sid rest

/-- Map an `Option`-returning function across a list. -/
def mapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, mapOption f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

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

end TwinPeaks
