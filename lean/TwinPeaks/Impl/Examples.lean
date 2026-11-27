/-
  Executable symbolic cryptographic instantiation and compile-time `#guard` verification
  of Twin Peaks:
  - incremental `writerPushLeaf` + `admitStepModel` across the two-tab adoption & collapse trace,
  - cross-domain non-replay check,
  - branch-B fork, nested fork, prefix fork, boundary slice, §7.2 gap fallback, and
  - height-62 sparse proof run-interval slicing (`O(|entries| + |hashes| + height)`, zero OOM!).
-/
import TwinPeaks.Impl.Refinement

namespace TwinPeaks.Examples

open TwinPeaks

/-- Free symbolic hash algebra (collision-free by constructor disjointness/injectivity). -/
inductive SymHash where
  | leaf (digest : String) (salt : SymSeed) : SymHash
  | node (left right : SymHash) : SymHash
  | signMsg (domain : String) (root : SymHash) (seqId : Nat) (h p : Nat) : SymHash
  deriving DecidableEq, Repr

/-- Symbolic Ed25519 signature term. -/
structure SymSig where
  signerPriv : Nat
  message    : SymHash
  deriving DecidableEq, Repr

/-- Symbolic `CryptoOps` instantiation with explicit `String` application domains. -/
def symOps : CryptoOps String String SymHash SymSeed Nat Nat Nat SymSig where
  hashLeaf := SymHash.leaf
  hashNode := SymHash.node
  hashSign := SymHash.signMsg
  hashSeq  := fun
    | .root id => id
    | .left _ h p => h * 1000 + p
    | .right _ h p => h * 1000 + p + 1
  ggmLeft  := SymSeed.left
  ggmRight := SymSeed.right
  pubOf    := fun sk => sk + 100
  validPub := fun pk => decide (100 ≤ pk)
  sign     := SymSig.mk
  verify   := fun pk msg sig => decide (pk == sig.signerPriv + 100) && decide (msg == sig.message)

theorem symOps_lawful : LawfulCrypto symOps where
  valid_pubOf := fun sk => by simp [symOps]
  verify_sign := fun sk msg => by simp [symOps]

def appDomain : String := "stockfoil-v1"
def otherDomain : String := "other-app-v1"
def authorSk : Nat := 7
def authorPk : Nat := symOps.pubOf authorSk
def tabASeedRoot : SymSeed := .root 1
def tabASeqId : Nat := symOps.hashSeq tabASeedRoot

/-- All 8 commits of `S_A` (`a0..a3`, adopted `b0, b1`, own `a4`, own `a5`). -/
def seqALeaves : List String := ["a0", "a1", "a2", "a3", "b0", "b1", "a4", "a5"]

/-- Drive both the incremental `WriterState` (`writerPushLeaf`) and receiver `SeqHistory`
    (`admitStepModel`) across all 6 commits (including 2-leaf adoption and height-3 collapse)! -/
def runWorkedExample : Option (WriterState SymHash SymSeed × SeqHistory String SymHash SymSeed SymSig) := do
  let mut w : WriterState SymHash SymSeed := ⟨0, [], tabASeedRoot⟩
  let mut hist : SeqHistory String SymHash SymSeed SymSig := ⟨0, [], []⟩
  -- Steps 0..3: Tab A commits a0, a1, a2, a3 (`m = 0`)
  for d in ["a0", "a1", "a2", "a3"] do
    let k := w.n
    let (w', ownPk, ownRoot, sibs) := writerPushLeaf symOps w d
    let loose := mkLoosePeakProof symOps appDomain authorSk tabASeqId tabASeedRoot ownPk ownRoot sibs d
    if !verifyProof symOps appDomain loose id then failure
    -- Cross-domain verification MUST fail!
    if verifyProof symOps otherDomain loose id then failure
    match admitStepModel symOps appDomain authorPk tabASeqId hist k d [] [] loose ownRoot true with
    | .advanced next => hist := next; w := w'
    | .fallback _ _ => failure
  -- Step 4: Tab A adopts `["b0", "b1"]` while committing `"a4"` (`n: 4 -> 7`, `k = 6`)
  let (w1, _, _, _) := writerPushLeaf symOps w "b0"
  let (w2, extraPk, extraRoot, _) := writerPushLeaf symOps w1 "b1"
  let sExtra := deriveSubseed symOps.ggmLeft symOps.ggmRight 64 0 tabASeedRoot extraPk.h extraPk.p
  let extraSig := symOps.sign authorSk (symOps.hashSign appDomain extraRoot tabASeqId extraPk.h extraPk.p)
  let (w3, ownPk4, ownRoot4, sibs4) := writerPushLeaf symOps w2 "a4"
  let looseA4 := mkLoosePeakProof symOps appDomain authorSk tabASeqId tabASeedRoot ownPk4 ownRoot4 sibs4 "a4"
  if !verifyProof symOps appDomain looseA4 id then failure
  match admitStepModel symOps appDomain authorPk tabASeqId hist 6 "a4" ["b0", "b1"]
      [(sExtra, extraSig)] looseA4 ownRoot4 true with
  | .advanced next => hist := next; w := w3
  | .fallback _ _ => failure
  -- Step 5: Tab A commits `"a5"` at leaf 7 (`m = 0`), collapsing all 3 peaks into `(3, 0)`!
  let (w4, ownPk5, ownRoot5, sibs5) := writerPushLeaf symOps w "a5"
  let looseA5 := mkLoosePeakProof symOps appDomain authorSk tabASeqId tabASeedRoot ownPk5 ownRoot5 sibs5 "a5"
  if !verifyProof symOps appDomain looseA5 id then failure
  if looseA5.hashes.length != 3 then failure
  match admitStepModel symOps appDomain authorPk tabASeqId hist 7 "a5" [] [] looseA5 ownRoot5 true with
  | .advanced next => pure (w4, next)
  | .fallback _ _ => failure

#guard match runWorkedExample with
  | some (w, h) =>
    w.n == 8 && w.stack.map Prod.fst == [⟨3, 0⟩] &&
    h.n == 8 && h.stack.map (·.peak) == [⟨3, 0⟩] && h.leaves == seqALeaves
  | none => false

/-- Full 8-commit peak `(3, 0)` proof. -/
def fullPeakProof : PeakProof Nat Nat SymSeed SymHash Nat SymSig :=
  let sPk := deriveSubseed symOps.ggmLeft symOps.ggmRight 64 0 tabASeedRoot 3 0
  let tree := buildTree
    (fun idx => (seqALeaves.getD idx "",
      deriveSubseed symOps.ggmLeft symOps.ggmRight 3 0 sPk 0 idx)) 3 0
  let root := treeHash (fun ds => symOps.hashLeaf ds.1 ds.2) symOps.hashNode tree
  let sig := symOps.sign authorSk (symOps.hashSign appDomain root tabASeqId 3 0)
  mkFullPeakProof authorPk tabASeqId 3 0 sPk (List.range 8) sig

#guard verifyProof symOps appDomain fullPeakProof (fun i => seqALeaves.getD i "") == true
#guard verifyProof symOps otherDomain fullPeakProof (fun i => seqALeaves.getD i "") == false

-- Fork keeping B's branch `{a0, a1, a2, b0, b1}` (indices `{0, 1, 2, 4, 5}`):
-- Expect `wideSeeds = false`, `runLengths = [3, 1, 2, 2]`, 3 seeds, and 2 hashes!
def forkBranchB : Option (PeakProof Nat Nat SymSeed SymHash Nat SymSig) :=
  (sliceProof symOps fullPeakProof (fun i => seqALeaves.getD i "")
    (fun idx => idx ∈ ([0, 1, 2, 4, 5] : List Nat)) true).map Prod.fst

#guard match forkBranchB with
  | some p =>
    !p.wideSeeds &&
    p.firstHidden == false &&
    p.runLengths == [3, 1, 2, 2] &&
    p.seeds.length == 3 &&
    p.hashes.length == 2 &&
    verifyProof symOps appDomain p (fun i => seqALeaves.getD i "")
  | none => false

-- Nested fork: slicing the already-sliced `forkBranchB` down to `{a0, b1}` (`{0, 5}`)!
#guard match forkBranchB >>= fun p =>
    (sliceProof symOps p (fun i => seqALeaves.getD i "")
      (fun idx => idx ∈ ([0, 5] : List Nat)) true).map Prod.fst with
  | some pNested =>
    !pNested.wideSeeds &&
    pNested.entries == [0, 5] &&
    verifyProof symOps appDomain pNested (fun i => seqALeaves.getD i "")
  | none => false

-- Fork keeping prefix `{a0 .. a3, b0}` (`{0..4}`): 2 seeds and 2 hashes!
#guard match (sliceProof symOps fullPeakProof (fun i => seqALeaves.getD i "")
    (fun idx => decide (idx ≤ 4)) true).map Prod.fst with
  | some p =>
    !p.wideSeeds &&
    p.runLengths == [5, 3] &&
    p.seeds.length == 2 &&
    p.hashes.length == 2 &&
    verifyProof symOps appDomain p (fun i => seqALeaves.getD i "")
  | none => false

-- §8.2 Boundary slice (`redact = false` on `[5..7]`) preserves `wideSeeds = true` (1 seed)!
#guard match (sliceProof symOps fullPeakProof (fun i => seqALeaves.getD i "")
    (fun idx => decide (5 ≤ idx)) false).map Prod.fst with
  | some pBnd =>
    pBnd.wideSeeds &&
    pBnd.seeds.length == 1 &&
    verifyProof symOps appDomain pBnd (fun i => seqALeaves.getD i "")
  | none => false

-- §7.2 Gap fallback check: loose commit at `k = 7` arriving when `History.n = 3` never blocks,
-- leaves `n = 3` untouched, and converts to a valid `wideSeeds = false` 1-leaf proof!
#guard match runWorkedExample with
  | some _ =>
    let w7 := seqALeaves.foldl (fun (st : WriterState SymHash SymSeed) d =>
      (writerPushLeaf symOps st d).1) ⟨0, [], tabASeedRoot⟩
    -- Build loose proof for leaf 7 by replaying 0..6 then pushing "a5"
    let w6 := (seqALeaves.take 7).foldl (fun (st : WriterState SymHash SymSeed) d =>
      (writerPushLeaf symOps st d).1) ⟨0, [], tabASeedRoot⟩
    let (_, ownPk, ownRoot, sibs) := writerPushLeaf symOps w6 "a5"
    let loose7 := mkLoosePeakProof symOps appDomain authorSk tabASeqId tabASeedRoot ownPk ownRoot sibs "a5"
    w7.n == 8 &&
    match admitStepModel symOps appDomain authorPk tabASeqId ⟨3, [], []⟩ 7 "a5" [] [] loose7 ownRoot true with
    | .fallback st fb =>
      st.n == 3 && !fb.wideSeeds && fb.seeds.length == 1 &&
      verifyProof symOps appDomain fb id
    | .advanced _ => false
  | none => false

-- **Height-62 Sparse Proof Run-Interval Slicing Check (§8.1):**
-- A valid height-62 peak with `runLengths = [2^62 - 2, 2]` (61 hidden sibling hashes + 2 revealed
-- leaves) verifies AND slices down to 1 leaf in milliseconds — proving `sliceProof` is
-- `O(|entries| + |hashes| + height)` and never expands `2^62`!
def sparseHeight62Proof : PeakProof Nat Nat SymSeed SymHash String SymSig :=
  let h : Nat := 62
  let hiddenLen : Nat := 2 ^ h - 2
  let hidBlocks := cover 0 hiddenLen
  let sPeak := deriveSubseed symOps.ggmLeft symOps.ggmRight 64 0 tabASeedRoot h 0
  let fakeHashes := hidBlocks.map (fun b => SymHash.leaf s!"hidden_{b.h}_{b.p}" (.root 99))
  let sLeaf0 := deriveSubseed symOps.ggmLeft symOps.ggmRight h 0 sPeak 0 hiddenLen
  let sLeaf1 := deriveSubseed symOps.ggmLeft symOps.ggmRight h 0 sPeak 0 (hiddenLen + 1)
  let hLeaf0 := symOps.hashLeaf "d_penult" sLeaf0
  let hLeaf1 := symOps.hashLeaf "d_last" sLeaf1
  let allBlocks := hidBlocks.zip fakeHashes |>.map (fun bh => (bh.1.h, bh.2))
  let finalStack := feedBlocks symOps.hashNode [] (allBlocks ++ [(0, hLeaf0), (0, hLeaf1)])
  let root := match finalStack with | [(_, r)] => r | _ => SymHash.leaf "err" (.root 0)
  let sig := symOps.sign authorSk (symOps.hashSign appDomain root tabASeqId h 0)
  { author := authorPk, seqId := tabASeqId, height := h, start := 0,
    firstHidden := true, runLengths := [hiddenLen, 2], wideSeeds := true,
    seeds := [sPeak], hashes := fakeHashes, entries := ["d_penult", "d_last"], signature := sig }

#guard verifyProof symOps appDomain sparseHeight62Proof id == true

#guard match sliceProof symOps sparseHeight62Proof id (fun idx => idx == 2 ^ 62 - 1) true with
  | some (sliced, _) =>
    !sliced.wideSeeds &&
    sliced.runLengths == [2 ^ 62 - 1, 1] &&
    sliced.hashes.length == 62 &&
    sliced.seeds.length == 1 &&
    sliced.entries == ["d_last"] &&
    verifyProof symOps appDomain sliced id
  | none => false

-- **End-to-End `Spec.Scheme` Lifecycle Check:**
-- 1. Stream 8 commits -> `compact` collapses all 8 into 1 compact proof!
-- 2. Split across two fragments (`redact = false`) -> `reunite` recovers 1 compact proof!
-- 3. Fork history keeping `["a0", "a1", "a2", "b0", "b1"]` (`forkProofs`) -> redacted & locked!
def symScheme : Spec.Scheme String Nat Nat String :=
  Impl.twinPeaksScheme symOps

#guard match symScheme.streamSession appDomain authorSk tabASeedRoot seqALeaves with
  | some tracker =>
    match symScheme.compact tracker with
    | [compact8] =>
      symScheme.isCompact compact8 &&
      !symScheme.isRedacted compact8 &&
      symScheme.verify appDomain compact8 == some (authorPk, seqALeaves) &&
      -- Boundary split into two fragments (`redact = false`) and keyless reunification:
      (let inFrag1 := fun (c : String) => c ∈ ["a0", "a1", "a2", "a3", "b0"]
       match symScheme.slice compact8 inFrag1 false,
             symScheme.slice compact8 (fun c => !inFrag1 c) false with
       | some leftFrag, some rightFrag =>
         match symScheme.reunite leftFrag rightFrag with
         | some reunited =>
           symScheme.isCompact reunited &&
           symScheme.verify appDomain reunited == some (authorPk, seqALeaves)
         | none => false
       | _, _ => false) &&
      -- Fork & redact (`forkProofs`) keeping only branch B's ancestry:
      (let inForkB := fun (c : String) => c ∈ ["a0", "a1", "a2", "b0", "b1"]
       match symScheme.forkProofs [compact8] inForkB with
       | [forked] =>
         symScheme.isRedacted forked &&
         (symScheme.reunite forked forked).isNone &&
         symScheme.verify appDomain forked == some (authorPk, ["a0", "a1", "a2", "b0", "b1"])
       | _ => false)
    | _ => false
  | none => false

end TwinPeaks.Examples
