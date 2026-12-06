/-
  Executable symbolic cryptographic instantiation and compile-time `#guard` verification
  of plain-Merkle-tree Twin Peaks:
  - incremental `writerSignStep` + `ingestProof` across both non-power-of-two (5-commit)
    and power-of-two (8-commit, including 2-leaf adoption) sessions,
  - cross-domain non-replay check,
  - single-signature compaction for non-power-of-two sessions (`compact_single`),
  - fork redaction coalescing unwritten padding (`unwritten = 0`, hiding exact pre-fork `n`),
  - count hiding: `n = 5` and `n = 8` sessions redact to the same shape and hidden spans, and a
    pure-padding hidden block hashes to `U(pad, h, p)` (`symOps_padSeparated` checks the pad premise),
  - branch-B fork, nested fork, prefix fork, boundary slice + keyless reunification,
  - §7.2 out-of-order fallback (`convertLooseToFallback`), and
  - height-62 sparse proof run-interval slicing (`O(|entries| + |hashes| + height)`, zero OOM!).
-/
import TwinPeaks.Impl.Refinement

namespace TwinPeaks.Examples

open TwinPeaks

/-- Free symbolic hash algebra (collision-free by constructor disjointness/injectivity). -/
inductive SymHash where
  | leaf (digest : String) (salt : SymSeed Nat) (seqId : Nat) : SymHash
  | unwritten (pad : SymSeed Nat) (h p : Nat) : SymHash
  | node (left right : SymHash) : SymHash
  | signMsg (domain : String) (root : SymHash) (seqId : Nat) (height : Nat) : SymHash
  deriving DecidableEq, Repr

/-- Symbolic Ed25519 signature term. -/
structure SymSig where
  signerPriv : Nat
  message    : SymHash
  deriving DecidableEq, Repr

/-- Symbolic `CryptoOps` instantiation with explicit `String` application domains. -/
def symOps : CryptoOps String String SymHash (SymSeed Nat) Nat Nat Nat SymSig where
  hashLeaf      := SymHash.leaf
  hashUnwritten := SymHash.unwritten
  -- Symbolic stand-in for `pad_n = BLAKE3_KEYED(K_PAD, K_root || BE8(n))`: height 65 lies above
  -- the GGM root (height 64), so no GGM tree seed equals or derives it. (Its sequence-ID field
  -- is a fixed `0`: the pad message carries no sequence ID.)
  hashPad       := fun s n => SymSeed.left s 0 65 n
  hashNode      := SymHash.node
  hashSign      := SymHash.signMsg
  hashSeq       := fun
    | .root id => id
    | .left _ _ h p => h * 1000 + p
    | .right _ _ h p => h * 1000 + p + 1
  ggmLeft       := SymSeed.left
  ggmRight      := SymSeed.right
  pubOf         := fun sk => sk + 100
  validPub      := fun pk => decide (100 ≤ pk)
  sign          := SymSig.mk
  verify        := fun pk msg sig => decide (pk == sig.signerPriv + 100) && decide (msg == sig.message)

theorem symOps_lawful : LawfulCrypto symOps where
  valid_pubOf := fun sk => by simp [symOps]
  verify_sign := fun sk msg => by simp [symOps]

def appDomain : String := "stockfoil-v1"
def otherDomain : String := "other-app-v1"
def authorSk : Nat := 7
def authorPk : Nat := symOps.pubOf authorSk
def tabASeedRoot : SymSeed Nat := .root 1
def tabASeqId : Nat := symOps.hashSeq tabASeedRoot

/-- 5-commit non-power-of-two session (`height = 3`, `unwritten = 3`). -/
def seq5Leaves : List String := ["c0", "c1", "c2", "c3", "c4"]

/-- 8-commit session (`a0..a3`, adopted `b0, b1`, own `a4`, own `a5`). -/
def seqALeaves : List String := ["a0", "a1", "a2", "a3", "b0", "b1", "a4", "a5"]

/-- Drive `writerSignStep` + `ingestProof` across 8 commits (including a 2-leaf adoption step
    for `["b0", "b1"]` while committing `"a4"` — still a single signature!). -/
def runWorkedExample : Option (WriterState String (SymSeed Nat) × TrackerState String SymHash (SymSeed Nat) Nat SymSig) := do
  let mut w : WriterState String (SymSeed Nat) := ⟨[], tabASeedRoot⟩
  let mut tr : TrackerState String SymHash (SymSeed Nat) Nat SymSig := ⟨none, [], [], none⟩
  -- Steps 0..3: Tab A commits a0..a3 (`adopted = []`)
  for d in ["a0", "a1", "a2", "a3"] do
    let (w', loose, _) := writerSignStep symOps appDomain authorSk w [] d
    if !verifyProof symOps appDomain loose id then failure
    -- Cross-domain verification MUST fail!
    if verifyProof symOps otherDomain loose id then failure
    match ingestProof symOps appDomain authorPk tr loose with
    | .inl next => tr := next; w := w'
    | .inr _ => failure
  -- Step 4: Tab A adopts `["b0", "b1"]` while committing `"a4"` (`n: 4 -> 7`),
  -- producing ONE loose proof + ONE `extraSeeds` seed for `(1, 4)`!
  let (w4, looseA4, extra4) := writerSignStep symOps appDomain authorSk w ["b0", "b1"] "a4"
  if !verifyProof symOps appDomain looseA4 id then failure
  if extra4.length != 1 then failure
  -- Step 5: Tab A commits `"a5"` at leaf 7 (`n = 8`, height 3, `unwritten = 0`)!
  let (w5, looseA5, _) := writerSignStep symOps appDomain authorSk w4 [] "a5"
  if !verifyProof symOps appDomain looseA5 id then failure
  if looseA5.hashes.length != 3 then failure
  -- Full 8-commit proof via `mkFullTreeProof`:
  let leafFn := seqLeafFn symOps w5.commits "a5" tabASeedRoot
  let root := padTreeHash symOps tabASeqId (symOps.hashPad tabASeedRoot 8) 8 (buildSequenceTree leafFn 3)
  let sig := symOps.sign authorSk (symOps.hashSign appDomain root tabASeqId 3)
  let sPeak := deriveSubseed symOps.ggmLeft symOps.ggmRight tabASeqId 64 0 tabASeedRoot 3 0
  let full8 := mkFullTreeProof authorPk tabASeqId 8 [sPeak] none w5.commits sig
  if !verifyProof symOps appDomain full8 id then failure
  pure (w5, tr)

#guard match runWorkedExample with
  | some (w, tr) =>
    w.commits == seqALeaves &&
    tr.leaves == ["a0", "a1", "a2", "a3"] &&
    tr.frontier.map (·.peak) == [⟨2, 0⟩]
  | none => false

/-- Full 8-commit plain Merkle tree proof (`height = 3`, `unwritten = 0`, `seedMode = .prefix`). -/
def fullTreeProof8 : PeakProof Nat Nat (SymSeed Nat) SymHash Nat SymSig :=
  let sPk := deriveSubseed symOps.ggmLeft symOps.ggmRight tabASeqId 64 0 tabASeedRoot 3 0
  let tree := buildSequenceTree
    (fun idx => (seqALeaves.getD idx "",
      deriveSubseed symOps.ggmLeft symOps.ggmRight tabASeqId 64 0 tabASeedRoot 0 idx)) 3
  let root := padTreeHash symOps tabASeqId (symOps.hashPad tabASeedRoot 8) 8 tree
  let sig := symOps.sign authorSk (symOps.hashSign appDomain root tabASeqId 3)
  mkFullTreeProof authorPk tabASeqId 8 [sPk] none (List.range 8) sig

#guard verifyProof symOps appDomain fullTreeProof8 (fun i => seqALeaves.getD i "") == true
#guard verifyProof symOps otherDomain fullTreeProof8 (fun i => seqALeaves.getD i "") == false

-- Fork keeping B's branch `{a0, a1, a2, b0, b1}` (indices `{0, 1, 2, 4, 5}`):
-- Expect `seedMode = .revealed`, `unwritten = 0`, `runLengths = [3, 1, 2, 2]`, 3 seeds, 2 hashes!
def forkBranchB : Option (PeakProof Nat Nat (SymSeed Nat) SymHash Nat SymSig) :=
  (sliceProof symOps fullTreeProof8 (fun i => seqALeaves.getD i "")
    (fun idx => idx ∈ ([0, 1, 2, 4, 5] : List Nat)) true).map Prod.fst

#guard match forkBranchB with
  | some p =>
    p.seedMode == .revealed &&
    p.unwritten == 0 &&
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
    pNested.seedMode == .revealed &&
    pNested.unwritten == 0 &&
    pNested.entries == [0, 5] &&
    verifyProof symOps appDomain pNested (fun i => seqALeaves.getD i "")
  | none => false

-- Fork keeping prefix `{a0 .. a3, b0}` (`{0..4}`): 2 seeds and 2 hashes!
#guard match (sliceProof symOps fullTreeProof8 (fun i => seqALeaves.getD i "")
    (fun idx => decide (idx ≤ 4)) true).map Prod.fst with
  | some p =>
    p.seedMode == .revealed &&
    p.unwritten == 0 &&
    p.runLengths == [5, 3] &&
    p.seeds.length == 2 &&
    p.hashes.length == 2 &&
    verifyProof symOps appDomain p (fun i => seqALeaves.getD i "")
  | none => false

-- §8.2 Boundary slice (`redact = false` on `[5..7]`) preserves `seedMode = .prefix` (1 seed)!
#guard match (sliceProof symOps fullTreeProof8 (fun i => seqALeaves.getD i "")
    (fun idx => decide (5 ≤ idx)) false).map Prod.fst with
  | some pBnd =>
    pBnd.seedMode == .prefix &&
    pBnd.seeds.length == 1 &&
    verifyProof symOps appDomain pBnd (fun i => seqALeaves.getD i "")
  | none => false

-- §7.2 Out-of-order gap fallback: loose commit at `k = 4` arriving on an empty tracker never blocks,
-- and converts to a valid `seedMode = .revealed` 1-leaf proof!
#guard
  let w4 : WriterState String (SymSeed Nat) := ⟨["c0", "c1", "c2", "c3"], tabASeedRoot⟩
  let (_, loose4, _) := writerSignStep symOps appDomain authorSk w4 [] "c4"
  let emptyTr : TrackerState String SymHash (SymSeed Nat) Nat SymSig := ⟨none, [], [], none⟩
  match ingestProof symOps appDomain authorPk emptyTr loose4 with
  | .inr fb =>
    fb.seedMode == .revealed &&
    fb.seeds.length == 1 &&
    verifyProof symOps appDomain fb id
  | .inl _ => false

-- **Height-62 Sparse Proof Run-Interval Slicing Check (§8.1):**
-- A valid height-62 tree with `runLengths = [2^62 - 2, 2]` (61 hidden sibling hashes + 2 revealed
-- leaves) verifies AND slices down to 1 leaf in milliseconds — proving `sliceProof` is
-- `O(|entries| + |hashes| + height)` and never expands `2^62`!
def sparseHeight62Proof : PeakProof Nat Nat (SymSeed Nat) SymHash String SymSig :=
  let h : Nat := 62
  let hiddenLen : Nat := 2 ^ h - 2
  let hidBlocks := cover 0 hiddenLen
  let sPeak := deriveSubseed symOps.ggmLeft symOps.ggmRight tabASeqId 64 0 tabASeedRoot h 0
  let fakeHashes := hidBlocks.map (fun b => SymHash.leaf s!"hidden_{b.h}_{b.p}" (.root 99) tabASeqId)
  let sLeaf0 := deriveSubseed symOps.ggmLeft symOps.ggmRight tabASeqId h 0 sPeak 0 hiddenLen
  let sLeaf1 := deriveSubseed symOps.ggmLeft symOps.ggmRight tabASeqId h 0 sPeak 0 (hiddenLen + 1)
  let hLeaf0 := symOps.hashLeaf "d_penult" sLeaf0 tabASeqId
  let hLeaf1 := symOps.hashLeaf "d_last" sLeaf1 tabASeqId
  let allBlocks := hidBlocks.zip fakeHashes |>.map (fun bh => (bh.1.h, bh.2))
  let finalStack := feedBlocks symOps.hashNode [] (allBlocks ++ [(0, hLeaf0), (0, hLeaf1)])
  let root := match finalStack with | [(_, r)] => r | _ => SymHash.leaf "err" (.root 0) 0
  let sig := symOps.sign authorSk (symOps.hashSign appDomain root tabASeqId h)
  { author := authorPk, seqId := tabASeqId, height := h, unwritten := 0, pad := none,
    firstHidden := true, runLengths := [hiddenLen, 2], seedMode := .prefix,
    seeds := [sPeak], hashes := fakeHashes, entries := ["d_penult", "d_last"], signature := sig }

#guard verifyProof symOps appDomain sparseHeight62Proof id == true

#guard match sliceProof symOps sparseHeight62Proof id (fun idx => idx == 2 ^ 62 - 1) true with
  | some (sliced, _) =>
    sliced.seedMode == .revealed &&
    sliced.unwritten == 0 &&
    sliced.runLengths == [2 ^ 62 - 1, 1] &&
    sliced.hashes.length == 62 &&
    sliced.seeds.length == 1 &&
    sliced.entries == ["d_last"] &&
    verifyProof symOps appDomain sliced id
  | none => false

-- **End-to-End `Spec.Scheme` Lifecycle Check (Non-Power-of-Two `n = 5` AND Power-of-Two `n = 8`):**
-- 1. Stream 5 commits -> `compact` collapses all 5 into **1 single compact proof** (`compact_single`!)
-- 2. Split across two fragments (`redact = false`) -> `reunite` recovers the exact 1-sig 5-commit proof!
-- 3. Fork history keeping `["c0", "c1", "c2"]` (`forkProofs`) -> `unwritten = 0` (coalesced padding, hiding `n = 5`!)
-- 4. Stream 8 commits -> `compact` -> split & `reunite` -> `forkProofs`!
def symScheme : Spec.Scheme String Nat Nat String :=
  Impl.twinPeaksScheme symOps

#guard match symScheme.streamSession appDomain authorSk tabASeedRoot seq5Leaves with
  | some tracker =>
    match symScheme.compact tracker with
    | [compact5] =>
      symScheme.isCompact compact5 &&
      !symScheme.isRedacted compact5 &&
      symScheme.isSplittable compact5 &&
      compact5.height == 3 &&
      compact5.unwritten == 3 &&
      compact5.pad.isSome &&
      compact5.seeds.length == 2 &&
      symScheme.verify appDomain compact5 == some (authorPk, seq5Leaves) &&
      -- Pad-presence rule: dropping the pad of an `unwritten > 0` proof is rejected.
      symScheme.verify appDomain { compact5 with pad := none } == none &&
      -- Non-power-of-two boundary split & keyless reunification:
      (let inFrag1 := fun (c : String) => c ∈ ["c0", "c1", "c2"]
       match symScheme.slice compact5 inFrag1 false,
             symScheme.slice compact5 (fun c => !inFrag1 c) false with
       | some leftFrag, some rightFrag =>
         match symScheme.reunite leftFrag rightFrag with
         | some reunited =>
           symScheme.isCompact reunited &&
           reunited.unwritten == 3 &&
           reunited.pad == compact5.pad &&
           symScheme.verify appDomain reunited == some (authorPk, seq5Leaves)
         | none => false
       | _, _ => false) &&
      -- Fork & redact keeping `["c0", "c1", "c2"]`: coalesces `[3, 5)` + `[5, 8)` into `[3, 8)` (`unwritten = 0`)!
      (let inFork := fun (c : String) => c ∈ ["c0", "c1", "c2"]
       match symScheme.forkProofs [compact5] inFork with
       | [forked] =>
         symScheme.isRedacted forked &&
         forked.unwritten == 0 &&
         forked.pad.isNone &&
         forked.runLengths == [3, 5] &&
         -- Pad-presence rule: re-attaching a pad to an `unwritten = 0` proof is rejected.
         symScheme.verify appDomain { forked with pad := compact5.pad } == none &&
         (symScheme.reunite forked forked).isNone &&
         symScheme.verify appDomain forked == some (authorPk, ["c0", "c1", "c2"])
       | _ => false)
    | _ => false
  | none => false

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

-- **Count Hiding Under Redaction (`redaction_hides_count_shape`, `redaction_hides_count_opaque`):**
-- Sessions of 5 and 8 commits share height 3. Redacting both to the same kept positions `{0, 1, 2}`
-- gives the same shape (`unwritten = 0`, no pad, `runLengths = [3, 5]`, 1 seed, 2 hashes) and the
-- same hidden spans `[3, 4)` and `[4, 8)`, though `[4, 8)` covers 1 excised commit plus 3 padding
-- leaves for `n = 5` and 4 excised commits for `n = 8`.
#guard match symScheme.streamSession appDomain authorSk tabASeedRoot seq5Leaves,
             symScheme.streamSession appDomain authorSk (.root 2) seqALeaves with
  | some tr5, some tr8 =>
    match symScheme.compact tr5, symScheme.compact tr8 with
    | [p5], [p8] =>
      match symScheme.slice p5 (fun c => c ∈ ["c0", "c1", "c2"]) true,
            symScheme.slice p8 (fun c => c ∈ ["a0", "a1", "a2"]) true with
      | some r5, some r8 =>
        PeakProof.shape r5 == PeakProof.shape r8 &&
        r5.runLengths == [3, 5] && r5.pad.isNone && r5.hashes.length == 2 &&
        symScheme.hiddenSpans r5 == [(3, 1), (4, 4)] &&
        symScheme.hiddenSpans r5 == symScheme.hiddenSpans r8
      | _, _ => false
    | _, _ => false
  | _, _ => false

-- With 6 commits (height 3) and kept prefix `{0..4}`, the hidden span `[6, 8)` is pure padding.
-- Its hash is `U(pad_6, 1, 6)`, keyed by the per-signature pad that redaction drops, not a public
-- constant a holder could recompute to learn `n ≤ 6`.
#guard
  let seq6 : List String := ["c0", "c1", "c2", "c3", "c4", "c5"]
  match symScheme.streamSession appDomain authorSk tabASeedRoot seq6 with
  | some tr6 =>
    match symScheme.compact tr6 with
    | [p6] =>
      match symScheme.slice p6 (fun c => c != "c5") true with
      | some r6 =>
        symScheme.hiddenSpans r6 == [(5, 1), (6, 2)] &&
        r6.hashes.getLast? == some (.unwritten (symOps.hashPad tabASeedRoot 6) 1 6) &&
        r6.pad.isNone
      | none => false
    | _ => false
  | none => false

-- Boundary slicing (`redact = false`) is defined only for proofs that carry prefix seeds (§8.1):
-- the first loose step of a session (span 1) slices without redaction; the second (span 2) is not
-- splittable, so `slice … false` fails while `slice … true` (redaction) succeeds.
#guard
  let w0 := symScheme.newWriter tabASeedRoot
  let (w1, p1) := symScheme.sign appDomain authorSk w0 "c0"
  let (_, p2) := symScheme.sign appDomain authorSk w1 "c1"
  symScheme.isSplittable p1 && !symScheme.isSplittable p2 &&
  (match symScheme.slice p1 (fun _ => true) false with
   | some s1 => !symScheme.isRedacted s1 && symScheme.verify appDomain s1 == some (authorPk, ["c0"])
   | none => false) &&
  (symScheme.slice p2 (fun _ => true) false).isNone &&
  (match symScheme.slice p2 (fun _ => true) true with
   | some s2 => symScheme.isRedacted s2 && symScheme.verify appDomain s2 == some (authorPk, ["c1"])
   | none => false)

/-- The symbolic pad stand-in `hashPad s n = left s 0 65 n` satisfies the `SymbolicSeeds.padSeparated`
    premise: no GGM sub-block seed of `s` below height 64, under any sequence ID, derives it. -/
theorem symOps_padSeparated (rootSeed : SymSeed Nat) (sid n h p : Nat) (hh : h < 64) :
    ¬ IsSeedDescendant (deriveSubseed symOps.ggmLeft symOps.ggmRight sid 64 0 rootSeed h p)
        (symOps.hashPad rootSeed n) := by
  intro hdesc
  change IsSeedDescendant (deriveSubseed SymSeed.left SymSeed.right sid 64 0 rootSeed h p)
    (SymSeed.left rootSeed 0 65 n) at hdesc
  have hnot : ¬ (64 ≤ h) := by omega
  rw [deriveSubseed.eq_def] at hdesc
  simp only [hnot, ↓reduceIte, Nat.reduceSub, Nat.zero_add] at hdesc
  -- The sub-block seed descends from the height-63 child `left s sid 63 0` or `right s sid 63 2^63`.
  have key : ∀ child : SymSeed Nat, child.depth = rootSeed.depth + 1 →
      child ≠ SymSeed.left rootSeed 0 65 n →
      IsSeedDescendant child (SymSeed.left rootSeed 0 65 n) → False := by
    intro child hd hne hc
    exact hne (hc.eq_of_depth_eq (by simp [SymSeed.depth, hd]))
  split at hdesc
  · exact key (.left rootSeed sid 63 0) (by simp [SymSeed.depth]) (by simp)
      ((deriveSubseed_isDescendant sid 63 0 _ h p).trans hdesc)
  · exact key (.right rootSeed sid 63 (2 ^ 63)) (by simp [SymSeed.depth]) (by simp)
      ((deriveSubseed_isDescendant sid 63 (2 ^ 63) _ h p).trans hdesc)

end TwinPeaks.Examples
