/-
  Executable symbolic instantiation and compile-time `#guard` checks of single
  root, through the `Spec.Scheme` interface:
  - two writer sessions extend one log, and a tracker folds every commit in;
  - the whole log compacts to one proof, which does not replay in another domain;
  - a redacted fork reveals only the kept commits' salts and cannot be reunited;
  - non-redacted storage slices reunite into the compact proof;
  - slicing folds leading peaks with nothing kept into the left fold.
-/
import TwinPeaks.Impl.Refinement

namespace TwinPeaks.Examples

open TwinPeaks TwinPeaks.Impl

/-- Free symbolic hash algebra (collision-free by constructor disjointness and injectivity). -/
inductive SymHash where
  | leaf (digest : String) (salt : SymSeed) : SymHash
  | node (left right : SymHash) : SymHash
  | bag (left right : SymHash) : SymHash
  | signMsg (domain : String) (root : SymHash) (n : Nat) : SymHash
  deriving DecidableEq, Repr

/-- Symbolic Ed25519 signature term. -/
structure SymSig where
  signerPriv : Nat
  message    : SymHash
  deriving DecidableEq, Repr

/-- Symbolic `CryptoOps` with `String` application domains and commits. -/
def symOps : CryptoOps String String SymHash SymSeed Nat Nat SymSig where
  hashLeaf := SymHash.leaf
  hashNode := SymHash.node
  hashBag  := SymHash.bag
  hashSign := SymHash.signMsg
  ggmLeft  := SymSeed.left
  ggmRight := SymSeed.right
  pubOf    := fun sk => sk + 100
  validPub := fun pk => decide (100 ≤ pk)
  sign     := SymSig.mk
  verify   := fun pk msg sig => decide (pk == sig.signerPriv + 100) && decide (msg == sig.message)

theorem symOps_lawful : LawfulCrypto symOps where
  valid_pubOf := fun sk => by simp [symOps]
  verify_sign := fun sk msg => by simp [symOps]

abbrev S := twinPeaksScheme symOps

/-- Log proofs over the symbolic algebra (the scheme's `Proof`, concretely). -/
abbrev P := LogProof Nat SymSeed SymHash String SymSig

def session (sid : Nat) : S.SessionSeed := sid

def seedsOf (p : P) : List SymSeed := p.openings.flatMap (fun o => o.seeds)

def appDomain : String := "stockfoil-v1"
def otherDomain : String := "other-app-v1"
def authorSk : Nat := 7
def authorPk : Nat := symOps.pubOf authorSk

def firstSession : List String := ["a0", "a1", "a2", "a3", "a4"]
def secondSession : List String := ["a5", "a6", "a7"]
def allCommits : List String := firstSession ++ secondSession

/-- Session 1 writes five commits into a fresh log; session 2 resumes from the
    tracker and writes three more. -/
def tracked : Option (S.Tracker appDomain authorPk) := do
  let t₁ ← S.streamFrom appDomain authorSk (S.newTracker appDomain authorPk) (session 1)
    firstSession
  S.streamFrom appDomain authorSk t₁ (session 2) secondSession

def compactOf (t : Option (S.Tracker appDomain authorPk)) : List P :=
  match t with
  | some t => S.compact t
  | none => []

def logProof : Option P := (compactOf tracked).head?

-- Both sessions extend the same log, and every commit folds into the tracker.
#guard tracked.map S.trackedCommits == some allCommits

-- The whole log, across sessions, compacts to exactly one proof.
#guard (compactOf tracked).length == 1

-- It verifies in its domain, for exactly the tracked commits, and nowhere else.
#guard (logProof.bind (S.verify appDomain)) == some (authorPk, allCommits)
#guard (logProof.bind (S.verify otherDomain)) == none
#guard logProof.map S.isCompact == some true

-- Positions 0–4 are salted from session 1's root, 5–7 from session 2's.
#guard logProof.map seedsOf ==
  some ((List.range 5).map (leafSalt 1) ++ [5, 6, 7].map (leafSalt 2))

/-- A fork that keeps the first three commits, redacted. -/
def forked : Option P :=
  logProof.bind (fun p => S.slice p (fun c => c ∈ ["a0", "a1", "a2"]) true)

#guard (forked.bind (S.verify appDomain)) == some (authorPk, ["a0", "a1", "a2"])
#guard forked.map S.isRedacted == some true
-- The fork exposes only the kept commits' salts: nothing from session 2, nothing after a2.
#guard forked.map seedsOf == some ((List.range 3).map (leafSalt 1))
-- A redacted fork never reunites.
#guard (forked.bind (fun f => logProof.bind (fun p => (S.reunite f p : Option P)))).isNone

/-- Storage split of the compact proof at the session boundary, not redacted. -/
def inLeft (c : String) : Bool := c ∈ firstSession

def leftSlice : Option P := logProof.bind (fun p => S.slice p inLeft false)
def rightSlice : Option P := logProof.bind (fun p => S.slice p (fun c => !inLeft c) false)

#guard (leftSlice.bind (S.verify appDomain)) == some (authorPk, firstSession)
#guard (rightSlice.bind (S.verify appDomain)) == some (authorPk, secondSession)

/-- The two slices, reunited without any key. -/
def reunited : Option P :=
  leftSlice.bind (fun l => rightSlice.bind (fun r => S.reunite l r))

#guard (reunited.bind (S.verify appDomain)) == some (authorPk, allCommits)
#guard reunited.map S.isCompact == some true
#guard reunited.map S.isRedacted == some false

/-- A seven-commit log has peaks of 4, 2 and 1 leaves. -/
def tracked7 : Option (S.Tracker appDomain authorPk) :=
  S.streamFrom appDomain authorSk (S.newTracker appDomain authorPk) (session 3)
    ["b0", "b1", "b2", "b3", "b4", "b5", "b6"]

def lastOnly : Option P :=
  (compactOf tracked7).head?.bind (fun p => S.slice p (fun c => c == "b6") true)

-- Keeping only the newest commit folds the two older peaks into one left digest
-- and opens just the last peak.
#guard (lastOnly.bind (S.verify appDomain)) == some (authorPk, ["b6"])
#guard lastOnly.map (fun p => (p.left.isSome, p.openings.length)) == some (true, 1)

end TwinPeaks.Examples
