/-
  Cross-fork confidentiality for single root.

  Each writer session salts the positions it signs from a fresh GGM root
  (`SymSeed.root sid`, never persisted): position `k` gets `leafSalt sid k`.
  A verified log proof carries seeds only for aligned blocks whose salts it
  reveals. Under collision resistance and EUF-CMA, every such seed is the
  honest GGM node of one session's block, so anything derivable from it is a
  salt of that session inside that block: a salt the proof already reveals,
  blinding a commit the proof already reveals.
-/
import TwinPeaks.Impl.Revealed

namespace TwinPeaks

/-- The salt of position `k` signed in session `sid`. -/
def leafSalt (sid k : Nat) : SymSeed :=
  deriveSubseed SymSeed.left SymSeed.right 64 0 (.root sid) 0 k

/-- The GGM node of session `sid` for the aligned block `b`. -/
def sessionNode (sid : Nat) (b : Peak) : SymSeed :=
  deriveSubseed SymSeed.left SymSeed.right 64 0 (.root sid) b.h b.p

/-- Honest logs salt every position from the root of the session that signed
    it, and never exceed 64-bit positions. -/
def HonestSalts {Domain Digest PubKey : Type}
    (pool : List (SignedLog Domain Digest SymSeed PubKey)) : Prop :=
  ∀ sl ∈ pool, sl.n ≤ 2 ^ 64 ∧ ∀ k < sl.n, ∃ sid, (sl.leaf k).2 = leafSalt sid k

/-! ### Symbolic GGM facts -/

/-- The session root a seed term descends from. -/
def SymSeed.base : SymSeed → Nat
  | .root sid => sid
  | .left s _ _ => s.base
  | .right s _ _ => s.base

theorem IsSeedDescendant.base_eq {a b : SymSeed} (h : IsSeedDescendant a b) : b.base = a.base := by
  induction h with
  | refl => rfl
  | stepL _ _ _ ih => exact ih
  | stepR _ _ _ ih => exact ih

/-- Deriving the same sub-block from two seeds at the same block gives the
    same term only when the seeds are equal. -/
theorem deriveSubseed_seed_inj (h p : Nat) (x y : SymSeed) (hSub pSub : Nat)
    (heq : deriveSubseed SymSeed.left SymSeed.right h p x hSub pSub =
      deriveSubseed SymSeed.left SymSeed.right h p y hSub pSub) : x = y := by
  induction h generalizing p x y with
  | zero =>
    rw [deriveSubseed.eq_def SymSeed.left SymSeed.right 0 p x,
      deriveSubseed.eq_def SymSeed.left SymSeed.right 0 p y] at heq
    simpa using heq
  | succ c ih =>
    rw [deriveSubseed.eq_def SymSeed.left SymSeed.right (c + 1) p x,
      deriveSubseed.eq_def SymSeed.left SymSeed.right (c + 1) p y] at heq
    by_cases hle : c + 1 ≤ hSub
    · simpa [hle] using heq
    · simp only [hle, ↓reduceIte, Nat.add_sub_cancel] at heq
      split at heq
      · have := ih _ _ _ heq; injection this
      · have := ih _ _ _ heq; injection this

/-- Every salt of session `sid` at position `k` inside `b` streams from the node. -/
theorem sessionNode_salt (b : Peak) (hal : b.Aligned) (hhi : b.endExcl ≤ 2 ^ 64)
    (sid k : Nat) (hk : b.ContainsIndex k) :
    deriveSubseed SymSeed.left SymSeed.right b.h b.p (sessionNode sid b) 0 k = leafSalt sid k := by
  have hsize : 2 ^ b.h ≤ 2 ^ 64 := by
    have := b.size_pos; dsimp [Peak.endExcl, Peak.size] at hhi this; omega
  have hh : b.h ≤ 64 := (Nat.pow_le_pow_iff_right (by omega)).mp hsize
  dsimp [Peak.ContainsIndex] at hk
  exact deriveSubseed_trans SymSeed.left SymSeed.right ⟨64, 0⟩ b ⟨0, k⟩ (.root sid)
    (Nat.dvd_zero _) hal (Nat.zero_le _) hh
    (by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hk ⊢; omega)
    (by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hhi ⊢; omega)

/-- A seed that streams an honest session salt at some position of an aligned
    block below `2^64` is that session's node for the block. -/
theorem seed_is_sessionNode (b : Peak) (hal : b.Aligned) (hhi : b.endExcl ≤ 2 ^ 64)
    (x : SymSeed) (sid k : Nat) (hk : b.ContainsIndex k)
    (heq : deriveSubseed SymSeed.left SymSeed.right b.h b.p x 0 k = leafSalt sid k) :
    x = sessionNode sid b := by
  rw [← sessionNode_salt b hal hhi sid k hk] at heq
  exact deriveSubseed_seed_inj _ _ _ _ _ _ heq

/-- Only salts of the same session, inside the same block, descend from a node. -/
theorem sessionNode_descendant (b : Peak) (hal : b.Aligned) (hhi : b.endExcl ≤ 2 ^ 64)
    (sid sid' m : Nat) (hm : m < 2 ^ 64)
    (hdesc : IsSeedDescendant (sessionNode sid b) (leafSalt sid' m)) :
    sid' = sid ∧ b.ContainsIndex m := by
  have hbase := hdesc.base_eq
  have hb₁ := (deriveSubseed_isDescendant 64 0 (.root sid') 0 m).base_eq
  have hb₂ := (deriveSubseed_isDescendant 64 0 (.root sid) b.h b.p).base_eq
  simp only [leafSalt, sessionNode] at hbase
  rw [hb₁, hb₂] at hbase
  simp only [SymSeed.base] at hbase
  subst hbase
  refine ⟨rfl, ?_⟩
  refine Classical.byContradiction fun hnot => ?_
  have hpk : (⟨64, 0⟩ : Peak).Aligned := Nat.dvd_zero _
  have := redacted_salt_not_derivable ⟨64, 0⟩ hpk (.root sid') [b]
    (fun b' hb' => by
      simp only [List.mem_singleton] at hb'
      subst hb'
      exact ⟨hal, by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hhi ⊢; omega⟩)
    m (by dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size]; omega)
    (fun b' hb' => by simp only [List.mem_singleton] at hb'; subst hb'; exact hnot)
  apply this
  rw [derivableFrom_iff_descendant]
  exact ⟨_, List.mem_singleton_self _, hdesc⟩

/-! ### Log-level confidentiality -/

/-- **Cross-Fork Confidentiality:** any honest salt derivable from the seeds
    of a verified log proof blinds, in some honest signature, a commit that
    the proof reveals at that same position. -/
theorem verifyLog_confidential {Domain Digest Hash PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash SymSeed PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left) (hggmR : ops.ggmRight = SymSeed.right)
    (pool : List (SignedLog Domain Digest SymSeed PubKey))
    (hsound : SoundCrypto ops pool) (hhonest : HonestSalts pool)
    (domain : Domain) (proof : LogProof PubKey SymSeed Hash Digest Sig)
    (root : Hash) (rev : List (Nat × Digest × SymSeed))
    (hv : verifyLogDetail ops domain proof id = some (root, rev))
    (sl' : SignedLog Domain Digest SymSeed PubKey) (hsl' : sl' ∈ pool) (m : Nat) (hm : m < sl'.n)
    (hderiv : DerivableFrom (proof.openings.flatMap (fun o => o.seeds)) (sl'.leaf m).2) :
    ∃ sl ∈ pool, ∃ t ∈ rev, t.1 < sl.n ∧ sl.leaf t.1 = (t.2.1, (sl'.leaf m).2) := by
  rw [derivableFrom_iff_descendant] at hderiv
  rcases hderiv with ⟨x, hx, hdesc⟩
  rcases verifyLog_seeds ops domain proof id root rev hv x hx with ⟨b, hal, hhi, hrevb⟩
  rcases verifyLogDetail_unpack ops domain proof id root rev hv with
    ⟨_, hn64, _, _, _, _, _, _, _⟩
  have hhi' : b.endExcl ≤ 2 ^ 64 := by omega
  rw [hggmL, hggmR] at hrevb
  have hk₀ : b.ContainsIndex b.p := by
    have := b.size_pos
    dsimp [Peak.ContainsIndex, Peak.endExcl]
    omega
  rcases hrevb b.p hk₀ with ⟨ref₀, hm₀⟩
  rcases verifyLog_sound ops pool hsound domain proof id root rev hv with
    ⟨sl, hsl, _, _, _, hrev⟩
  rcases hrev _ _ _ hm₀ with ⟨hleaf₀, hlt₀⟩
  rcases (hhonest sl hsl).2 b.p hlt₀ with ⟨sid, hsid⟩
  have hx_node : x = sessionNode sid b := by
    refine seed_is_sessionNode b hal hhi' x sid b.p hk₀ ?_
    rw [← hsid, ← hleaf₀]
  subst hx_node
  rcases (hhonest sl' hsl').2 m hm with ⟨sid', hsid'⟩
  have hm64 : m < 2 ^ 64 := by have := (hhonest sl' hsl').1; omega
  rw [hsid'] at hdesc
  rcases sessionNode_descendant b hal hhi' sid sid' m hm64 hdesc with ⟨rfl, hmb⟩
  rcases hrevb m hmb with ⟨ref, hmem⟩
  rcases hrev _ _ _ hmem with ⟨hleaf, hlt⟩
  refine ⟨sl, hsl, _, hmem, hlt, ?_⟩
  rw [← hleaf, sessionNode_salt b hal hhi' sid' m hmb, hsid']
  rfl

end TwinPeaks
