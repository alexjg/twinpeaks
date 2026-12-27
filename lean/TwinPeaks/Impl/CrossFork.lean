/-
  Cross-fork secrecy (CFS) for Twin Peaks.

  A peer that holds *every* witness for one branch `A` of a forked commit graph
  must learn nothing about the contents of the other branch `B`. Commit
  contents have low entropy, so we treat every digest as guessable: the only
  thing protecting a `B` leaf `H(d ‖ salt)` is that its salt stays secret.

  The shape of `B` (positions, run lengths, height, the witnesses themselves)
  is not hidden by these theorems; only salts (and the GGM seeds they derive
  from) are secret. Both worlds have the same leaf counts. `CountHiding.lean`
  and `redacted_hidden_blocks_blinded` cover hiding the pre-fork leaf count.

  1. `redacted_seeds_structure`: every seed carried by a redacted witness is the
     GGM node of an aligned block whose leaves are *all* revealed by it.
     `VerbatimInside.seedInside` is the counterpart for witnesses kept verbatim.
  2. `crossFork_salt_not_derivable`: the union of the seeds and pads of *all*
     `A` witnesses (`ForkWitness`: redacted or verbatim, any number, any sessions)
     derives no salt of any leaf outside `A`.
  3. `crossFork_secrecy`: symbolic static equivalence. No equality test over the
     witnesses changes when `B`'s contents are relabelled.
  4. `crossFork_relabelled_world`: the relabelled frame is exactly the frame of
     honest `A` witnesses in the world where `B` holds relabelled contents, and
     `crossFork_worlds_indistinguishable` states the two-world form.
  5. `CrossForkExample.crossFork_nonvacuous`: a kernel-checked instance of every
     hypothesis and every seed mode, with a hidden `B` leaf.
     `prefix_seed_unauthenticated` shows why verbatim seeds must be assumed honest.

  `design/cross-fork-secrecy.md` lifts this to a random-oracle bound.
-/
import TwinPeaks.Impl.Refinement

namespace TwinPeaks

/-! ## 1. GGM seed provenance -/

/-- The session root a symbolic seed was derived from. -/
def SymSeed.rootId {SeqId : Type} : SymSeed SeqId → Nat
  | .root k        => k
  | .left s _ _ _  => s.rootId
  | .right s _ _ _ => s.rootId

/-- The sequence ID bound into the last derivation step of a seed; `none` for a root. -/
def SymSeed.outerSeqId {SeqId : Type} : SymSeed SeqId → Option SeqId
  | .root _          => none
  | .left _ sid _ _  => some sid
  | .right _ sid _ _ => some sid

/-- GGM derivation never leaves its session: a descendant seed has the same root as its ancestor. -/
theorem IsSeedDescendant.rootId_eq {SeqId : Type} {a b : SymSeed SeqId}
    (h : IsSeedDescendant a b) : b.rootId = a.rootId := by
  induction h with
  | refl => rfl
  | stepL _ _ _ _ ih => exact ih
  | stepR _ _ _ _ ih => exact ih

/-- `deriveSubseed` stays inside the session of the seed it starts from. -/
theorem deriveSubseed_rootId {SeqId : Type} (sid : SeqId) (hAnc pAnc : Nat)
    (sAnc : SymSeed SeqId) (hSub pSub : Nat) :
    (deriveSubseed SymSeed.left SymSeed.right sid hAnc pAnc sAnc hSub pSub).rootId = sAnc.rootId :=
  (deriveSubseed_isDescendant sid hAnc pAnc sAnc hSub pSub).rootId_eq

/-- Every ancestor of a derived seed is an ancestor of the starting seed, or a node made on the
    way down: such a node binds `sid` and lies strictly below height `hAnc`. -/
theorem deriveSubseed_ancestor {SeqId : Type} (sid : SeqId) (a : SymSeed SeqId)
    (hAnc pAnc : Nat) (sAnc : SymSeed SeqId) (hSub pSub : Nat)
    (h : IsSeedDescendant a (deriveSubseed SymSeed.left SymSeed.right sid hAnc pAnc sAnc hSub pSub)) :
    IsSeedDescendant a sAnc ∨
      (a.outerSeqId = some sid ∧ ∃ b, a.outerBlock = some b ∧ b.h < hAnc) := by
  by_cases hle : hAnc ≤ hSub
  · rw [deriveSubseed.eq_def] at h
    simp only [hle, ↓reduceIte] at h
    exact .inl h
  · obtain ⟨c, rfl⟩ : ∃ c, hAnc = c + 1 := ⟨hAnc - 1, by omega⟩
    rw [deriveSubseed.eq_def] at h
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel] at h
    split at h
    · rcases deriveSubseed_ancestor sid a c _ _ hSub pSub h with h | ⟨hs, b, hb, hlt⟩
      · cases h with
        | refl => exact .inr ⟨rfl, _, rfl, Nat.lt_succ_self c⟩
        | stepL _ _ _ h => exact .inl h
      · exact .inr ⟨hs, b, hb, by omega⟩
    · rcases deriveSubseed_ancestor sid a c _ _ hSub pSub h with h | ⟨hs, b, hb, hlt⟩
      · cases h with
        | refl => exact .inr ⟨rfl, _, rfl, Nat.lt_succ_self c⟩
        | stepR _ _ _ h => exact .inl h
      · exact .inr ⟨hs, b, hb, by omega⟩
termination_by hAnc - hSub

/-- The written leaves `[0, n)` of a signed tree. Leaf values at indices `≥ n` are placeholders
    that no hash covers (`padTreeHash`). -/
def writtenLeaves {Domain Digest Hash Seed SeqId PubKey : Type}
    (st : SignedTree Domain Digest Hash Seed SeqId PubKey) : List (Nat × (Digest × Seed)) :=
  (treeLeaves st.tree).filter fun e => decide (e.1 < st.n)

theorem mem_writtenLeaves {Domain Digest Hash Seed SeqId PubKey : Type}
    {st : SignedTree Domain Digest Hash Seed SeqId PubKey} {e : Nat × (Digest × Seed)} :
    e ∈ writtenLeaves st ↔ e ∈ treeLeaves st.tree ∧ e.1 < st.n := by
  simp [writtenLeaves]

/-- Every leaf of a dyadic subtree at `(h, p)` has an index in `[p, p + 2^h)`. -/
theorem treeLeaves_bounds {L : Type} {h p : Nat} (t : DyadicTree L h p) :
    ∀ x ∈ treeLeaves t, p ≤ x.1 ∧ x.1 < p + 2 ^ h := by
  induction t with
  | leaf p₀ v => intro x hx; simp [treeLeaves] at hx; subst hx; simp
  | @node h' p' l r ihl ihr =>
    intro x hx
    simp only [treeLeaves, List.mem_append] at hx
    rcases hx with hl | hr
    · have := ihl x hl; rw [Nat.pow_succ]; omega
    · have := ihr x hr; rw [Nat.pow_succ]; omega

end TwinPeaks

namespace TwinPeaks.Impl

open TwinPeaks

/-! ## 2. Seeds carried by a redacted witness -/

/-- Every seed of a verifying redacted (`seedMode = .revealed`) proof is the honest GGM node
    `seed(b)` of an aligned block `b` *all* of whose leaves the proof reveals. -/
theorem redacted_seeds_structure {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × (SymSeed SeqId)))
    (hver : verifyProofDetail ops domain proof id = some (root, rev))
    (hrm : proof.seedMode = .revealed)
    (st : SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey) (rootSeed : SymSeed SeqId)
    (hhonest : ∀ idx d s, (idx, (d, s)) ∈ writtenLeaves st →
        s = deriveSubseed ops.ggmLeft ops.ggmRight proof.seqId 64 0 rootSeed 0 idx)
    (hrev_in : ∀ idx r salt, (idx, r, salt) ∈ rev → (idx, (r, salt)) ∈ writtenLeaves st) :
    ∀ s ∈ proof.seeds, ∃ b : Peak, b.h ≤ 64 ∧ b.Aligned ∧ b.endExcl ≤ 2 ^ 64 ∧
      (∀ i, b.ContainsIndex i → ∃ r salt, (i, r, salt) ∈ rev) ∧
      s = deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed b.h b.p := by
  have hcons_in_cov : ∀ pos0 runs0 s0 h0 e0 res0,
      parseRuns ops proof.seqId id none pos0 runs0 s0 h0 e0 = some res0 →
      res0.remSeeds = [] →
      ∀ s ∈ s0, ∃ b, (b, s) ∈ res0.revealedCover ∧
        b.endExcl ≤ pos0 + runs0.foldr (fun rc acc => rc.2 + acc) 0 := by
    intro pos0 runs0
    induction runs0 generalizing pos0 with
    | nil =>
      intro s0 _ _ _ hp' hrem' s hs
      dsimp [parseRuns] at hp'; injection hp' with hp'; subst hp'
      dsimp at hrem'; rw [hrem'] at hs; cases hs
    | cons hd tl ihr =>
      intro s0 h0 e0 res0 hp' hrem' s hs
      rcases hd with ⟨isHid, c0⟩
      cases isHid with
      | true =>
        dsimp [parseRuns] at hp'; split at hp'; · cases hp'
        · cases h1 : parseRuns ops proof.seqId id none (pos0 + c0) tl s0 _ e0 with
          | none => rw [h1] at hp'; cases hp'
          | some t0 =>
            rw [h1] at hp'; injection hp' with hp'; subst hp'
            rcases ihr (pos0 + c0) s0 _ e0 t0 h1 hrem' s hs with ⟨b, hb, hbe⟩
            exact ⟨b, hb, by dsimp; omega⟩
      | false =>
        dsimp [parseRuns] at hp'
        cases ho : obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId none (cover pos0 c0) s0 with
        | none => rw [ho] at hp'; cases hp'
        | some bp =>
          rcases bp with ⟨bS, rS⟩
          rw [ho] at hp'; dsimp only at hp'
          unfold obtainBlockSeeds at ho
          dsimp only at ho
          split at ho; · cases ho
          · injection ho with hbp; injection hbp with hbS hrS; subst hbS; subst hrS
            split at hp'; · cases hp'
            · cases h1 : parseRuns ops proof.seqId id none (pos0 + c0) tl
                  (s0.drop (cover pos0 c0).length) h0 (e0.drop c0) with
              | none => rw [h1] at hp'; cases hp'
              | some t0 =>
                rw [h1] at hp'; injection hp' with hp'; subst hp'
                have hsplit_s : s0 = s0.take (cover pos0 c0).length ++ s0.drop (cover pos0 c0).length :=
                  (List.take_append_drop _ _).symm
                rw [hsplit_s, List.mem_append] at hs
                rcases hs with hcur_s | htl_s
                · rcases List.mem_iff_getElem.mp hcur_s with ⟨i, hi, hg⟩
                  have hlt : i < (cover pos0 c0).length := by rw [List.length_take] at hi; omega
                  have hbnd := ValidTiling.mem_bounds (cover_validTiling pos0 c0) (List.getElem_mem hlt)
                  refine ⟨(cover pos0 c0)[i], List.mem_append_left _ ?_, by dsimp; have := hbnd.2.2; omega⟩
                  rw [List.mem_iff_getElem]
                  refine ⟨i, by rw [List.length_zip, List.length_take]; omega,
                    by rw [List.getElem_zip, hg]⟩
                · rcases ihr (pos0 + c0) _ h0 _ t0 h1 hrem' s htl_s with ⟨b, hb, hbe⟩
                  exact ⟨b, List.mem_append_right _ hb, by dsimp; omega⟩
  unfold verifyProofDetail at hver
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr] at hver
  | true =>
    rcases headerChecksOk_unpack ops proof hhdr with ⟨_, hh64, huw, _, _, hsum, _⟩
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
    have hwc_rev : wideCoverForProof proof = some (none, proof.seeds) := by
      unfold wideCoverForProof; rw [hrm]
    rw [hwc_rev] at hver; dsimp only at hver
    cases hpr : parseRuns ops proof.seqId id none 0 (expandRuns proof.firstHidden proof.runLengths)
        proof.seeds proof.hashes proof.entries with
    | none => rw [hpr] at hver; cases hver
    | some parsed =>
      rw [hpr] at hver; dsimp only at hver
      by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty ||
          !parsed.remEntries.isEmpty) = true
      · simp [hrem] at hver
      · have hremS : parsed.remSeeds = [] := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
          exact Classical.byContradiction fun h => hrem (Or.inl (Or.inl h))
        have hrev_eq : parsed.revealed = rev := by
          simp only [hrem] at hver
          cases hstk : feedBlocks ops.hashNode []
              ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten)
                proof.unwritten).map fun bh => (bh.1.h, bh.2)) with
          | nil => rw [hstk] at hver; cases hver
          | cons hd tl =>
            cases tl with
            | cons _ _ => rw [hstk] at hver; cases hver
            | nil =>
              rw [hstk] at hver; dsimp only at hver
              by_cases hc : (hd.1 == proof.height &&
                  ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height)
                    proof.signature) = true
              · simp only [hc, ↓reduceIte] at hver; injection hver with hp
                exact congrArg Prod.snd hp
              · simp only [hc] at hver; cases hver
        have hcov_sp := (parseRuns_revealed_spec ops proof.seqId id none 0
          (expandRuns proof.firstHidden proof.runLengths)
          proof.seeds proof.hashes proof.entries parsed hpr).2.2
        intro s hs
        rcases hcons_in_cov 0 (expandRuns proof.firstHidden proof.runLengths) proof.seeds
            proof.hashes proof.entries parsed hpr hremS s hs with ⟨b, hb_cov, hb_end⟩
        rw [sumLengths_expandRuns, hsum] at hb_end
        rcases hcov_sp b s hb_cov with ⟨hbal, hb_idx⟩
        have hpow64 : 2 ^ proof.height ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
        have hbe64 : b.endExcl ≤ 2 ^ 64 := by omega
        have hbh64 : b.h ≤ 64 := by
          have : 2 ^ b.h ≤ 2 ^ 64 := by dsimp [Peak.endExcl, Peak.size] at hbe64; omega
          exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp this
        have hcovers : ∀ i, b.ContainsIndex i → ∃ r salt, (i, r, salt) ∈ rev := by
          intro i hi
          rcases hb_idx i hi with ⟨r, hr⟩
          rw [hrev_eq] at hr
          exact ⟨r, _, hr⟩
        have hbp_c : b.ContainsIndex b.p :=
          ⟨Nat.le_refl _, by have := b.size_pos; dsimp [Peak.endExcl]; omega⟩
        rcases hb_idx b.p hbp_c with ⟨r₀, hr₀⟩
        rw [hrev_eq] at hr₀
        have hleaf_bp := hrev_in b.p r₀ _ hr₀
        have hsalt_bp := hhonest b.p r₀ _ hleaf_bp
        have hs_eq_target : deriveSubseed SymSeed.left SymSeed.right proof.seqId b.h b.p s 0 b.p =
            deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed 0 b.p := by
          rw [← hggmL, ← hggmR]; exact hsalt_bp
        have hb_sub64 : b.SubsetOf ⟨64, 0⟩ := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega
        have hleaf_sub_b : (Peak.mk 0 b.p).SubsetOf b := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]
          have hsz := b.size_pos; dsimp [Peak.size] at hsz; omega
        have htrans_bp : deriveSubseed SymSeed.left SymSeed.right proof.seqId b.h b.p
            (deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed b.h b.p) 0 b.p =
            deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed 0 b.p :=
          deriveSubseed_trans SymSeed.left SymSeed.right proof.seqId ⟨64, 0⟩ b ⟨0, b.p⟩ rootSeed
            (Nat.dvd_zero _) hbal (Nat.zero_le _) hbh64 hleaf_sub_b hb_sub64
        have hder_inj : ∀ h₀ p₀ x₁ x₂,
            deriveSubseed SymSeed.left SymSeed.right proof.seqId h₀ p₀ x₁ 0 p₀ =
            deriveSubseed SymSeed.left SymSeed.right proof.seqId h₀ p₀ x₂ 0 p₀ → x₁ = x₂ := by
          intro h₀
          induction h₀ with
          | zero => intro p₀ x₁ x₂ h0; simp [deriveSubseed.eq_def] at h0; exact h0
          | succ c' ihd =>
            intro p₀ x₁ x₂ h0
            rw [deriveSubseed.eq_def (hAnc := c' + 1), deriveSubseed.eq_def (hAnc := c' + 1)] at h0
            have hlt : p₀ < p₀ + 2 ^ c' := by have := Nat.two_pow_pos c'; omega
            simp only [↓reduceIte, Nat.add_sub_cancel, hlt] at h0
            have hleft_eq := ihd p₀ _ _ h0
            injection hleft_eq
        exact ⟨b, hbh64, hbal, hbe64, hcovers,
          hder_inj b.h b.p s _ (hs_eq_target.trans htrans_bp.symm)⟩

/-! ## 3. Witnesses a fork may keep -/

section ForkWitness

variable {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}

/-- Blocks whose GGM seeds an unredacted proof of `n` leaves carries (spec §4.1): `cover(0, n)`
    for `Prefix`, `step_block(n)` for `LooseStep`. -/
def unredactedCover (p : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig) : List Peak :=
  let n := 2 ^ p.height - p.unwritten
  match p.seedMode with
  | .revealed  => []
  | .prefix    => peaks n
  | .looseStep => [stepBlock n]

/-- `p` may be kept *verbatim* by a fork to branch `A` (spec §8.3 step 1): it lies wholly inside
    `A`. `st` is the tree it was cut from and `rootSeed` that tree's session root.

    - `seeds_honest` is a real assumption. Verification never looks at a cover seed whose block
      reveals no leaf, so a verifying `Prefix` proof can carry any seed there
      (`CrossForkExample.prefix_seed_unauthenticated`).
    - `inside` covers the hidden leaves too, because the cover seeds derive their salts. -/
structure VerbatimInside (rootSeed : SymSeed SeqId) (inFork : Commit → Bool)
    (st : SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey)
    (p : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig) : Prop where
  seeds_honest : p.seeds = (unredactedCover p).map fun b =>
    deriveSubseed SymSeed.left SymSeed.right st.seqId 64 0 rootSeed b.h b.p
  inside : ∀ i < 2 ^ p.height - p.unwritten,
    ∃ c salt, (i, (c, salt)) ∈ writtenLeaves st ∧ inFork c = true

/-- A witness that a fork to branch `A` may hand out (spec §8.3): it verifies, it reveals only
    commits of `A`, it is either redacted or wholly inside `A`, and a pad it still carries is its
    writer's own.

    A proof redacted for a fork carries no pad (§8.3 step 3). The last clause covers verbatim
    witnesses and fallback forms (§7.2), which keep theirs. -/
def ForkWitness (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (session : SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey → Nat)
    (inFork : Commit → Bool) (domain : Domain)
    (p : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig) : Prop :=
  (∃ root rev, verifyProofDetail ops domain p id = some (root, rev) ∧
    ∀ t ∈ rev, inFork t.2.1 = true) ∧
  (p.seedMode = .revealed ∨
    ∃ st ∈ signedTrees, VerbatimInside (.root (session st)) inFork st p) ∧
  ∀ pad, p.pad = some pad → ∃ st ∈ signedTrees, pad = st.pad

/-- All key material a witness hands its holder: its GGM seeds, and its pad if it has one. -/
def _root_.TwinPeaks.PeakProof.keys (p : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig) :
    List (SymSeed SeqId) :=
  p.seeds ++ p.pad.toList

/-- `s` is the honest GGM node of an aligned block of `st`, and every leaf of that block is a
    written leaf of branch `A`. -/
def SeedInside (rootSeed : SymSeed SeqId) (inFork : Commit → Bool)
    (st : SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey) (s : SymSeed SeqId) : Prop :=
  ∃ b : Peak, b.Aligned ∧ b.endExcl ≤ 2 ^ 64 ∧
    (∀ i, b.ContainsIndex i →
      ∃ c salt, (i, (c, salt)) ∈ writtenLeaves st ∧ inFork c = true) ∧
    s = deriveSubseed SymSeed.left SymSeed.right st.seqId 64 0 rootSeed b.h b.p

/-- Every block of an unredacted proof's cover is aligned and stays inside `[0, n)`. -/
theorem unredactedCover_bounds (p : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig)
    (hn : 1 ≤ 2 ^ p.height - p.unwritten) :
    ∀ b ∈ unredactedCover p, b.Aligned ∧ b.endExcl ≤ 2 ^ p.height - p.unwritten := by
  intro b hb
  unfold unredactedCover at hb
  dsimp only at hb
  split at hb
  · cases hb
  · have := (cover_validTiling 0 _).mem_bounds hb
    exact ⟨this.1, by omega⟩
  · rw [List.mem_singleton.mp hb]
    exact ⟨stepBlock_aligned _ hn, Nat.le_of_eq (stepBlock_endExcl _ hn)⟩

/-- Every seed of a witness wholly inside `A` covers only written leaves of `A`. -/
theorem VerbatimInside.seedInside {rootSeed : SymSeed SeqId} {inFork : Commit → Bool}
    {st : SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey}
    {p : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig}
    (h : VerbatimInside rootSeed inFork st p) (hh : p.height < 64)
    (huw : p.unwritten < 2 ^ p.height) :
    ∀ s ∈ p.seeds, SeedInside rootSeed inFork st s := by
  intro s hs
  rw [h.seeds_honest] at hs
  rcases List.mem_map.mp hs with ⟨b, hb, rfl⟩
  rcases unredactedCover_bounds p (by omega) b hb with ⟨hal, hend⟩
  have hpow : 2 ^ p.height ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨b, hal, by omega, fun i hi => h.inside i (Nat.lt_of_lt_of_le hi.2 hend), rfl⟩

/-- Every seed of a fork witness, redacted or verbatim, covers only written leaves of `A` in some
    honestly signed tree. -/
theorem ForkWitness.seedInside
    {ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig}
    (hggmL : ops.ggmLeft = SymSeed.left) (hggmR : ops.ggmRight = SymSeed.right)
    (hcr : CollisionResistant ops)
    {signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey)}
    (heuf : EufCma ops signedTrees)
    {session : SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey → Nat}
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, (d, s)) ∈ writtenLeaves st →
        s = deriveSubseed ops.ggmLeft ops.ggmRight st.seqId 64 0 (.root (session st)) 0 idx)
    {inFork : Commit → Bool} {domain : Domain}
    {p : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig}
    (hw : ForkWitness ops signedTrees session inFork domain p) :
    ∀ s ∈ p.seeds, ∃ st ∈ signedTrees, SeedInside (.root (session st)) inFork st s := by
  intro s hs
  rcases hw with ⟨⟨root, rev, hver, hrevA⟩, hrm | ⟨st, hst, hin⟩, _⟩
  · rcases verifyProof_sound ops hcr signedTrees heuf domain p id root rev hver with
      ⟨st, hst, _, _, hseq, _, _, hrev⟩
    have hrev_in : ∀ idx r salt, (idx, r, salt) ∈ rev → (idx, (r, salt)) ∈ writtenLeaves st :=
      fun idx r salt h => mem_writtenLeaves.mpr (hrev idx r salt h).symm
    have hh := hhonest st hst
    rw [hseq] at hh
    rcases redacted_seeds_structure ops hggmL hggmR domain p root rev hver hrm st
        (.root (session st)) hh hrev_in s hs with ⟨b, _, hal, hend, hcov, rfl⟩
    refine ⟨st, hst, b, hal, hend, fun i hi => ?_, by rw [hseq]⟩
    rcases hcov i hi with ⟨r, salt, hmem⟩
    exact ⟨r, salt, hrev_in i r salt hmem, hrevA _ hmem⟩
  · have hhdr : headerChecksOk ops p = true := by
      cases h : headerChecksOk ops p with
      | true => rfl
      | false => simp [verifyProofDetail, h] at hver
    rcases headerChecksOk_unpack ops p hhdr with ⟨_, hh, huw, _⟩
    exact ⟨st, hst, hin.seedInside hh huw s hs⟩

end ForkWitness

/-! ## 4. Cross-fork salt secrecy -/

/-- **Cross-Fork Salt Secrecy.**
    Let `witnesses` be *any* collection of fork witnesses for branch `A` (`inFork`), redacted or
    kept verbatim. Then the union of *all* their seeds and pads derives the salt of **no** written
    leaf outside `A`, in any honestly signed tree, in any session.

    Assumptions on the honest writer:
    - `hhonest`: each tree's salts come from its session root `SymSeed.root (session st)`;
    - `hpadSep`: no pad derives a leaf salt (`K_PAD` is separate from the GGM keys, §3.3);
    - `hconsistent`: two trees of the same session agree on the commit at each index
      (a session is one append-only log, so its trees are prefixes of each other);
    - `hheight`: heights are at most 64 (spec §2, `MAX_LEAVES = 2^63`). -/
theorem crossFork_salt_not_derivable {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (hcr : CollisionResistant ops)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (heuf : EufCma ops signedTrees)
    (session : SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, (d, s)) ∈ writtenLeaves st →
        s = deriveSubseed ops.ggmLeft ops.ggmRight st.seqId 64 0 (.root (session st)) 0 idx)
    (hpadSep : ∀ st ∈ signedTrees, ∀ sid k i, ¬ IsSeedDescendant st.pad
        (deriveSubseed ops.ggmLeft ops.ggmRight sid 64 0 (.root k) 0 i))
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, (c₁, s₁)) ∈ writtenLeaves st₁ →
          (idx, (c₂, s₂)) ∈ writtenLeaves st₂ → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Domain)
    (witnesses : List (PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig))
    (hwit : ∀ p ∈ witnesses, ForkWitness ops signedTrees session inFork domain p) :
    ∀ st ∈ signedTrees, ∀ j c s, (j, (c, s)) ∈ writtenLeaves st →
      inFork c = false → ¬ DerivableFrom (witnesses.flatMap (·.keys)) s := by
  intro st hst j c s hleaf hout hder
  rw [derivableFrom_iff_descendant] at hder
  rcases hder with ⟨s', hs'_mem, hdesc⟩
  rcases List.mem_flatMap.mp hs'_mem with ⟨p, hp, hs'p⟩
  have hs_eq := hhonest st hst j c s hleaf
  rcases List.mem_append.mp hs'p with hs'p | hs'p
  case inr =>
    rcases (hwit p hp).2.2 s' (by simpa using hs'p) with ⟨stp, hstp, rfl⟩
    exact hpadSep stp hstp _ _ _ (hs_eq ▸ hdesc)
  rcases (hwit p hp).seedInside hggmL hggmR hcr heuf hhonest s' hs'p with
    ⟨stp, hstp, b, hbal, hbe64, hcov, rfl⟩
  rw [hggmL, hggmR] at hs_eq
  subst hs_eq
  have hsess : session st = session stp := by
    have := hdesc.rootId_eq
    rw [deriveSubseed_rootId, deriveSubseed_rootId] at this
    simpa [SymSeed.rootId] using this
  have hj64 : j < 2 ^ 64 := by
    have hb := (treeLeaves_bounds st.tree _ (mem_writtenLeaves.mp hleaf).1).2
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hheight st hst)
    dsimp at hb; omega
  by_cases hbj : b.ContainsIndex j
  · rcases hcov j hbj with ⟨r, salt, hmem, hin⟩
    have hc_eq := hconsistent st hst stp hstp hsess j c _ r salt hleaf hmem
    subst hc_eq
    simp [hout] at hin
  · have hsub : b.SubsetOf ⟨64, 0⟩ := by
      dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega
    -- `b` misses `j`, so it is a proper block, and its seed binds a sequence ID.
    have hbh : b.h < 64 := by
      refine Classical.byContradiction fun hge => hbj ?_
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_not_lt hge)
      dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size] at hbe64 ⊢; omega
    have hout_b := (deriveSubseed_sym_depth_outer stp.seqId ⟨64, 0⟩ b (.root (session stp))
      (Nat.dvd_zero _) hbal hbh hsub).2
    have hsid : ∀ sid (i : Peak), IsSeedDescendant
        (deriveSubseed SymSeed.left SymSeed.right stp.seqId 64 0 (.root (session stp)) b.h b.p)
        (deriveSubseed SymSeed.left SymSeed.right sid 64 0 (.root (session stp)) i.h i.p) →
        (deriveSubseed SymSeed.left SymSeed.right stp.seqId 64 0 (.root (session stp)) b.h b.p).outerSeqId
          = some sid := by
      intro sid i hd
      rcases deriveSubseed_ancestor sid _ 64 0 _ _ _ hd with h | h
      · generalize deriveSubseed SymSeed.left SymSeed.right stp.seqId 64 0 (.root (session stp)) b.h b.p
          = x at h hout_b
        cases h
        cases hout_b
      · exact h.1
    rw [hsess] at hdesc
    have hseq : stp.seqId = st.seqId :=
      Option.some.inj ((hsid _ b .refl).symm.trans (hsid _ ⟨0, j⟩ hdesc))
    rw [hseq] at hdesc
    exact redacted_salt_not_derivable st.seqId ⟨64, 0⟩ (Nat.dvd_zero _) (.root (session stp)) [b]
      (fun b' hb' => by rw [List.mem_singleton.mp hb']; exact ⟨hbal, hsub⟩)
      j ⟨Nat.zero_le _, by dsimp [Peak.endExcl, Peak.size]; exact hj64⟩
      (fun b' hb' => by rw [List.mem_singleton.mp hb']; exact hbj)
      (by rw [derivableFrom_iff_descendant]; exact ⟨_, List.mem_cons_self .., hdesc⟩)

/-! ## 5. Offline guessing attacks

Low-entropy contents mean the attacker can enumerate candidate digests. A guess for a `B` leaf
can be *checked* only by rebuilding a term that contains it and comparing. We model this as
symbolic static equivalence: hashes are free constructors (ideal, non-invertible), a signature
exposes its message, and the attacker builds terms with *recipes* from:
- the frame `φ` (every hash, entry and signature of every witness),
- any digest at all (all contents are guessable),
- the seeds and pads `K` it holds, plus any GGM descendant of them.

`Msg.rename secret π` rewrites the digest under every **secret-salted** leaf by `π`. If no
secret salt is derivable from `K`, renaming commutes with every recipe, so for injective `π`
the attacker cannot distinguish `φ` from `φ` with `B`'s contents relabelled by `π`. -/

/-- Symbolic terms visible to a witness holder. -/
inductive Msg (Digest : Type) where
  | digest (d : Digest)
  | seed (s : SymSeed Nat)
  | leaf (d : Digest) (salt : SymSeed Nat) (seqId : Nat)
  | node (l r : Msg Digest)
  | unwritten (pad : SymSeed Nat) (h p : Nat)
  | signMsg (domain : Nat) (root : Msg Digest) (seqId height : Nat)
  | sig (pk : Nat) (m : Msg Digest)
  deriving DecidableEq, Repr

/-- How the attacker obtains seeds: one it holds, or a GGM child of one. -/
inductive SeedRecipe where
  | known (i : Nat)
  | left (r : SeedRecipe) (seqId h p : Nat)
  | right (r : SeedRecipe) (seqId h p : Nat)

/-- Run a seed recipe against the attacker's seeds `K`. Fails on an index outside `K`. -/
def SeedRecipe.eval (K : List (SymSeed Nat)) : SeedRecipe → Option (SymSeed Nat)
  | .known i     => K[i]?
  | .left r sid h p  => (r.eval K).map (SymSeed.left · sid h p)
  | .right r sid h p => (r.eval K).map (SymSeed.right · sid h p)

/-- How the attacker builds a term. There is no recipe for `sig`: it has no signing key. -/
inductive Recipe (Digest : Type) where
  | frame (i : Nat)
  | digest (d : Digest)
  | seed (r : SeedRecipe)
  | leaf (d : Digest) (r : SeedRecipe) (seqId : Nat)
  | node (l r : Recipe Digest)
  | unwritten (r : SeedRecipe) (h p : Nat)
  | signMsg (domain : Nat) (root : Recipe Digest) (seqId height : Nat)
  | msgOf (r : Recipe Digest)

/-- Run a term recipe against the attacker's seeds `K` and the frame `φ`. `msgOf` opens a
  signature to its message, since Ed25519 signatures do not hide what they sign. -/
def Recipe.eval {Digest : Type} (K : List (SymSeed Nat)) (φ : List (Msg Digest)) :
    Recipe Digest → Option (Msg Digest)
  | .frame i            => φ[i]?
  | .digest d           => some (.digest d)
  | .seed r             => (r.eval K).map .seed
  | .leaf d r sid       => (r.eval K).map (.leaf d · sid)
  | .node l r           =>
    match l.eval K φ, r.eval K φ with
    | some a, some b => some (.node a b)
    | _, _ => none
  | .unwritten r h p    => (r.eval K).map (.unwritten · h p)
  | .signMsg dom r sid h => (r.eval K φ).map (.signMsg dom · sid h)
  | .msgOf r            =>
    match r.eval K φ with
    | some (.sig _ m) => some m
    | _ => none

/-- Relabel the digest of every leaf whose salt is `secret` by `π`. -/
def Msg.rename {Digest : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Digest → Digest) : Msg Digest → Msg Digest
  | .leaf d s sid        => .leaf (if secret s then π d else d) s sid
  | .node l r            => .node (l.rename secret π) (r.rename secret π)
  | .signMsg dom m sid h => .signMsg dom (m.rename secret π) sid h
  | .sig pk m            => .sig pk (m.rename secret π)
  | m                    => m

/-- Soundness of the seed attacker: any seed a `SeedRecipe` computes from `K` is
  `DerivableFrom K`. -/
theorem SeedRecipe.eval_derivable (K : List (SymSeed Nat)) :
    ∀ (r : SeedRecipe) s, r.eval K = some s → DerivableFrom K s
  | .known i, s, h => DerivableFrom.base (List.mem_of_getElem? h)
  | .left r sid hh p, s, h => by
    simp only [SeedRecipe.eval, Option.map_eq_some_iff] at h
    rcases h with ⟨s', hs', rfl⟩
    exact DerivableFrom.left sid hh p (r.eval_derivable K s' hs')
  | .right r sid hh p, s, h => by
    simp only [SeedRecipe.eval, Option.map_eq_some_iff] at h
    rcases h with ⟨s', hs', rfl⟩
    exact DerivableFrom.right sid hh p (r.eval_derivable K s' hs')

/-- Renaming the contents of secret-salted leaves by an injective `π` is injective on terms. -/
theorem Msg.rename_injective {Digest : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Digest → Digest) (hπ : ∀ a b, π a = π b → a = b) :
    ∀ m₁ m₂ : Msg Digest, m₁.rename secret π = m₂.rename secret π → m₁ = m₂ := by
  intro m₁
  induction m₁ with
  | leaf d₁ s₁ sid₁ =>
    intro m₂ h
    cases m₂ with
    | leaf d₂ s₂ sid₂ =>
      simp only [Msg.rename, Msg.leaf.injEq] at h
      obtain ⟨hd, rfl, rfl⟩ := h
      by_cases hs : secret s₁
      · simp only [hs, ↓reduceIte] at hd; rw [hπ _ _ hd]
      · simp only [hs, ↓reduceIte] at hd; rw [hd]
    | _ => simp only [Msg.rename] at h; cases h
  | node l₁ r₁ ihl ihr =>
    intro m₂ h
    cases m₂ with
    | node l₂ r₂ =>
      simp only [Msg.rename, Msg.node.injEq] at h
      rw [ihl _ h.1, ihr _ h.2]
    | _ => simp only [Msg.rename] at h; cases h
  | signMsg dom₁ m₁ sid₁ ht₁ ih =>
    intro m₂ h
    cases m₂ with
    | signMsg dom₂ m₂ sid₂ ht₂ =>
      simp only [Msg.rename, Msg.signMsg.injEq] at h
      rw [h.1, ih _ h.2.1, h.2.2.1, h.2.2.2]
    | _ => simp only [Msg.rename] at h; cases h
  | sig pk₁ m₁ ih =>
    intro m₂ h
    cases m₂ with
    | sig pk₂ m₂ =>
      simp only [Msg.rename, Msg.sig.injEq] at h
      rw [h.1, ih _ h.2]
    | _ => simp only [Msg.rename] at h; cases h
  | digest d₁ =>
    intro m₂ h
    cases m₂ with
    | digest d₂ => simp only [Msg.rename] at h; exact h
    | _ => simp only [Msg.rename] at h; cases h
  | seed s₁ =>
    intro m₂ h
    cases m₂ with
    | seed s₂ => simp only [Msg.rename] at h; exact h
    | _ => simp only [Msg.rename] at h; cases h
  | unwritten pad₁ h₁ p₁ =>
    intro m₂ h
    cases m₂ with
    | unwritten pad₂ h₂ p₂ => simp only [Msg.rename] at h; exact h
    | _ => simp only [Msg.rename] at h; cases h

/-- Renaming commutes with every attacker recipe, provided no secret salt is derivable. -/
theorem Recipe.eval_rename {Digest : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Digest → Digest) (K : List (SymSeed Nat)) (φ : List (Msg Digest))
    (hK : ∀ s, DerivableFrom K s → ¬ secret s) :
    ∀ R : Recipe Digest,
      R.eval K (φ.map (Msg.rename secret π)) = (R.eval K φ).map (Msg.rename secret π) := by
  intro R
  induction R with
  | frame i => simp [Recipe.eval]
  | digest d => simp [Recipe.eval, Msg.rename]
  | seed r => cases h : r.eval K <;> simp [Recipe.eval, h, Msg.rename]
  | leaf d r sid =>
    cases h : r.eval K with
    | none => simp [Recipe.eval, h]
    | some s =>
      have hns := hK s (SeedRecipe.eval_derivable K r s h)
      simp [Recipe.eval, h, Msg.rename, hns]
  | node l r ihl ihr =>
    simp only [Recipe.eval, ihl, ihr]
    cases l.eval K φ <;> cases r.eval K φ <;> simp [Msg.rename]
  | unwritten r h p => cases hr : r.eval K <;> simp [Recipe.eval, hr, Msg.rename]
  | signMsg dom r sid h ih =>
    simp only [Recipe.eval, ih]
    cases r.eval K φ <;> simp [Msg.rename]
  | msgOf r ih =>
    simp only [Recipe.eval, ih]
    cases hr : r.eval K φ with
    | none => simp
    | some m =>
      cases m <;> simp [Msg.rename]

/-- **Guessing indistinguishability.** If the attacker's seeds derive no secret salt, then for
    every injective relabelling `π`, every equality test the attacker can run has the same
    outcome on `φ` and on `φ` with the secret-salted digests relabelled. -/
theorem guessing_indistinguishable {Digest : Type} (secret : SymSeed Nat → Prop)
    [DecidablePred secret] (π : Digest → Digest) (hπ : ∀ a b, π a = π b → a = b)
    (K : List (SymSeed Nat)) (φ : List (Msg Digest))
    (hK : ∀ s, DerivableFrom K s → ¬ secret s) (R₁ R₂ : Recipe Digest) :
    R₁.eval K φ = R₂.eval K φ ↔
      R₁.eval K (φ.map (Msg.rename secret π)) = R₂.eval K (φ.map (Msg.rename secret π)) := by
  rw [Recipe.eval_rename secret π K φ hK, Recipe.eval_rename secret π K φ hK]
  constructor
  · intro h; rw [h]
  · intro h
    cases h₁ : R₁.eval K φ <;> cases h₂ : R₂.eval K φ <;> rw [h₁, h₂] at h <;> simp at h
    all_goals first | rfl | exact congrArg some (Msg.rename_injective secret π hπ _ _ h)

/-! ## 6. End-to-end: Twin Peaks over symbolic hashes -/

/-- Twin Peaks with every hash, signing message and signature a free symbolic term.
    A signature verifies only on a message its key holder signed (`signed`).

    `hashPad` stands in for `pad_n = BLAKE3_KEYED(K_PAD, K_root ‖ BE8(n))`. Height 65 lies above
    the GGM root (height 64), so no GGM seed equals or derives it, and it derives no salt. -/
def msgOps (Commit : Type) [DecidableEq Commit] (signed : Nat → Msg Commit → Bool) :
    CryptoOps Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat Nat (Msg Commit) where
  hashLeaf          := .leaf
  hashNode          := .node
  hashUnwritten     := .unwritten
  hashPad s n       := .left s 0 65 n
  hashSign dom r sid h := .signMsg dom r sid h
  hashSeq s         := s.rootId
  ggmLeft           := SymSeed.left
  ggmRight          := SymSeed.right
  pubOf             := id
  validPub _        := true
  sign sk m         := .sig sk m
  verify pk m σ     := σ == .sig pk m && signed pk m

/-- Hashing a tree never consults the signature oracle. -/
theorem padTreeHash_signed {Commit : Type} [DecidableEq Commit] (sg sg' : Nat → Msg Commit → Bool)
    (sid : Nat) (pad : SymSeed Nat) (n : Nat) {h p : Nat}
    (t : DyadicTree (Commit × SymSeed Nat) h p) :
    padTreeHash (msgOps Commit sg) sid pad n t = padTreeHash (msgOps Commit sg') sid pad n t := by
  induction t with
  | leaf p v => rfl
  | node l r ihl ihr => simp only [padTreeHash, ihl, ihr]; rfl

/-- The message an honest writer signs for `st`. -/
def signedMsg {Commit : Type} [DecidableEq Commit]
    (st : SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat) : Msg Commit :=
  .signMsg st.domain
    (padTreeHash (msgOps Commit fun _ _ => false) st.seqId st.pad st.n st.tree) st.seqId st.height

/-- The signing messages the honest key holders actually signed: symbolic EUF-CMA. -/
def honestSigned {Commit : Type} [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat))
    (pk : Nat) (m : Msg Commit) : Bool :=
  signedTrees.any fun st => st.author == pk && m == signedMsg st

/-- The symbolic hash operations are collision resistant: hashes are free constructors, so equal
  outputs have equal inputs. -/
theorem msgOps_collisionResistant (Commit : Type) [DecidableEq Commit]
    (signed : Nat → Msg Commit → Bool) :
    CollisionResistant (msgOps Commit signed) where
  node_inj := by intro _ _ _ _ h; injection h with h₁ h₂; exact ⟨h₁, h₂⟩
  leaf_inj := by intro _ _ _ _ _ h; injection h with h₁ h₂; exact ⟨h₁, h₂⟩
  leaf_ne_unwritten := by intro _ _ _ _ _ _ h; cases h
  node_ne_unwritten := by intro _ _ _ _ _ h; cases h
  sign_inj := by intro _ _ _ _ _ _ _ _ _ _ h; injection h with h₁ h₂ h₃ h₄; exact ⟨h₁, h₂, h₃, h₄⟩

/-- With `signed := honestSigned signedTrees`, EUF-CMA *holds* (it is not assumed). -/
theorem msgOps_eufCma {Commit : Type} [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat)) :
    EufCma (msgOps Commit (honestSigned signedTrees)) signedTrees := by
  intro pk msg sig _ hv
  simp only [msgOps, honestSigned, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨_, st, hst, hauth, hmsg⟩
  refine ⟨st, hst, hauth, ?_⟩
  rw [hmsg, signedMsg, padTreeHash_signed _ (honestSigned signedTrees)]
  rfl

/-- A symbolic pad derives no leaf salt, in any session: pads sit at height 65, and every step
    of a salt's derivation is below height 64. -/
theorem msgOps_padSeparated (Commit : Type) [DecidableEq Commit]
    (signed : Nat → Msg Commit → Bool) (k n sid k' i : Nat) :
    ¬ IsSeedDescendant ((msgOps Commit signed).hashPad (.root k) n)
      (deriveSubseed SymSeed.left SymSeed.right sid 64 0 (.root k') 0 i) := by
  intro h
  rcases deriveSubseed_ancestor sid _ 64 0 _ _ _ h with h | ⟨_, b, hb, hlt⟩
  · cases h
  · simp only [msgOps, SymSeed.outerBlock, Option.some.injEq] at hb
    subst hb
    simp at hlt

/-- Everything a holder of `witnesses` sees, other than seeds: hashes, revealed digests and
    signatures. Seeds and pads are the attacker's key material `K`. -/
def witnessFrame {Commit : Type}
    (witnesses : List (PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit))) :
    List (Msg Commit) :=
  witnesses.flatMap fun p => p.hashes ++ p.entries.map .digest ++ [p.signature]

/-- Salts of written leaves outside branch `A`. -/
def OutsideSalt {Commit : Type} (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat))
    (inFork : Commit → Bool) (s : SymSeed Nat) : Prop :=
  ∃ st ∈ signedTrees, ∃ j c, (j, (c, s)) ∈ writtenLeaves st ∧ inFork c = false

/-- **Cross-Fork Secrecy.**
    A peer holding *all* the fork witnesses for branch `A` (any number, from any sessions),
    and able to guess every possible commit digest, cannot test a single guess about branch
    `B`: every equality check it can compute from the witnesses has the same outcome when the
    contents of every leaf outside `A` are relabelled by any injective `π`.

    The shape of `B` (positions, run lengths, height) is public by design and is not hidden. -/
theorem crossFork_secrecy {Commit : Type} [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, (d, s)) ∈ writtenLeaves st →
        s = deriveSubseed SymSeed.left SymSeed.right st.seqId 64 0 (.root (session st)) 0 idx)
    (hpad : ∀ st ∈ signedTrees,
        st.pad = (msgOps Commit (honestSigned signedTrees)).hashPad (.root (session st)) st.n)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, (c₁, s₁)) ∈ writtenLeaves st₁ →
          (idx, (c₂, s₂)) ∈ writtenLeaves st₂ → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Nat)
    (witnesses : List (PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit)))
    (hwit : ∀ p ∈ witnesses,
        ForkWitness (msgOps Commit (honestSigned signedTrees)) signedTrees session inFork domain p)
    [DecidablePred (OutsideSalt signedTrees inFork)]
    (π : Commit → Commit) (hπ : ∀ a b, π a = π b → a = b)
    (R₁ R₂ : Recipe Commit) :
    let K := witnesses.flatMap (·.keys)
    let φ := witnessFrame witnesses
    R₁.eval K φ = R₂.eval K φ ↔
      R₁.eval K (φ.map (Msg.rename (OutsideSalt signedTrees inFork) π)) =
        R₂.eval K (φ.map (Msg.rename (OutsideSalt signedTrees inFork) π)) := by
  intro K φ
  refine guessing_indistinguishable _ π hπ K φ ?_ R₁ R₂
  rintro s hder ⟨st, hst, j, c, hleaf, hout⟩
  exact crossFork_salt_not_derivable (msgOps Commit (honestSigned signedTrees)) rfl rfl
    (msgOps_collisionResistant Commit _) signedTrees (msgOps_eufCma signedTrees) session hhonest
    (fun st hst sid k i => hpad st hst ▸ msgOps_padSeparated Commit _ _ _ sid k i)
    hconsistent hheight inFork domain witnesses hwit st hst j c s hleaf hout hder

/-! ## 7. The relabelled world

`crossFork_secrecy` compares `φ` with `φ.map rename`. This section shows `φ.map rename` is not an
arbitrary term list: it is exactly the frame of the `A` witnesses in the world `W'` whose branch
`B` holds `π`-relabelled contents (signed by the same writers). So the attacker cannot tell `W`
from `W'` (`crossFork_worlds_indistinguishable`). -/

/-- Map a function over the leaves of a dyadic tree, keeping its height and position. -/
def DyadicTree.map {L L' : Type} (f : L → L') : {h p : Nat} → DyadicTree L h p → DyadicTree L' h p
  | 0, _, .leaf p v => .leaf p (f v)
  | _ + 1, _, .node l r => .node (DyadicTree.map f l) (DyadicTree.map f r)

/-- Mapping a function over a tree's leaves maps it over `treeLeaves`, and leaves the indices
  unchanged. -/
theorem treeLeaves_map {L L' : Type} (f : L → L') {h p : Nat} (t : DyadicTree L h p) :
    treeLeaves (DyadicTree.map f t) = (treeLeaves t).map (Prod.map id f) := by
  induction t with
  | leaf p v => rfl
  | node l r ihl ihr => simp [DyadicTree.map, treeLeaves, ihl, ihr]

/-- Replace the digest of a leaf by `π d` when its salt is `secret`. Salts are unchanged. -/
def relabelLeaf {Commit : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Commit → Commit) (v : Commit × SymSeed Nat) : Commit × SymSeed Nat :=
  (if secret v.2 then π v.1 else v.1, v.2)

/-- Hashing a relabelled tree gives the renamed hash of the original tree. Relabelling the contents
  commutes with `padTreeHash`. Padding hashes contain no digest, so they do not change. -/
theorem padTreeHash_relabel {Commit : Type} [DecidableEq Commit] (sg : Nat → Msg Commit → Bool)
    (secret : SymSeed Nat → Prop) [DecidablePred secret] (π : Commit → Commit)
    (sid : Nat) (pad : SymSeed Nat) (n : Nat) {h p : Nat}
    (t : DyadicTree (Commit × SymSeed Nat) h p) :
    padTreeHash (msgOps Commit sg) sid pad n (DyadicTree.map (relabelLeaf secret π) t) =
      (padTreeHash (msgOps Commit sg) sid pad n t).rename secret π := by
  induction t with
  | leaf p v =>
    by_cases hp : n ≤ p <;>
      simp [DyadicTree.map, padTreeHash, hashTreeLeaf, relabelLeaf, msgOps, Msg.rename, hp]
  | @node h p l r ihl ihr =>
    by_cases hp : n ≤ p
    · simp [DyadicTree.map, padTreeHash, msgOps, Msg.rename, hp]
    · simp only [DyadicTree.map, padTreeHash, hp, ↓reduceIte, ihl, ihr]
      rfl

/-- The same signed tree with every secret-salted leaf relabelled by `π`. Domain, author,
  sequence, length, height and pad are unchanged. This is the tree an honest writer would
  have built in the relabelled world `W'`. -/
def SignedTree.relabel {Commit : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Commit → Commit) (st : SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat) :
    SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat where
  domain := st.domain
  author := st.author
  seqId  := st.seqId
  n      := st.n
  height := st.height
  pad    := st.pad
  tree   := DyadicTree.map (relabelLeaf secret π) st.tree
  hn_le  := st.hn_le
  height_lt_256 := st.height_lt_256

/-- Rename the hash terms and the signature of a proof. The shape, the seeds and the
  revealed digests are unchanged. -/
def PeakProof.rename {Commit : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Commit → Commit) (p : PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit)) :
    PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit) :=
  { p with hashes := p.hashes.map (Msg.rename secret π), signature := p.signature.rename secret π }

/-- The frame of renamed witnesses is the renamed frame of the original witnesses. -/
theorem witnessFrame_rename {Commit : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Commit → Commit) (ws : List (PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit))) :
    witnessFrame (ws.map (PeakProof.rename secret π)) = (witnessFrame ws).map (Msg.rename secret π) := by
  simp only [witnessFrame, List.flatMap_map, List.map_flatMap, List.map_append, List.map_map]
  congr 1

/-- An injective renaming preserves equality tests between terms. -/
theorem rename_beq {Digest : Type} [DecidableEq Digest] (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Digest → Digest) (hπ : ∀ a b, π a = π b → a = b) (a b : Msg Digest) :
    (a.rename secret π == b.rename secret π) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.rename secret π ≠ b.rename secret π := fun he => h (Msg.rename_injective secret π hπ _ _ he)
    rw [beq_false_of_ne this, beq_false_of_ne h]

section RelabelledWorld

variable {Commit : Type} (secret : SymSeed Nat → Prop) [DecidablePred secret]
    (π : Commit → Commit)

/-- Renaming commutes with one step of the stack-based Merkle fold. -/
theorem pushAndMerge_rename (stack : List (Nat × Msg Commit)) (h : Nat) (x : Msg Commit) :
    pushAndMerge Msg.node (stack.map (Prod.map id (Msg.rename secret π))) h (x.rename secret π) =
      (pushAndMerge Msg.node stack h x).map (Prod.map id (Msg.rename secret π)) := by
  induction stack generalizing h x with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨topH, left⟩ := e
    simp only [List.map_cons, Prod.map, id, pushAndMerge]
    by_cases hh : (topH == h && decide (h < 63)) = true
    · simp only [hh, ↓reduceIte]
      rw [← ih]; rfl
    · simp [hh]

/-- Renaming commutes with folding a list of blocks into the Merkle stack. -/
theorem feedBlocks_rename (stack xs : List (Nat × Msg Commit)) :
    feedBlocks Msg.node (stack.map (Prod.map id (Msg.rename secret π)))
        (xs.map (Prod.map id (Msg.rename secret π))) =
      (feedBlocks Msg.node stack xs).map (Prod.map id (Msg.rename secret π)) := by
  induction xs generalizing stack with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨h, x⟩ := e
    simp only [List.map_cons, Prod.map, id, feedBlocks]
    rw [← ih, ← pushAndMerge_rename]

/-- Padding hashes contain no digest, so renaming leaves the padding blocks unchanged. -/
theorem unwrittenBlocks_rename [DecidableEq Commit] (sg sg' : Nat → Msg Commit → Bool)
    (pad : Option (SymSeed Nat)) (n u : Nat) :
    unwrittenBlocks (msgOps Commit sg') pad n u =
      (unwrittenBlocks (msgOps Commit sg) pad n u).map (Prod.map id (Msg.rename secret π)) := by
  cases pad with
  | none => rfl
  | some s => simp only [unwrittenBlocks, List.map_map]; rfl

/-- A renamed message is honestly signed in the relabelled world exactly when the original message
  is honestly signed in the original world. -/
theorem honestSigned_relabel [DecidableEq Commit] (hπ : ∀ a b, π a = π b → a = b)
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat)) (pk : Nat) (m : Msg Commit) :
    honestSigned (signedTrees.map (SignedTree.relabel secret π)) pk (m.rename secret π) =
      honestSigned signedTrees pk m := by
  simp only [honestSigned, List.any_map]
  congr 1; funext st
  have : signedMsg (SignedTree.relabel secret π st) = (signedMsg st).rename secret π := by
    simp only [signedMsg, SignedTree.relabel, padTreeHash_relabel, Msg.rename]
  simp only [Function.comp, this, rename_beq secret π hπ]
  rfl

/-- A set of seeds closed under GGM children (e.g. everything derivable from a key set). -/
structure SeedClosed (P : SymSeed Nat → Prop) : Prop where
  left  : ∀ s sid h p, P s → P (.left s sid h p)
  right : ∀ s sid h p, P s → P (.right s sid h p)

/-- A set closed under GGM children contains every descendant of each of its seeds. -/
theorem SeedClosed.descendant {P : SymSeed Nat → Prop} (hP : SeedClosed P) {a b : SymSeed Nat}
    (hd : IsSeedDescendant a b) (ha : P a) : P b := by
  induction hd with
  | refl => exact ha
  | stepL sid h p _ ih => exact hP.left _ sid h p ih
  | stepR sid h p _ ih => exact hP.right _ sid h p ih

/-- The salts streamed out of a block seed stay inside any child-closed set that holds the block
  seed. -/
theorem streamBlockSalts_closed {P : SymSeed Nat → Prop} (hP : SeedClosed P) (sid : Nat) :
    ∀ h p s, P s → ∀ x ∈ streamBlockSalts SymSeed.left SymSeed.right sid h p s, P x
  | 0, _, s, hs, x, hx => by simp [streamBlockSalts] at hx; exact hx ▸ hs
  | c + 1, p, s, hs, x, hx => by
    simp only [streamBlockSalts, List.mem_append] at hx
    rcases hx with hx | hx
    · exact streamBlockSalts_closed hP sid c p _ (hP.left s sid c p hs) x hx
    · exact streamBlockSalts_closed hP sid c _ _ (hP.right s sid c _ hs) x hx

/-- Expanding a cover of block seeds gives only salts inside any child-closed set that holds the
  cover's seeds. -/
theorem expandBlockSeeds_closed {P : SymSeed Nat → Prop} (hP : SeedClosed P) (sid : Nat) :
    ∀ cov : List (Peak × (SymSeed Nat)), (∀ y ∈ cov, P y.2) →
      ∀ x ∈ expandBlockSeeds SymSeed.left SymSeed.right sid cov, P x
  | [], _, x, hx => by simp [expandBlockSeeds] at hx
  | (b, s) :: rest, hcov, x, hx => by
    simp only [expandBlockSeeds, List.mem_append] at hx
    rcases hx with hx | hx
    · exact streamBlockSalts_closed hP sid b.h b.p s (hcov _ (List.mem_cons_self ..)) x hx
    · exact expandBlockSeeds_closed hP sid rest (fun y hy => hcov y (List.mem_cons_of_mem _ hy)) x hx

/-- If every successful `f` output satisfies `Q`, then so does every element of a successful
  `mapOption f`. -/
theorem mapOption_closed {α β : Type} (f : α → Option β) (Q : β → Prop)
    (hf : ∀ a b, f a = some b → Q b) :
    ∀ xs ys, mapOption f xs = some ys → ∀ y ∈ ys, Q y
  | [], ys, h, y, hy => by simp [mapOption] at h; subst h; cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [mapOption] at h
    split at h
    · rename_i y₀ ys₀ hx hxs
      injection h with h; subst h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hf _ _ hx
      · exact mapOption_closed f Q hf xs ys₀ hxs y hy
    · cases h

/-- Both the block seeds that `obtainBlockSeeds` returns and the seeds it leaves over stay inside a
  child-closed set that holds its inputs. -/
theorem obtainBlockSeeds_closed {P : SymSeed Nat → Prop} (hP : SeedClosed P) (sid : Nat)
    (wc : Option (List (Peak × (SymSeed Nat)))) (hwc : ∀ cov, wc = some cov → ∀ y ∈ cov, P y.2)
    (bs : List Peak) (seeds : List (SymSeed Nat)) (hseeds : ∀ s ∈ seeds, P s)
    (bSeeds rem : List (SymSeed Nat))
    (h : obtainBlockSeeds SymSeed.left SymSeed.right sid wc bs seeds = some (bSeeds, rem)) :
    (∀ s ∈ bSeeds, P s) ∧ (∀ s ∈ rem, P s) := by
  unfold obtainBlockSeeds at h
  cases wc with
  | some cov =>
    simp only at h
    split at h
    · rename_i ys hys
      injection h with h; injection h with h₁ h₂; subst h₁; subst h₂
      refine ⟨mapOption_closed _ P ?_ bs ys hys, hseeds⟩
      intro t s hs
      unfold deriveFromCover at hs
      split at hs
      · rename_i anc sAnc hfind
        injection hs with hs; subst hs
        exact hP.descendant (deriveSubseed_isDescendant _ _ _ _ _ _)
          (hwc cov rfl _ (List.mem_of_find?_eq_some hfind))
      · cases hs
    · cases h
  | none =>
    simp only at h
    split at h
    · cases h
    · injection h with h; injection h with h₁ h₂; subst h₁; subst h₂
      exact ⟨fun s hs => hseeds s (List.mem_of_mem_take hs),
        fun s hs => hseeds s (List.mem_of_mem_drop hs)⟩

/-- Mapping over the payloads commutes with `unitBlocks`. -/
theorem unitBlocks_map {α β : Type} (f : α → β) :
    ∀ (pos : Nat) (xs : List α),
      (unitBlocks pos xs).map (Prod.map id f) = unitBlocks pos (xs.map f)
  | _, [] => rfl
  | pos, x :: xs => by simp [unitBlocks, unitBlocks_map f (pos + 1) xs]


/-- Rename the block hashes and the leftover hashes of a run-parsing result. -/
def ParseResult.rename (r : ParseResult (Msg Commit) Commit (SymSeed Nat)) :
    ParseResult (Msg Commit) Commit (SymSeed Nat) :=
  { r with blocks := r.blocks.map (Prod.map id (Msg.rename secret π)),
           remHashes := r.remHashes.map (Msg.rename secret π) }

/-- Run parsing is natural in the renaming: parsing renamed hashes in the relabelled world gives the
  renamed parse of the original. The seeds must lie in a child-closed set that holds no secret
  salt. -/
theorem parseRuns_rename [DecidableEq Commit] (sg sg' : Nat → Msg Commit → Bool)
    {P : SymSeed Nat → Prop} (hP : SeedClosed P) (sid : Nat) (hPs : ∀ s, P s → ¬ secret s)
    (wc : Option (List (Peak × (SymSeed Nat)))) (hwc : ∀ cov, wc = some cov → ∀ y ∈ cov, P y.2) :
    ∀ runs pos seeds hashes entries, (∀ s ∈ seeds, P s) →
      parseRuns (msgOps Commit sg') sid id wc pos runs seeds (hashes.map (Msg.rename secret π)) entries =
        (parseRuns (msgOps Commit sg) sid id wc pos runs seeds hashes entries).map
          (ParseResult.rename secret π)
  | [], pos, seeds, hashes, entries, _ => rfl
  | (true, c) :: rest, pos, seeds, hashes, entries, hs => by
    simp only [parseRuns, List.length_map]
    split
    · rfl
    · rw [← List.map_drop, parseRuns_rename sg sg' hP sid hPs wc hwc rest (pos + c) seeds _ entries hs]
      cases parseRuns (msgOps Commit sg) sid id wc (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => rfl
      | some tail => simp [ParseResult.rename, ← List.map_take, List.zip_map_right]
  | (false, c) :: rest, pos, seeds, hashes, entries, hs => by
    simp only [parseRuns, msgOps]
    cases hob : obtainBlockSeeds SymSeed.left SymSeed.right sid wc (cover pos c) seeds with
    | none => rfl
    | some bp =>
      obtain ⟨bSeeds, rem⟩ := bp
      obtain ⟨hbS, hrem⟩ := obtainBlockSeeds_closed hP sid wc hwc _ seeds hs bSeeds rem hob
      simp only
      split
      · rfl
      · have ih := parseRuns_rename sg sg' hP sid hPs wc hwc rest (pos + c) rem hashes (entries.drop c) hrem
        simp only [msgOps] at ih
        rw [ih]
        cases parseRuns _ sid id wc (pos + c) rest rem hashes (entries.drop c) with
        | none => rfl
        | some tail =>
          simp only [Option.map_some, ParseResult.rename, List.map_append, unitBlocks_map, List.map_map]
          have hfix : ∀ rs ∈ (entries.take c).zip
              (expandBlockSeeds SymSeed.left SymSeed.right sid ((cover pos c).zip bSeeds)),
              (Msg.leaf (id rs.1) rs.2 sid : Msg Commit).rename secret π = Msg.leaf (id rs.1) rs.2 sid := by
            intro rs hrs
            have hsalt := expandBlockSeeds_closed hP sid _
              (fun y hy => hbS _ (List.of_mem_zip hy).2) _ (List.of_mem_zip hrs).2
            simp [Msg.rename, hPs _ hsalt]
          have hmap : List.map (Msg.rename secret π ∘ fun rs => Msg.leaf (id rs.1) rs.2 sid)
              ((entries.take c).zip
                (expandBlockSeeds SymSeed.left SymSeed.right sid ((cover pos c).zip bSeeds))) =
              List.map (fun rs => (Msg.leaf (id rs.1) rs.2 sid : Msg Commit))
              ((entries.take c).zip
                (expandBlockSeeds SymSeed.left SymSeed.right sid ((cover pos c).zip bSeeds))) :=
            List.map_congr_left hfix
          rw [hmap]


/-- The wide cover depends only on the proof's shape and seeds, so renaming leaves it unchanged. -/
theorem wideCoverForProof_rename
    (p : PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit)) :
    wideCoverForProof (PeakProof.rename secret π p) = wideCoverForProof p := by
  unfold wideCoverForProof
  simp [PeakProof.rename]

/-- The cover and initial seeds that `wideCoverForProof` returns stay inside any set that holds the
  proof's seeds. -/
theorem wideCoverForProof_closed {P : SymSeed Nat → Prop}
    (p : PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit)) (hseeds : ∀ s ∈ p.seeds, P s)
    (wc : Option (List (Peak × (SymSeed Nat)))) (init : List (SymSeed Nat))
    (h : wideCoverForProof p = some (wc, init)) :
    (∀ cov, wc = some cov → ∀ y ∈ cov, P y.2) ∧ ∀ s ∈ init, P s := by
  unfold wideCoverForProof at h
  dsimp only at h
  cases hm : p.seedMode with
  | revealed =>
    simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ hc => (by cases hc), hseeds⟩
  | «prefix» =>
    simp only [hm, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    refine ⟨fun cov hc y hy => ?_, fun _ hc => by cases hc⟩
    simp only [Option.some.injEq] at hc; subst hc
    exact hseeds _ (List.of_mem_zip hy).2
  | looseStep =>
    simp only [hm] at h
    split at h
    · rename_i sStep hss
      simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, rfl⟩ := h
      refine ⟨fun cov hc y hy => ?_, fun _ hc => by cases hc⟩
      simp only [Option.some.injEq] at hc; subst hc
      rw [List.mem_singleton.mp hy]
      exact hseeds _ (by rw [hss]; exact List.mem_singleton_self _)
    · cases h

/-- Verification is natural in the renaming. Verifying the renamed proof in the relabelled world
  gives the renamed result of verifying the original proof. This holds when `π` is injective, the
  signing predicates agree up to renaming, and the proof's seeds lie in a child-closed set that
  holds no secret salt. -/
theorem verifyProofDetail_rename [DecidableEq Commit] (hπ : ∀ a b, π a = π b → a = b)
    (sg sg' : Nat → Msg Commit → Bool) (hsg : ∀ pk m, sg' pk (m.rename secret π) = sg pk m)
    {P : SymSeed Nat → Prop} (hP : SeedClosed P) (hPs : ∀ s, P s → ¬ secret s)
    (domain : Nat) (p : PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit))
    (hseeds : ∀ s ∈ p.seeds, P s) :
    verifyProofDetail (msgOps Commit sg') domain (PeakProof.rename secret π p) id =
      (verifyProofDetail (msgOps Commit sg) domain p id).map (Prod.map (Msg.rename secret π) id) := by
  unfold verifyProofDetail
  have hhdr : headerChecksOk (msgOps Commit sg') (PeakProof.rename secret π p) =
      headerChecksOk (msgOps Commit sg) p := rfl
  rw [hhdr, wideCoverForProof_rename]
  cases headerChecksOk (msgOps Commit sg) p with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hwc : wideCoverForProof p with
    | none => rfl
    | some wi =>
      obtain ⟨wc, init⟩ := wi
      obtain ⟨hwcP, hinit⟩ := wideCoverForProof_closed p hseeds wc init hwc
      simp only
      have hpr := parseRuns_rename secret π sg sg' hP p.seqId hPs wc hwcP
        (expandRuns p.firstHidden p.runLengths) 0 init p.hashes p.entries hinit
      simp only [PeakProof.rename] at hpr ⊢
      rw [hpr]
      cases parseRuns (msgOps Commit sg) p.seqId id wc 0 (expandRuns p.firstHidden p.runLengths) init
          p.hashes p.entries with
      | none => rfl
      | some parsed =>
        simp only [Option.map_some, ParseResult.rename, List.isEmpty_map]
        have hfeed : feedBlocks (msgOps Commit sg').hashNode []
              (List.map (fun bh => (bh.fst.h, bh.snd))
                (List.map (Prod.map id (Msg.rename secret π)) parsed.blocks ++
                  unwrittenBlocks (msgOps Commit sg') p.pad (2 ^ p.height - p.unwritten) p.unwritten)) =
            (feedBlocks (msgOps Commit sg).hashNode []
              (List.map (fun bh => (bh.fst.h, bh.snd))
                (parsed.blocks ++ unwrittenBlocks (msgOps Commit sg) p.pad (2 ^ p.height - p.unwritten)
                  p.unwritten))).map (Prod.map id (Msg.rename secret π)) := by
          rw [unwrittenBlocks_rename secret π sg sg', ← List.map_append, List.map_map]
          have hc : ((fun bh : Peak × Msg Commit => (bh.fst.h, bh.snd)) ∘ Prod.map id (Msg.rename secret π)) =
              (Prod.map id (Msg.rename secret π) ∘ fun bh : Peak × Msg Commit => (bh.fst.h, bh.snd)) := rfl
          rw [hc, ← List.map_map]
          exact feedBlocks_rename secret π [] _
        rw [hfeed]
        split
        · rfl
        · generalize feedBlocks (msgOps Commit sg).hashNode [] _ = fs
          match fs with
          | [] => rfl
          | _ :: _ :: _ => rfl
          | [(topH, root)] =>
            simp only [List.map_cons, List.map_nil, Prod.map, id, msgOps]
            have hsig : (Msg.sig p.author ((Msg.signMsg domain root p.seqId p.height).rename secret π)) =
                (Msg.sig p.author (Msg.signMsg domain root p.seqId p.height)).rename secret π := rfl
            have hmsg : (Msg.signMsg domain (root.rename secret π) p.seqId p.height) =
                (Msg.signMsg domain root p.seqId p.height).rename secret π := rfl
            simp only [hmsg, hsig, rename_beq secret π hπ, hsg]
            by_cases hC : (topH == p.height &&
                (p.signature == Msg.sig p.author (Msg.signMsg domain root p.seqId p.height) &&
                  sg p.author (Msg.signMsg domain root p.seqId p.height))) = true
            · simp only [hC, ↓reduceIte, Option.map_some, Prod.map, id]
            · simp only [hC, Bool.false_eq_true, ↓reduceIte, Option.map_none]


/-- A leaf salt determines its session root and its index. -/
theorem leafSalt_injective {sid₁ sid₂ k₁ k₂ j₁ j₂ : Nat} (hj₁ : j₁ < 2 ^ 64) (hj₂ : j₂ < 2 ^ 64)
    (h : deriveSubseed SymSeed.left SymSeed.right sid₁ 64 0 (.root k₁) 0 j₁ =
      deriveSubseed SymSeed.left SymSeed.right sid₂ 64 0 (.root k₂) 0 j₂) :
    k₁ = k₂ ∧ j₁ = j₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg SymSeed.rootId h
    rwa [deriveSubseed_rootId, deriveSubseed_rootId] at this
  · have outer : ∀ (sid k j : Nat), j < 2 ^ 64 →
        (deriveSubseed SymSeed.left SymSeed.right sid 64 0 (.root k) 0 j).outerBlock = some ⟨0, j⟩ :=
      fun sid k j hj => (deriveSubseed_sym_depth_outer sid ⟨64, 0⟩ ⟨0, j⟩ (.root k)
        (Nat.dvd_zero _) (Nat.one_dvd _) (by dsimp only; omega)
        (by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]; omega)).2
    have := congrArg SymSeed.outerBlock h
    rw [outer sid₁ k₁ j₁ hj₁, outer sid₂ k₂ j₂ hj₂] at this
    injection this with this
    injection this

/-- Relabel the contents of a leaf when it is outside branch `A`. -/
def relabelBranch {Commit : Type} (inFork : Commit → Bool) (π : Commit → Commit)
    (v : Commit × SymSeed Nat) : Commit × SymSeed Nat :=
  (if inFork v.1 then v.1 else π v.1, v.2)

/-- Relabelling the secret-salted leaves is exactly relabelling the contents of branch `B`:
    every leaf outside `A` gets `π`, every leaf in `A` is unchanged, salts are unchanged. -/
theorem relabel_eq_relabelBranch [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, (d, s)) ∈ writtenLeaves st →
        s = deriveSubseed SymSeed.left SymSeed.right st.seqId 64 0 (.root (session st)) 0 idx)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, (c₁, s₁)) ∈ writtenLeaves st₁ →
          (idx, (c₂, s₂)) ∈ writtenLeaves st₂ → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) [DecidablePred (OutsideSalt signedTrees inFork)] :
    ∀ st ∈ signedTrees,
      writtenLeaves (SignedTree.relabel (OutsideSalt signedTrees inFork) π st) =
        (writtenLeaves st).map (Prod.map id (relabelBranch inFork π)) := by
  have hbound : ∀ st ∈ signedTrees, ∀ j v, (j, v) ∈ writtenLeaves st → j < 2 ^ 64 := by
    intro st hst j v hv
    have hb := (treeLeaves_bounds st.tree _ (mem_writtenLeaves.mp hv).1).2
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hheight st hst)
    dsimp at hb; omega
  intro st hst
  simp only [writtenLeaves, SignedTree.relabel, treeLeaves_map, List.filter_map]
  apply List.map_congr_left
  rintro ⟨j, c, s⟩ hv
  replace hv : (j, (c, s)) ∈ writtenLeaves st := hv
  cases hc : inFork c with
  | false =>
    have hs : OutsideSalt signedTrees inFork s := ⟨st, hst, j, c, hv, hc⟩
    simp [Prod.map, relabelLeaf, relabelBranch, hs, hc]
  | true =>
    have hs : ¬ OutsideSalt signedTrees inFork s := by
      rintro ⟨st₂, hst₂, j₂, c₂, hv₂, hc₂⟩
      obtain ⟨hk, rfl⟩ := leafSalt_injective (hbound st hst _ _ hv) (hbound st₂ hst₂ _ _ hv₂)
        ((hhonest st hst j c s hv).symm.trans (hhonest st₂ hst₂ _ c₂ s hv₂))
      have := hconsistent st hst st₂ hst₂ hk j c s c₂ s hv hv₂
      subst this
      simp [hc] at hc₂
    simp [Prod.map, relabelLeaf, relabelBranch, hs, hc]

/-- **The relabelled world.** Take the world `W` of `crossFork_secrecy` and build `W'` by
    relabelling the contents of every leaf outside `A` by `π`, with the honest writers signing
    the relabelled trees. Then:
    1. `W'` differs from `W` only in `B`'s contents (salts, `A` and the shape are unchanged);
    2. each `A` witness of `W`, with its hashes and signature relabelled, verifies in `W'` and
       reveals exactly the same `A` leaves;
    3. the frame of those relabelled witnesses is exactly `φ.map rename`. -/
theorem crossFork_relabelled_world [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, (d, s)) ∈ writtenLeaves st →
        s = deriveSubseed SymSeed.left SymSeed.right st.seqId 64 0 (.root (session st)) 0 idx)
    (hpad : ∀ st ∈ signedTrees,
        st.pad = (msgOps Commit (honestSigned signedTrees)).hashPad (.root (session st)) st.n)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, (c₁, s₁)) ∈ writtenLeaves st₁ →
          (idx, (c₂, s₂)) ∈ writtenLeaves st₂ → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Nat)
    (witnesses : List (PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit)))
    (hwit : ∀ p ∈ witnesses,
        ForkWitness (msgOps Commit (honestSigned signedTrees)) signedTrees session inFork domain p)
    [DecidablePred (OutsideSalt signedTrees inFork)]
    (hπ : ∀ a b, π a = π b → a = b) :
    let secret := OutsideSalt signedTrees inFork
    let world' := signedTrees.map (SignedTree.relabel secret π)
    (∀ st ∈ signedTrees, writtenLeaves (SignedTree.relabel secret π st) =
        (writtenLeaves st).map (Prod.map id (relabelBranch inFork π))) ∧
    (∀ p ∈ witnesses,
        verifyProofDetail (msgOps Commit (honestSigned world')) domain (PeakProof.rename secret π p) id =
          (verifyProofDetail (msgOps Commit (honestSigned signedTrees)) domain p id).map
            (Prod.map (Msg.rename secret π) id)) ∧
    witnessFrame (witnesses.map (PeakProof.rename secret π)) =
      (witnessFrame witnesses).map (Msg.rename secret π) := by
  intro secret world'
  refine ⟨relabel_eq_relabelBranch π signedTrees session hhonest hconsistent hheight inFork,
    fun p hp => ?_, witnessFrame_rename secret π witnesses⟩
  let K := witnesses.flatMap (·.keys)
  have hK : ∀ s, DerivableFrom K s → ¬ secret s := by
    rintro s hder ⟨st, hst, j, c, hleaf, hout⟩
    exact crossFork_salt_not_derivable (msgOps Commit (honestSigned signedTrees)) rfl rfl
      (msgOps_collisionResistant Commit _) signedTrees (msgOps_eufCma signedTrees) session hhonest
      (fun st hst sid k i => hpad st hst ▸ msgOps_padSeparated Commit _ _ _ sid k i)
      hconsistent hheight inFork domain witnesses hwit st hst j c s hleaf hout hder
  exact verifyProofDetail_rename secret π hπ _ _ (honestSigned_relabel secret π hπ signedTrees)
    ⟨fun _ sid h p => DerivableFrom.left sid h p, fun _ sid h p => DerivableFrom.right sid h p⟩ hK domain p
    (fun s hs => DerivableFrom.base (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ hs⟩))

/-- **Cross-fork secrecy, two-world form.** The attacker's view in `W` (the `A` witnesses) and
    its view in the relabelled world `W'` (the same witnesses as `W'`'s writers would produce
    them, see `crossFork_relabelled_world`) pass exactly the same equality tests. -/
theorem crossFork_worlds_indistinguishable [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) (SymSeed Nat) Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, (d, s)) ∈ writtenLeaves st →
        s = deriveSubseed SymSeed.left SymSeed.right st.seqId 64 0 (.root (session st)) 0 idx)
    (hpad : ∀ st ∈ signedTrees,
        st.pad = (msgOps Commit (honestSigned signedTrees)).hashPad (.root (session st)) st.n)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, (c₁, s₁)) ∈ writtenLeaves st₁ →
          (idx, (c₂, s₂)) ∈ writtenLeaves st₂ → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Nat)
    (witnesses : List (PeakProof Nat Nat (SymSeed Nat) (Msg Commit) Commit (Msg Commit)))
    (hwit : ∀ p ∈ witnesses,
        ForkWitness (msgOps Commit (honestSigned signedTrees)) signedTrees session inFork domain p)
    [DecidablePred (OutsideSalt signedTrees inFork)]
    (hπ : ∀ a b, π a = π b → a = b) (R₁ R₂ : Recipe Commit) :
    let K := witnesses.flatMap (·.keys)
    let φ  := witnessFrame witnesses
    let φ' := witnessFrame (witnesses.map (PeakProof.rename (OutsideSalt signedTrees inFork) π))
    R₁.eval K φ = R₂.eval K φ ↔ R₁.eval K φ' = R₂.eval K φ' := by
  intro K φ φ'
  simp only [φ', witnessFrame_rename]
  exact crossFork_secrecy signedTrees session hhonest hpad hconsistent hheight inFork domain witnesses
    hwit π hπ R₁ R₂

end RelabelledWorld

/-! ## 8. Non-vacuity check

Session `7` writes `10` (branch `A`) then `20` (branch `B`). Session `8` writes `11`, `12`, `13`,
all in branch `A`. The fork hands out one witness of each seed mode:

- `witnessA` (`Revealed`) is cut from session `7` and shows `B` only as `H(20 ‖ salt₁)`;
- `witnessLoose` (`LooseStep`) and `witnessSlice` (`Prefix`) are kept verbatim from session `8`.
  Each has a hidden leaf whose salt its seeds derive.

Everything here is kernel-checked: `unseal` lets the kernel unfold the well-founded
`deriveSubseed`. -/

/-- A leaf of `buildTree f` holds `f` of its index. -/
theorem buildTree_leaf_eq {L : Type} (f : Nat → L) :
    ∀ (h p idx : Nat) (v : L), (idx, v) ∈ treeLeaves (buildTree f h p) → v = f idx
  | 0, p, idx, v, hm => by
    simp only [buildTree, treeLeaves, List.mem_singleton, Prod.mk.injEq] at hm
    rw [hm.1, hm.2]
  | c + 1, p, idx, v, hm => by
    simp only [buildTree, treeLeaves, List.mem_append] at hm
    exact hm.elim (buildTree_leaf_eq f c _ idx v) (buildTree_leaf_eq f c _ idx v)

namespace CrossForkExample

/-- The GGM node of block `b` in session `k`. -/
def seedAt (k : Nat) (b : Peak) : SymSeed Nat :=
  deriveSubseed SymSeed.left SymSeed.right k 64 0 (.root k) b.h b.p

/-- The padding pad of session `k` at `n` leaves. -/
def padAt (k n : Nat) : SymSeed Nat := (msgOps Nat fun _ _ => false).hashPad (.root k) n

/-- Salt `i` of session `k`. -/
def salt (k i : Nat) : SymSeed Nat := seedAt k ⟨0, i⟩

/-- Digest `i` of session `k`: `10, 20` in session `7`, and `11, 12, 13` in session `8`. -/
def digest (k i : Nat) : Nat := if k = 7 then (if i = 0 then 10 else 20) else 11 + i

/-- The first `n` leaves of session `k`, signed by author `1` in domain `0`. -/
def signed (k n H : Nat) (hn : n ≤ 2 ^ H) (hH : H < 256) : SignedTree Nat Nat (Msg Nat) (SymSeed Nat) Nat Nat where
  domain := 0
  author := 1
  seqId  := k
  n      := n
  height := H
  pad    := padAt k n
  tree   := buildSequenceTree (fun i => (digest k i, salt k i)) H
  hn_le  := hn
  height_lt_256 := hH

/-- The forked session, with `B`'s leaf at index `1`. -/
def st : SignedTree Nat Nat (Msg Nat) (SymSeed Nat) Nat Nat := signed 7 2 1 (by decide) (by decide)

/-- Session `8` after two leaves. -/
def st₂ : SignedTree Nat Nat (Msg Nat) (SymSeed Nat) Nat Nat := signed 8 2 1 (by decide) (by decide)

/-- Session `8` after three leaves. -/
def st₃ : SignedTree Nat Nat (Msg Nat) (SymSeed Nat) Nat Nat := signed 8 3 2 (by decide) (by decide)

/-- Every tree the honest writers signed. -/
def trees : List (SignedTree Nat Nat (Msg Nat) (SymSeed Nat) Nat Nat) := [st, st₂, st₃]

/-- Branch `B` is the commit with digest `20`. -/
def inForkA (c : Nat) : Bool := c != 20

/-- The honest signature on a tree. -/
def sign (t : SignedTree Nat Nat (Msg Nat) (SymSeed Nat) Nat Nat) : Msg Nat :=
  .sig t.author (signedMsg t)

/-- The redacted witness for `10`. It carries only `salt 7 0`, and `B`'s leaf appears only as its
  salted hash. -/
def witnessA : PeakProof Nat Nat (SymSeed Nat) (Msg Nat) Nat (Msg Nat) where
  author      := 1
  seqId       := 7
  height      := 1
  unwritten   := 0
  pad         := none
  firstHidden := false
  runLengths  := [1, 1]
  seedMode    := .revealed
  seeds       := [salt 7 0]
  hashes      := [.leaf 20 (salt 7 1) 7]
  entries     := [10]
  signature   := sign st

/-- The loose proof for `12`. Its step seed also derives the salt of the hidden leaf `11`. -/
def witnessLoose : PeakProof Nat Nat (SymSeed Nat) (Msg Nat) Nat (Msg Nat) :=
  mkLooseTreeProof 1 8 1 (seedAt 8 (stepBlock 2)) (padAt 8 2) [.leaf 11 (salt 8 0) 8] 12 (sign st₂)

/-- A non-redacting boundary slice that reveals `11` and `12`. It keeps `cover(0, 3)`, so it also
  carries the salt of the hidden leaf `13`, and the pad of its one padding leaf. -/
def witnessSlice : PeakProof Nat Nat (SymSeed Nat) (Msg Nat) Nat (Msg Nat) where
  author      := 1
  seqId       := 8
  height      := 2
  unwritten   := 1
  pad         := some (padAt 8 3)
  firstHidden := false
  runLengths  := [2, 1]
  seedMode    := .prefix
  seeds       := (peaks 3).map (seedAt 8)
  hashes      := [.leaf 13 (salt 8 2) 8]
  entries     := [11, 12]
  signature   := sign st₃

/-- Every witness the fork hands out. -/
def witnesses : List (PeakProof Nat Nat (SymSeed Nat) (Msg Nat) Nat (Msg Nat)) :=
  [witnessA, witnessLoose, witnessSlice]

/-- `p` verifies and reveals only commits of branch `A`, as a decidable check. -/
def accepted (p : PeakProof Nat Nat (SymSeed Nat) (Msg Nat) Nat (Msg Nat)) : Bool :=
  (verifyProofDetail (msgOps Nat (honestSigned trees)) 0 p id).any fun r =>
    r.2.all fun t => inForkA t.2.1

/-- Unpack `accepted` into the form `ForkWitness` uses. -/
theorem accepted_spec {p : PeakProof Nat Nat (SymSeed Nat) (Msg Nat) Nat (Msg Nat)}
    (h : accepted p = true) :
    ∃ root rev, verifyProofDetail (msgOps Nat (honestSigned trees)) 0 p id = some (root, rev) ∧
      ∀ t ∈ rev, inForkA t.2.1 = true := by
  unfold accepted at h
  cases hv : verifyProofDetail (msgOps Nat (honestSigned trees)) 0 p id with
  | none => simp [hv] at h
  | some r =>
    rw [hv] at h
    exact ⟨r.1, r.2, rfl, List.all_eq_true.mp h⟩

unseal deriveSubseed in
/-- All three witnesses verify and reveal only `A`. Checked by kernel evaluation. -/
theorem witnesses_accepted : witnesses.all accepted = true := by
  decide +kernel

/-- A written leaf of a signed tree holds its session's digest and salt. -/
theorem signed_leaf {k n H : Nat} {hn : n ≤ 2 ^ H} {hH : H < 256} {i d : Nat} {s : SymSeed Nat}
    (h : (i, (d, s)) ∈ writtenLeaves (signed k n H hn hH)) :
    d = digest k i ∧ s = salt k i := by
  simpa using buildTree_leaf_eq _ _ _ _ _ (mem_writtenLeaves.mp h).1

/-- Every index below `n` is a written leaf. -/
theorem signed_mem {k n H : Nat} {hn : n ≤ 2 ^ H} {hH : H < 256} {i : Nat} (hi : i < n) :
    (i, (digest k i, salt k i)) ∈ writtenLeaves (signed k n H hn hH) :=
  mem_writtenLeaves.mpr
    ⟨buildTree_leaf_mem (fun i => (digest k i, salt k i)) H 0 i (Nat.zero_le _) (by omega), hi⟩

/-- Every written leaf of `trees` holds the digest and salt of its session at its index. -/
theorem trees_leaf : ∀ t ∈ trees, ∀ i d s, (i, (d, s)) ∈ writtenLeaves t →
    d = digest t.seqId i ∧ s = salt t.seqId i := by
  intro t ht i d s h
  simp only [trees, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact signed_leaf h

/-- The example's salts come from its session roots, as the honest-writer hypothesis requires. -/
theorem hhonest : ∀ t ∈ trees, ∀ i d s, (i, (d, s)) ∈ writtenLeaves t →
    s = deriveSubseed SymSeed.left SymSeed.right t.seqId 64 0 (.root t.seqId) 0 i :=
  fun t ht i d s h => (trees_leaf t ht i d s h).2

/-- The example's pads come from its session roots too. -/
theorem hpad : ∀ t ∈ trees, t.pad = (msgOps Nat (honestSigned trees)).hashPad (.root t.seqId) t.n := by
  intro t ht
  simp only [trees, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> rfl

/-- Trees of one session agree on every digest. `st₂` and `st₃` share session `8`. -/
theorem hconsistent : ∀ t₁ ∈ trees, ∀ t₂ ∈ trees, t₁.seqId = t₂.seqId →
    ∀ i c₁ s₁ c₂ s₂, (i, (c₁, s₁)) ∈ writtenLeaves t₁ →
      (i, (c₂, s₂)) ∈ writtenLeaves t₂ → c₁ = c₂ := by
  intro t₁ h₁ t₂ h₂ hk i c₁ s₁ c₂ s₂ m₁ m₂
  rw [(trees_leaf t₁ h₁ i c₁ s₁ m₁).1, (trees_leaf t₂ h₂ i c₂ s₂ m₂).1, hk]

/-- Every digest of session `8` is in branch `A`. -/
theorem inside_session8 {n H m : Nat} {hn : n ≤ 2 ^ H} {hH : H < 256} (hm : m ≤ n) (h9 : n ≤ 9) :
    ∀ i < m, ∃ c s, (i, (c, s)) ∈ writtenLeaves (signed 8 n H hn hH) ∧
      inForkA c = true := by
  intro i hi
  refine ⟨_, _, signed_mem (by omega), ?_⟩
  change (11 + i != 20) = true
  rw [bne_iff_ne]
  omega

/-- The three witnesses are fork witnesses for branch `A`. -/
theorem witnesses_fork : ∀ p ∈ witnesses,
    ForkWitness (msgOps Nat (honestSigned trees)) trees (·.seqId) inForkA 0 p := by
  intro p hp
  refine ⟨accepted_spec (List.all_eq_true.mp witnesses_accepted p hp), ?_⟩
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨.inl rfl, by intro _ h; cases h⟩
  · exact ⟨.inr ⟨st₂, by simp [trees], by decide +kernel,
      inside_session8 (by decide +kernel) (by decide)⟩, by
        have : witnessLoose.pad = none := by decide +kernel
        rw [this]; intro _ h; cases h⟩
  · exact ⟨.inr ⟨st₃, by simp [trees], rfl, inside_session8 (by decide) (by decide)⟩, by
      rintro _ ⟨⟩; exact ⟨st₃, by simp [trees], rfl⟩⟩

/-- **Non-vacuity, kernel-checked.** The concrete fork satisfies every hypothesis of
    `crossFork_secrecy`, uses every seed mode, and has a leaf outside `A` whose salt stays
    underivable. -/
theorem crossFork_nonvacuous :
    (∀ t ∈ trees, t.height ≤ 64) ∧
    (∀ p ∈ witnesses,
      ForkWitness (msgOps Nat (honestSigned trees)) trees (·.seqId) inForkA 0 p) ∧
    witnesses.map (·.seedMode) = [.revealed, .looseStep, .prefix] ∧
    OutsideSalt trees inForkA (salt 7 1) ∧
    ¬ DerivableFrom (witnesses.flatMap (·.keys)) (salt 7 1) := by
  have hheight : ∀ t ∈ trees, t.height ≤ 64 := by
    intro t ht
    simp only [trees, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  have hst : st ∈ trees := List.mem_cons_self ..
  have hleaf : (1, (20, salt 7 1)) ∈ writtenLeaves st := signed_mem (by decide)
  exact ⟨hheight, witnesses_fork, rfl, ⟨st, hst, 1, 20, hleaf, rfl⟩,
    crossFork_salt_not_derivable (msgOps Nat (honestSigned trees)) rfl rfl
      (msgOps_collisionResistant Nat _) trees (msgOps_eufCma trees) (·.seqId) hhonest
      (fun t ht sid k i => hpad t ht ▸ msgOps_padSeparated Nat _ _ _ sid k i) hconsistent hheight
      inForkA 0 witnesses witnesses_fork st hst 1 20 (salt 7 1) hleaf rfl⟩

/-- `witnessSlice` with the seed of its hidden block replaced by `B`'s salt. -/
def witnessForged : PeakProof Nat Nat (SymSeed Nat) (Msg Nat) Nat (Msg Nat) :=
  { witnessSlice with seeds := [seedAt 8 ⟨1, 0⟩, salt 7 1] }

unseal deriveSubseed in
/-- **Why `VerbatimInside.seeds_honest` is a hypothesis.** Verification does not authenticate a
    `Prefix` seed whose block reveals no leaf. `witnessForged` verifies, reveals only `A`, and is
    cut from a sequence wholly inside `A`, but it hands over the salt of `B`'s leaf. -/
theorem prefix_seed_unauthenticated :
    accepted witnessForged = true ∧ DerivableFrom witnessForged.seeds (salt 7 1) :=
  ⟨by decide +kernel, .base (by simp [witnessForged])⟩

end CrossForkExample

end TwinPeaks.Impl
