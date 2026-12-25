/-
  Cross-fork secrecy (CFS) for Twin Peaks.

  A peer that holds *every* witness for one branch `A` of a forked commit graph
  must learn nothing about the contents of the other branch `B`. Commit
  contents have low entropy, so we treat every digest as guessable: the only
  thing protecting a `B` leaf `H(d ‖ salt)` is that its salt stays secret.

  The shape of `B` (positions, run lengths, height, the witnesses themselves)
  is deliberately public; only salts (and the GGM seeds they derive from) are
  secret.

  1. `redacted_seeds_structure`: every seed carried by a redacted witness is the
     GGM node of an aligned block whose leaves are *all* revealed by it.
     `VerbatimInside.seedInside` is the counterpart for witnesses kept verbatim.
  2. `crossFork_salt_not_derivable`: the union of the seeds of *all* `A`
     witnesses (`ForkWitness`: redacted or verbatim, any number, any sessions)
     derives no salt of any leaf outside `A`.
  3. `crossFork_secrecy`: symbolic static equivalence. No equality test over the
     witnesses changes when `B`'s contents are relabelled.
  4. `crossFork_relabelled_world`: the relabelled frame is exactly the frame of
     honest `A` witnesses in the world where `B` holds relabelled contents, and
     `crossFork_worlds_indistinguishable` states the two-world form.
  5. `CrossForkExample.crossFork_nonvacuous`: a kernel-checked instance of every
     hypothesis and every seed mode, with a hidden `B` leaf.
     `prefix_seed_unauthenticated` shows why verbatim seeds must be assumed honest.
  6. `CountLeak.forks_same_header` / `CountLeak.forks_padding`: why the shape
     must be public. Redacted fork proofs leak the pre-fork leaf count `n`,
     because all-padding blocks hash to the public `UNWRITTEN[h]`.
     TODO(count-hiding): see `design/cross-fork-secrecy.md`.

  `design/cross-fork-secrecy.md` lifts this to a random-oracle bound.
-/
import TwinPeaks.Impl.Refinement

namespace TwinPeaks

/-! ## 1. GGM seed provenance -/

/-- The session root a symbolic seed was derived from. -/
def SymSeed.rootId : SymSeed → Nat
  | .root k      => k
  | .left s _ _  => s.rootId
  | .right s _ _ => s.rootId

/-- GGM derivation never leaves its session: a descendant seed has the same root as its ancestor. -/
theorem IsSeedDescendant.rootId_eq {a b : SymSeed} (h : IsSeedDescendant a b) :
    b.rootId = a.rootId := by
  induction h with
  | refl => rfl
  | stepL _ _ _ ih => exact ih
  | stepR _ _ _ ih => exact ih

/-- `deriveSubseed` stays inside the session of the seed it starts from. -/
theorem deriveSubseed_rootId (hAnc pAnc : Nat) (sAnc : SymSeed) (hSub pSub : Nat) :
    (deriveSubseed SymSeed.left SymSeed.right hAnc pAnc sAnc hSub pSub).rootId = sAnc.rootId :=
  (deriveSubseed_isDescendant hAnc pAnc sAnc hSub pSub).rootId_eq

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
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId SymSeed Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × SymSeed))
    (hver : verifyProofDetail ops domain proof id = some (root, rev))
    (hrm : proof.seedMode = .revealed)
    (st : SignedTree Domain Commit Hash SymSeed SeqId PubKey) (rootSeed : SymSeed)
    (hhonest : ∀ idx d s, (idx, TreeLeaf.written d s) ∈ treeLeaves st.tree →
        s = deriveSubseed ops.ggmLeft ops.ggmRight 64 0 rootSeed 0 idx)
    (hrev_in : ∀ idx r salt, (idx, r, salt) ∈ rev →
        idx < st.n ∧ (idx, TreeLeaf.written (id r) salt) ∈ treeLeaves st.tree) :
    ∀ s ∈ proof.seeds, ∃ b : Peak, b.h ≤ 64 ∧ b.Aligned ∧ b.endExcl ≤ 2 ^ 64 ∧
      (∀ i, b.ContainsIndex i → ∃ r salt, (i, r, salt) ∈ rev) ∧
      s = deriveSubseed SymSeed.left SymSeed.right 64 0 rootSeed b.h b.p := by
  have hcons_in_cov : ∀ pos0 runs0 s0 h0 e0 res0,
      parseRuns ops id none pos0 runs0 s0 h0 e0 = some res0 →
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
        · cases h1 : parseRuns ops id none (pos0 + c0) tl s0 _ e0 with
          | none => rw [h1] at hp'; cases hp'
          | some t0 =>
            rw [h1] at hp'; injection hp' with hp'; subst hp'
            rcases ihr (pos0 + c0) s0 _ e0 t0 h1 hrem' s hs with ⟨b, hb, hbe⟩
            exact ⟨b, hb, by dsimp; omega⟩
      | false =>
        dsimp [parseRuns] at hp'
        cases ho : obtainBlockSeeds ops.ggmLeft ops.ggmRight none (cover pos0 c0) s0 with
        | none => rw [ho] at hp'; cases hp'
        | some bp =>
          rcases bp with ⟨bS, rS⟩
          rw [ho] at hp'; dsimp only at hp'
          unfold obtainBlockSeeds at ho
          dsimp only at ho
          split at ho; · cases ho
          · injection ho with hbp; injection hbp with hbS hrS; subst hbS; subst hrS
            split at hp'; · cases hp'
            · cases h1 : parseRuns ops id none (pos0 + c0) tl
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
    cases hpr : parseRuns ops id none 0 (expandRuns proof.firstHidden proof.runLengths)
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
              ((parsed.blocks ++ unwrittenBlocks ops (2 ^ proof.height - proof.unwritten)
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
        have hcov_sp := (parseRuns_revealed_spec ops id none 0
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
        have hleaf_bp := (hrev_in b.p r₀ _ hr₀).2
        have hsalt_bp := hhonest b.p r₀ _ hleaf_bp
        have hs_eq_target : deriveSubseed SymSeed.left SymSeed.right b.h b.p s 0 b.p =
            deriveSubseed SymSeed.left SymSeed.right 64 0 rootSeed 0 b.p := by
          rw [← hggmL, ← hggmR]; exact hsalt_bp
        have hb_sub64 : b.SubsetOf ⟨64, 0⟩ := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega
        have hleaf_sub_b : (Peak.mk 0 b.p).SubsetOf b := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]
          have hsz := b.size_pos; dsimp [Peak.size] at hsz; omega
        have htrans_bp : deriveSubseed SymSeed.left SymSeed.right b.h b.p
            (deriveSubseed SymSeed.left SymSeed.right 64 0 rootSeed b.h b.p) 0 b.p =
            deriveSubseed SymSeed.left SymSeed.right 64 0 rootSeed 0 b.p :=
          deriveSubseed_trans SymSeed.left SymSeed.right ⟨64, 0⟩ b ⟨0, b.p⟩ rootSeed
            (Nat.dvd_zero _) hbal (Nat.zero_le _) hbh64 hleaf_sub_b hb_sub64
        have hder_inj : ∀ h₀ p₀ x₁ x₂,
            deriveSubseed SymSeed.left SymSeed.right h₀ p₀ x₁ 0 p₀ =
            deriveSubseed SymSeed.left SymSeed.right h₀ p₀ x₂ 0 p₀ → x₁ = x₂ := by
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
def unredactedCover (p : PeakProof PubKey SeqId SymSeed Hash Commit Sig) : List Peak :=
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
structure VerbatimInside (rootSeed : SymSeed) (inFork : Commit → Bool)
    (st : SignedTree Domain Commit Hash SymSeed SeqId PubKey)
    (p : PeakProof PubKey SeqId SymSeed Hash Commit Sig) : Prop where
  seeds_honest : p.seeds = (unredactedCover p).map fun b =>
    deriveSubseed SymSeed.left SymSeed.right 64 0 rootSeed b.h b.p
  inside : ∀ i < 2 ^ p.height - p.unwritten,
    ∃ c salt, (i, TreeLeaf.written c salt) ∈ treeLeaves st.tree ∧ inFork c = true

/-- A witness that a fork to branch `A` may hand out (spec §8.3): it verifies, it reveals only
    commits of `A`, and it is either redacted or wholly inside `A`. -/
def ForkWitness (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (signedTrees : List (SignedTree Domain Commit Hash SymSeed SeqId PubKey))
    (session : SignedTree Domain Commit Hash SymSeed SeqId PubKey → Nat)
    (inFork : Commit → Bool) (domain : Domain)
    (p : PeakProof PubKey SeqId SymSeed Hash Commit Sig) : Prop :=
  (∃ root rev, verifyProofDetail ops domain p id = some (root, rev) ∧
    ∀ t ∈ rev, inFork t.2.1 = true) ∧
  (p.seedMode = .revealed ∨
    ∃ st ∈ signedTrees, VerbatimInside (.root (session st)) inFork st p)

/-- `s` is the honest GGM node of an aligned block of `st`, and every leaf of that block is a
    written leaf of branch `A`. -/
def SeedInside (rootSeed : SymSeed) (inFork : Commit → Bool)
    (st : SignedTree Domain Commit Hash SymSeed SeqId PubKey) (s : SymSeed) : Prop :=
  ∃ b : Peak, b.Aligned ∧ b.endExcl ≤ 2 ^ 64 ∧
    (∀ i, b.ContainsIndex i →
      ∃ c salt, (i, TreeLeaf.written c salt) ∈ treeLeaves st.tree ∧ inFork c = true) ∧
    s = deriveSubseed SymSeed.left SymSeed.right 64 0 rootSeed b.h b.p

/-- Every block of an unredacted proof's cover is aligned and stays inside `[0, n)`. -/
theorem unredactedCover_bounds (p : PeakProof PubKey SeqId SymSeed Hash Commit Sig)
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
theorem VerbatimInside.seedInside {rootSeed : SymSeed} {inFork : Commit → Bool}
    {st : SignedTree Domain Commit Hash SymSeed SeqId PubKey}
    {p : PeakProof PubKey SeqId SymSeed Hash Commit Sig}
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
    {ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig}
    (hggmL : ops.ggmLeft = SymSeed.left) (hggmR : ops.ggmRight = SymSeed.right)
    (hcr : CollisionResistant ops)
    {signedTrees : List (SignedTree Domain Commit Hash SymSeed SeqId PubKey)}
    (heuf : EufCma ops signedTrees)
    {session : SignedTree Domain Commit Hash SymSeed SeqId PubKey → Nat}
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, TreeLeaf.written d s) ∈ treeLeaves st.tree →
        s = deriveSubseed ops.ggmLeft ops.ggmRight 64 0 (.root (session st)) 0 idx)
    {inFork : Commit → Bool} {domain : Domain}
    {p : PeakProof PubKey SeqId SymSeed Hash Commit Sig}
    (hw : ForkWitness ops signedTrees session inFork domain p) :
    ∀ s ∈ p.seeds, ∃ st ∈ signedTrees, SeedInside (.root (session st)) inFork st s := by
  intro s hs
  rcases hw with ⟨⟨root, rev, hver, hrevA⟩, hrm | ⟨st, hst, hin⟩⟩
  · rcases verifyProof_sound ops hcr signedTrees heuf domain p id root rev hver with
      ⟨st, hst, _, _, _, _, _, hrev_in⟩
    rcases redacted_seeds_structure ops hggmL hggmR domain p root rev hver hrm st
        (.root (session st)) (hhonest st hst) hrev_in s hs with ⟨b, _, hal, hend, hcov, rfl⟩
    refine ⟨st, hst, b, hal, hend, fun i hi => ?_, rfl⟩
    rcases hcov i hi with ⟨r, salt, hmem⟩
    exact ⟨r, salt, (hrev_in i r salt hmem).2, hrevA _ hmem⟩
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
    kept verbatim. Then the union of *all* their seeds derives the salt of **no** written leaf
    outside `A`, in any honestly signed tree, in any session.

    Assumptions on the honest writer:
    - `hhonest`: each tree's salts come from its session root `SymSeed.root (session st)`;
    - `hconsistent`: two trees of the same session agree on the commit at each index
      (a session is one append-only log, so its trees are prefixes of each other);
    - `hheight`: heights are at most 64 (spec §2, `MAX_LEAVES = 2^63`). -/
theorem crossFork_salt_not_derivable {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (hcr : CollisionResistant ops)
    (signedTrees : List (SignedTree Domain Commit Hash SymSeed SeqId PubKey))
    (heuf : EufCma ops signedTrees)
    (session : SignedTree Domain Commit Hash SymSeed SeqId PubKey → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, TreeLeaf.written d s) ∈ treeLeaves st.tree →
        s = deriveSubseed ops.ggmLeft ops.ggmRight 64 0 (.root (session st)) 0 idx)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, TreeLeaf.written c₁ s₁) ∈ treeLeaves st₁.tree →
          (idx, TreeLeaf.written c₂ s₂) ∈ treeLeaves st₂.tree → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Domain)
    (witnesses : List (PeakProof PubKey SeqId SymSeed Hash Commit Sig))
    (hwit : ∀ p ∈ witnesses, ForkWitness ops signedTrees session inFork domain p) :
    ∀ st ∈ signedTrees, ∀ j c s, (j, TreeLeaf.written c s) ∈ treeLeaves st.tree →
      inFork c = false → ¬ DerivableFrom (witnesses.flatMap (·.seeds)) s := by
  intro st hst j c s hleaf hout hder
  rw [derivableFrom_iff_descendant] at hder
  rcases hder with ⟨s', hs'_mem, hdesc⟩
  rcases List.mem_flatMap.mp hs'_mem with ⟨p, hp, hs'p⟩
  rcases (hwit p hp).seedInside hggmL hggmR hcr heuf hhonest s' hs'p with
    ⟨stp, hstp, b, hbal, hbe64, hcov, rfl⟩
  have hs_eq := hhonest st hst j c s hleaf
  rw [hggmL, hggmR] at hs_eq
  subst hs_eq
  have hsess : session st = session stp := by
    have := hdesc.rootId_eq
    rw [deriveSubseed_rootId, deriveSubseed_rootId] at this
    simpa [SymSeed.rootId] using this
  by_cases hbj : b.ContainsIndex j
  · rcases hcov j hbj with ⟨r, salt, hmem, hin⟩
    have hc_eq := hconsistent st hst stp hstp hsess j c _ r salt hleaf hmem
    subst hc_eq
    simp [hout] at hin
  · have hj64 : j < 2 ^ 64 := by
      have hb := (treeLeaves_bounds st.tree _ hleaf).2
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hheight st hst)
      dsimp at hb; omega
    rw [hsess] at hdesc
    exact redacted_salt_not_derivable ⟨64, 0⟩ (Nat.dvd_zero _) (.root (session stp)) [b]
      (fun b' hb' => by
        rw [List.mem_singleton.mp hb']
        exact ⟨hbal, by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega⟩)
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
- the seeds `K` it holds, plus any GGM descendant of them.

`Msg.rename secret π` rewrites the digest under every **secret-salted** leaf by `π`. If no
secret salt is derivable from `K`, renaming commutes with every recipe, so for injective `π`
the attacker cannot distinguish `φ` from `φ` with `B`'s contents relabelled by `π`. -/

/-- Symbolic terms visible to a witness holder. -/
inductive Msg (Digest : Type) where
  | digest (d : Digest)
  | seed (s : SymSeed)
  | leaf (d : Digest) (salt : SymSeed)
  | node (l r : Msg Digest)
  | unwritten
  | signMsg (domain : Nat) (root : Msg Digest) (seqId height : Nat)
  | sig (pk : Nat) (m : Msg Digest)
  deriving DecidableEq, Repr

/-- How the attacker obtains seeds: one it holds, or a GGM child of one. -/
inductive SeedRecipe where
  | known (i : Nat)
  | left (r : SeedRecipe) (h p : Nat)
  | right (r : SeedRecipe) (h p : Nat)

/-- Run a seed recipe against the attacker's seeds `K`. Fails on an index outside `K`. -/
def SeedRecipe.eval (K : List SymSeed) : SeedRecipe → Option SymSeed
  | .known i     => K[i]?
  | .left r h p  => (r.eval K).map (SymSeed.left · h p)
  | .right r h p => (r.eval K).map (SymSeed.right · h p)

/-- How the attacker builds a term. There is no recipe for `sig`: it has no signing key. -/
inductive Recipe (Digest : Type) where
  | frame (i : Nat)
  | digest (d : Digest)
  | seed (r : SeedRecipe)
  | leaf (d : Digest) (r : SeedRecipe)
  | node (l r : Recipe Digest)
  | unwritten
  | signMsg (domain : Nat) (root : Recipe Digest) (seqId height : Nat)
  | msgOf (r : Recipe Digest)

/-- Run a term recipe against the attacker's seeds `K` and the frame `φ`. `msgOf` opens a
  signature to its message, since Ed25519 signatures do not hide what they sign. -/
def Recipe.eval {Digest : Type} (K : List SymSeed) (φ : List (Msg Digest)) :
    Recipe Digest → Option (Msg Digest)
  | .frame i            => φ[i]?
  | .digest d           => some (.digest d)
  | .seed r             => (r.eval K).map .seed
  | .leaf d r           => (r.eval K).map (.leaf d)
  | .node l r           =>
    match l.eval K φ, r.eval K φ with
    | some a, some b => some (.node a b)
    | _, _ => none
  | .unwritten          => some .unwritten
  | .signMsg dom r sid h => (r.eval K φ).map (.signMsg dom · sid h)
  | .msgOf r            =>
    match r.eval K φ with
    | some (.sig _ m) => some m
    | _ => none

/-- Relabel the digest of every leaf whose salt is `secret` by `π`. -/
def Msg.rename {Digest : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Digest → Digest) : Msg Digest → Msg Digest
  | .leaf d s            => if secret s then .leaf (π d) s else .leaf d s
  | .node l r            => .node (l.rename secret π) (r.rename secret π)
  | .signMsg dom m sid h => .signMsg dom (m.rename secret π) sid h
  | .sig pk m            => .sig pk (m.rename secret π)
  | m                    => m

/-- Soundness of the seed attacker: any seed a `SeedRecipe` computes from `K` is
  `DerivableFrom K`. -/
theorem SeedRecipe.eval_derivable (K : List SymSeed) :
    ∀ (r : SeedRecipe) s, r.eval K = some s → DerivableFrom K s
  | .known i, s, h => DerivableFrom.base (List.mem_of_getElem? h)
  | .left r hh p, s, h => by
    simp only [SeedRecipe.eval, Option.map_eq_some_iff] at h
    rcases h with ⟨s', hs', rfl⟩
    exact DerivableFrom.left hh p (r.eval_derivable K s' hs')
  | .right r hh p, s, h => by
    simp only [SeedRecipe.eval, Option.map_eq_some_iff] at h
    rcases h with ⟨s', hs', rfl⟩
    exact DerivableFrom.right hh p (r.eval_derivable K s' hs')

/-- Renaming the contents of secret-salted leaves by an injective `π` is injective on terms. -/
theorem Msg.rename_injective {Digest : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Digest → Digest) (hπ : ∀ a b, π a = π b → a = b) :
    ∀ m₁ m₂ : Msg Digest, m₁.rename secret π = m₂.rename secret π → m₁ = m₂ := by
  intro m₁
  induction m₁ with
  | leaf d₁ s₁ =>
    intro m₂ h
    cases m₂ with
    | leaf d₂ s₂ =>
      simp only [Msg.rename] at h
      by_cases h1 : secret s₁ <;> by_cases h2 : secret s₂ <;>
        simp only [h1, h2, ↓reduceIte, Msg.leaf.injEq] at h
      · rw [hπ _ _ h.1, h.2]
      · exact absurd (by rw [← h.2]; exact h1) h2
      · exact absurd (by rw [h.2]; exact h2) h1
      · rw [h.1, h.2]
    | _ => simp only [Msg.rename] at h; split at h <;> cases h
  | node l₁ r₁ ihl ihr =>
    intro m₂ h
    cases m₂ with
    | node l₂ r₂ =>
      simp only [Msg.rename, Msg.node.injEq] at h
      rw [ihl _ h.1, ihr _ h.2]
    | leaf _ _ => simp only [Msg.rename] at h; split at h <;> cases h
    | _ => simp only [Msg.rename] at h; cases h
  | signMsg dom₁ m₁ sid₁ ht₁ ih =>
    intro m₂ h
    cases m₂ with
    | signMsg dom₂ m₂ sid₂ ht₂ =>
      simp only [Msg.rename, Msg.signMsg.injEq] at h
      rw [h.1, ih _ h.2.1, h.2.2.1, h.2.2.2]
    | leaf _ _ => simp only [Msg.rename] at h; split at h <;> cases h
    | _ => simp only [Msg.rename] at h; cases h
  | sig pk₁ m₁ ih =>
    intro m₂ h
    cases m₂ with
    | sig pk₂ m₂ =>
      simp only [Msg.rename, Msg.sig.injEq] at h
      rw [h.1, ih _ h.2]
    | leaf _ _ => simp only [Msg.rename] at h; split at h <;> cases h
    | _ => simp only [Msg.rename] at h; cases h
  | digest d₁ =>
    intro m₂ h
    cases m₂ with
    | digest d₂ => simp only [Msg.rename] at h; exact h
    | leaf _ _ => simp only [Msg.rename] at h; split at h <;> cases h
    | _ => simp only [Msg.rename] at h; cases h
  | seed s₁ =>
    intro m₂ h
    cases m₂ with
    | seed s₂ => simp only [Msg.rename] at h; exact h
    | leaf _ _ => simp only [Msg.rename] at h; split at h <;> cases h
    | _ => simp only [Msg.rename] at h; cases h
  | unwritten =>
    intro m₂ h
    cases m₂ with
    | unwritten => rfl
    | leaf _ _ => simp only [Msg.rename] at h; split at h <;> cases h
    | _ => simp only [Msg.rename] at h; cases h

/-- Renaming commutes with every attacker recipe, provided no secret salt is derivable. -/
theorem Recipe.eval_rename {Digest : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Digest → Digest) (K : List SymSeed) (φ : List (Msg Digest))
    (hK : ∀ s, DerivableFrom K s → ¬ secret s) :
    ∀ R : Recipe Digest,
      R.eval K (φ.map (Msg.rename secret π)) = (R.eval K φ).map (Msg.rename secret π) := by
  intro R
  induction R with
  | frame i => simp [Recipe.eval]
  | digest d => simp [Recipe.eval, Msg.rename]
  | seed r => cases h : r.eval K <;> simp [Recipe.eval, h, Msg.rename]
  | leaf d r =>
    cases h : r.eval K with
    | none => simp [Recipe.eval, h]
    | some s =>
      have hns := hK s (SeedRecipe.eval_derivable K r s h)
      simp [Recipe.eval, h, Msg.rename, hns]
  | node l r ihl ihr =>
    simp only [Recipe.eval, ihl, ihr]
    cases l.eval K φ <;> cases r.eval K φ <;> simp [Msg.rename]
  | unwritten => simp [Recipe.eval, Msg.rename]
  | signMsg dom r sid h ih =>
    simp only [Recipe.eval, ih]
    cases r.eval K φ <;> simp [Msg.rename]
  | msgOf r ih =>
    simp only [Recipe.eval, ih]
    cases hr : r.eval K φ with
    | none => simp
    | some m =>
      cases m with
      | leaf d s => by_cases hs : secret s <;> simp [Msg.rename, hs]
      | _ => simp [Msg.rename]

/-- **Guessing indistinguishability.** If the attacker's seeds derive no secret salt, then for
    every injective relabelling `π`, every equality test the attacker can run has the same
    outcome on `φ` and on `φ` with the secret-salted digests relabelled. -/
theorem guessing_indistinguishable {Digest : Type} (secret : SymSeed → Prop)
    [DecidablePred secret] (π : Digest → Digest) (hπ : ∀ a b, π a = π b → a = b)
    (K : List SymSeed) (φ : List (Msg Digest))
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

/-- Symbolic hash of a tree leaf. -/
def symLeafHash {Commit : Type} : TreeLeaf Commit SymSeed → Msg Commit
  | .written d s => .leaf d s
  | .unwritten   => .unwritten

/-- The signing messages the honest key holders actually signed: symbolic EUF-CMA. -/
def honestSigned {Commit : Type} [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat))
    (pk : Nat) (m : Msg Commit) : Bool :=
  signedTrees.any fun st =>
    st.author == pk && m == .signMsg st.domain (treeHash symLeafHash Msg.node st.tree) st.seqId st.height

/-- Twin Peaks with every hash, signing message and signature a free symbolic term.
    A signature verifies only on a message its key holder signed (`signed`). -/
def msgOps (Commit : Type) [DecidableEq Commit] (signed : Nat → Msg Commit → Bool) :
    CryptoOps Nat Commit (Msg Commit) SymSeed Nat Nat Nat (Msg Commit) where
  hashLeaf          := .leaf
  hashNode          := .node
  hashUnwritten     := .unwritten
  hashSign dom r sid h := .signMsg dom r sid h
  hashSeq s         := s.rootId
  ggmLeft           := SymSeed.left
  ggmRight          := SymSeed.right
  pubOf             := id
  validPub _        := true
  sign sk m         := .sig sk m
  verify pk m σ     := σ == .sig pk m && signed pk m

/-- The symbolic hash operations are collision resistant: hashes are free constructors, so equal
  outputs have equal inputs. -/
theorem msgOps_collisionResistant (Commit : Type) [DecidableEq Commit]
    (signed : Nat → Msg Commit → Bool) :
    CollisionResistant (msgOps Commit signed) where
  node_inj := by intro _ _ _ _ h; injection h with h₁ h₂; exact ⟨h₁, h₂⟩
  leaf_inj := by intro _ _ _ _ h; injection h with h₁ h₂; exact ⟨h₁, h₂⟩
  leaf_ne_unwritten := by intro _ _ h; cases h
  sign_inj := by intro _ _ _ _ _ _ _ _ h; injection h with h₁ h₂ h₃ h₄; exact ⟨h₁, h₂, h₃, h₄⟩

/-- With `signed := honestSigned signedTrees`, EUF-CMA *holds* (it is not assumed). -/
theorem msgOps_eufCma {Commit : Type} [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat)) :
    EufCma (msgOps Commit (honestSigned signedTrees)) signedTrees := by
  intro pk msg sig _ hv
  simp only [msgOps, honestSigned, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨_, st, hst, hauth, hmsg⟩
  have hleaf : hashTreeLeaf (msgOps Commit (honestSigned signedTrees)) = symLeafHash := by
    funext l; cases l <;> rfl
  refine ⟨st, hst, hauth, ?_⟩
  rw [hmsg, hleaf]
  rfl

/-- Everything a holder of `witnesses` sees, other than seeds: hashes, revealed digests and
    signatures. Seeds are the attacker's key material `K`. -/
def witnessFrame {Commit : Type}
    (witnesses : List (PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit))) :
    List (Msg Commit) :=
  witnesses.flatMap fun p => p.hashes ++ p.entries.map .digest ++ [p.signature]

/-- Salts of written leaves outside branch `A`. -/
def OutsideSalt {Commit : Type} (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat))
    (inFork : Commit → Bool) (s : SymSeed) : Prop :=
  ∃ st ∈ signedTrees, ∃ j c, (j, TreeLeaf.written c s) ∈ treeLeaves st.tree ∧ inFork c = false

/-- **Cross-Fork Secrecy.**
    A peer holding *all* the fork witnesses for branch `A` (any number, from any sessions),
    and able to guess every possible commit digest, cannot test a single guess about branch
    `B`: every equality check it can compute from the witnesses has the same outcome when the
    contents of every leaf outside `A` are relabelled by any injective `π`.

    The shape of `B` (positions, run lengths, height) is public by design and is not hidden. -/
theorem crossFork_secrecy {Commit : Type} [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, TreeLeaf.written d s) ∈ treeLeaves st.tree →
        s = deriveSubseed SymSeed.left SymSeed.right 64 0 (.root (session st)) 0 idx)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, TreeLeaf.written c₁ s₁) ∈ treeLeaves st₁.tree →
          (idx, TreeLeaf.written c₂ s₂) ∈ treeLeaves st₂.tree → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Nat)
    (witnesses : List (PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit)))
    (hwit : ∀ p ∈ witnesses,
        ForkWitness (msgOps Commit (honestSigned signedTrees)) signedTrees session inFork domain p)
    [DecidablePred (OutsideSalt signedTrees inFork)]
    (π : Commit → Commit) (hπ : ∀ a b, π a = π b → a = b)
    (R₁ R₂ : Recipe Commit) :
    let K := witnesses.flatMap (·.seeds)
    let φ := witnessFrame witnesses
    R₁.eval K φ = R₂.eval K φ ↔
      R₁.eval K (φ.map (Msg.rename (OutsideSalt signedTrees inFork) π)) =
        R₂.eval K (φ.map (Msg.rename (OutsideSalt signedTrees inFork) π)) := by
  intro K φ
  refine guessing_indistinguishable _ π hπ K φ ?_ R₁ R₂
  rintro s hder ⟨st, hst, j, c, hleaf, hout⟩
  exact crossFork_salt_not_derivable (msgOps Commit (honestSigned signedTrees)) rfl rfl
    (msgOps_collisionResistant Commit _) signedTrees (msgOps_eufCma signedTrees) session hhonest hconsistent hheight
    inFork domain witnesses hwit st hst j c s hleaf hout hder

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

/-- Replace the digest of a written leaf by `π d` when its salt is `secret`. Salts and
  unwritten leaves are unchanged. -/
def TreeLeaf.relabel {Commit : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Commit → Commit) : TreeLeaf Commit SymSeed → TreeLeaf Commit SymSeed
  | .written d s => .written (if secret s then π d else d) s
  | .unwritten   => .unwritten

/-- Hashing a relabelled tree gives the renamed hash of the original tree. Relabelling the contents
  commutes with `treeHash`. -/
theorem treeHash_relabel {Commit : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Commit → Commit) {h p : Nat} (t : DyadicTree (TreeLeaf Commit SymSeed) h p) :
    treeHash symLeafHash Msg.node (DyadicTree.map (TreeLeaf.relabel secret π) t) =
      (treeHash symLeafHash Msg.node t).rename secret π := by
  induction t with
  | leaf p v =>
    cases v with
    | written d s =>
      by_cases hs : secret s <;>
        simp [DyadicTree.map, treeHash, TreeLeaf.relabel, symLeafHash, Msg.rename, hs]
    | unwritten => rfl
  | node l r ihl ihr => simp [DyadicTree.map, treeHash, Msg.rename, ihl, ihr]

/-- The same signed tree with every secret-salted leaf relabelled by `π`. Domain, author,
  sequence, length and height are unchanged. This is the tree an honest writer would
  have built in the relabelled world `W'`. -/
def SignedTree.relabel {Commit : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Commit → Commit) (st : SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat) :
    SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat where
  domain := st.domain
  author := st.author
  seqId  := st.seqId
  n      := st.n
  height := st.height
  tree   := DyadicTree.map (TreeLeaf.relabel secret π) st.tree
  hn_le  := st.hn_le
  honest_unwritten := by
    intro idx v hv hn
    rw [treeLeaves_map, List.mem_map] at hv
    rcases hv with ⟨⟨i, w⟩, hw, heq⟩
    simp only [Prod.map, id, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    rw [st.honest_unwritten _ _ hw hn]; rfl

/-- Rename the hash terms and the signature of a proof. The shape, the seeds and the
  revealed digests are unchanged. -/
def PeakProof.rename {Commit : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Commit → Commit) (p : PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit)) :
    PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit) :=
  { p with hashes := p.hashes.map (Msg.rename secret π), signature := p.signature.rename secret π }

/-- The frame of renamed witnesses is the renamed frame of the original witnesses. -/
theorem witnessFrame_rename {Commit : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Commit → Commit) (ws : List (PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit))) :
    witnessFrame (ws.map (PeakProof.rename secret π)) = (witnessFrame ws).map (Msg.rename secret π) := by
  simp only [witnessFrame, List.flatMap_map, List.map_flatMap, List.map_append, List.map_map]
  congr 1

/-- An injective renaming preserves equality tests between terms. -/
theorem rename_beq {Digest : Type} [DecidableEq Digest] (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Digest → Digest) (hπ : ∀ a b, π a = π b → a = b) (a b : Msg Digest) :
    (a.rename secret π == b.rename secret π) = (a == b) := by
  by_cases h : a = b
  · simp [h]
  · have : a.rename secret π ≠ b.rename secret π := fun he => h (Msg.rename_injective secret π hπ _ _ he)
    rw [beq_false_of_ne this, beq_false_of_ne h]

section RelabelledWorld

variable {Commit : Type} (secret : SymSeed → Prop) [DecidablePred secret]
    (π : Commit → Commit)

/-- Renaming commutes with one step of the stack-based Merkle fold. -/
theorem pushAndMerge_rename (stack : List (Nat × Msg Commit)) (h : Nat) (x : Msg Commit) :
    pushAndMerge Msg.node (stack.map (Prod.map id (Msg.rename secret π))) h (x.rename secret π) =
      (pushAndMerge Msg.node stack h x).map (Prod.map id (Msg.rename secret π)) := by
  induction stack generalizing h x with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨topH, left⟩ := e
    by_cases hh : topH = h
    · subst hh
      simp only [List.map_cons, Prod.map, id, pushAndMerge, beq_self_eq_true, ↓reduceIte]
      rw [← ih]; rfl
    · have : (topH == h) = false := by simpa using hh
      simp [pushAndMerge, this]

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

/-- Unwritten-padding hashes contain no salt, so renaming leaves them unchanged. -/
theorem unwrittenHash_rename [DecidableEq Commit] (sg : Nat → Msg Commit → Bool) (h : Nat) :
    (unwrittenHash (msgOps Commit sg) h).rename secret π = unwrittenHash (msgOps Commit sg) h := by
  induction h with
  | zero => rfl
  | succ c ih => simp only [unwrittenHash, msgOps, Msg.rename] at ih ⊢; simp [ih]

/-- Unwritten-padding hashes do not depend on the signing predicate. -/
theorem unwrittenHash_signed [DecidableEq Commit] (sg sg' : Nat → Msg Commit → Bool) (h : Nat) :
    unwrittenHash (msgOps Commit sg) h = unwrittenHash (msgOps Commit sg') h := by
  induction h with
  | zero => rfl
  | succ c ih => simp only [unwrittenHash, msgOps] at ih ⊢; rw [ih]

/-- A renamed message is honestly signed in the relabelled world exactly when the original message
  is honestly signed in the original world. -/
theorem honestSigned_relabel [DecidableEq Commit] (hπ : ∀ a b, π a = π b → a = b)
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat)) (pk : Nat) (m : Msg Commit) :
    honestSigned (signedTrees.map (SignedTree.relabel secret π)) pk (m.rename secret π) =
      honestSigned signedTrees pk m := by
  simp only [honestSigned, List.any_map]
  congr 1; funext st
  simp only [Function.comp, SignedTree.relabel, treeHash_relabel]
  have : (Msg.signMsg st.domain ((treeHash symLeafHash Msg.node st.tree).rename secret π) st.seqId st.height)
      = (Msg.signMsg st.domain (treeHash symLeafHash Msg.node st.tree) st.seqId st.height).rename secret π := rfl
  rw [this, rename_beq secret π hπ]


/-- A set of seeds closed under GGM children (e.g. everything derivable from a key set). -/
structure SeedClosed (P : SymSeed → Prop) : Prop where
  left  : ∀ s h p, P s → P (.left s h p)
  right : ∀ s h p, P s → P (.right s h p)

/-- A set closed under GGM children contains every descendant of each of its seeds. -/
theorem SeedClosed.descendant {P : SymSeed → Prop} (hP : SeedClosed P) {a b : SymSeed}
    (hd : IsSeedDescendant a b) (ha : P a) : P b := by
  induction hd with
  | refl => exact ha
  | stepL h p _ ih => exact hP.left _ h p ih
  | stepR h p _ ih => exact hP.right _ h p ih

/-- The salts streamed out of a block seed stay inside any child-closed set that holds the block
  seed. -/
theorem streamBlockSalts_closed {P : SymSeed → Prop} (hP : SeedClosed P) :
    ∀ h p s, P s → ∀ x ∈ streamBlockSalts SymSeed.left SymSeed.right h p s, P x
  | 0, _, s, hs, x, hx => by simp [streamBlockSalts] at hx; exact hx ▸ hs
  | c + 1, p, s, hs, x, hx => by
    simp only [streamBlockSalts, List.mem_append] at hx
    rcases hx with hx | hx
    · exact streamBlockSalts_closed hP c p _ (hP.left s c p hs) x hx
    · exact streamBlockSalts_closed hP c _ _ (hP.right s c _ hs) x hx

/-- Expanding a cover of block seeds gives only salts inside any child-closed set that holds the
  cover's seeds. -/
theorem expandBlockSeeds_closed {P : SymSeed → Prop} (hP : SeedClosed P) :
    ∀ cov : List (Peak × SymSeed), (∀ y ∈ cov, P y.2) →
      ∀ x ∈ expandBlockSeeds SymSeed.left SymSeed.right cov, P x
  | [], _, x, hx => by simp [expandBlockSeeds] at hx
  | (b, s) :: rest, hcov, x, hx => by
    simp only [expandBlockSeeds, List.mem_append] at hx
    rcases hx with hx | hx
    · exact streamBlockSalts_closed hP b.h b.p s (hcov _ (List.mem_cons_self ..)) x hx
    · exact expandBlockSeeds_closed hP rest (fun y hy => hcov y (List.mem_cons_of_mem _ hy)) x hx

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
theorem obtainBlockSeeds_closed {P : SymSeed → Prop} (hP : SeedClosed P)
    (wc : Option (List (Peak × SymSeed))) (hwc : ∀ cov, wc = some cov → ∀ y ∈ cov, P y.2)
    (bs : List Peak) (seeds : List SymSeed) (hseeds : ∀ s ∈ seeds, P s)
    (bSeeds rem : List SymSeed)
    (h : obtainBlockSeeds SymSeed.left SymSeed.right wc bs seeds = some (bSeeds, rem)) :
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
        exact hP.descendant (deriveSubseed_isDescendant _ _ _ _ _)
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
def ParseResult.rename (r : ParseResult (Msg Commit) Commit SymSeed) :
    ParseResult (Msg Commit) Commit SymSeed :=
  { r with blocks := r.blocks.map (Prod.map id (Msg.rename secret π)),
           remHashes := r.remHashes.map (Msg.rename secret π) }

/-- Run parsing is natural in the renaming: parsing renamed hashes in the relabelled world gives the
  renamed parse of the original. The seeds must lie in a child-closed set that holds no secret
  salt. -/
theorem parseRuns_rename [DecidableEq Commit] (sg sg' : Nat → Msg Commit → Bool)
    {P : SymSeed → Prop} (hP : SeedClosed P) (hPs : ∀ s, P s → ¬ secret s)
    (wc : Option (List (Peak × SymSeed))) (hwc : ∀ cov, wc = some cov → ∀ y ∈ cov, P y.2) :
    ∀ runs pos seeds hashes entries, (∀ s ∈ seeds, P s) →
      parseRuns (msgOps Commit sg') id wc pos runs seeds (hashes.map (Msg.rename secret π)) entries =
        (parseRuns (msgOps Commit sg) id wc pos runs seeds hashes entries).map
          (ParseResult.rename secret π)
  | [], pos, seeds, hashes, entries, _ => rfl
  | (true, c) :: rest, pos, seeds, hashes, entries, hs => by
    simp only [parseRuns, List.length_map]
    split
    · rfl
    · rw [← List.map_drop, parseRuns_rename sg sg' hP hPs wc hwc rest (pos + c) seeds _ entries hs]
      cases parseRuns (msgOps Commit sg) id wc (pos + c) rest seeds
          (hashes.drop (cover pos c).length) entries with
      | none => rfl
      | some tail => simp [ParseResult.rename, ← List.map_take, List.zip_map_right]
  | (false, c) :: rest, pos, seeds, hashes, entries, hs => by
    simp only [parseRuns, msgOps]
    cases hob : obtainBlockSeeds SymSeed.left SymSeed.right wc (cover pos c) seeds with
    | none => rfl
    | some bp =>
      obtain ⟨bSeeds, rem⟩ := bp
      obtain ⟨hbS, hrem⟩ := obtainBlockSeeds_closed hP wc hwc _ seeds hs bSeeds rem hob
      simp only
      split
      · rfl
      · have ih := parseRuns_rename sg sg' hP hPs wc hwc rest (pos + c) rem hashes (entries.drop c) hrem
        simp only [msgOps] at ih
        rw [ih]
        cases parseRuns _ id wc (pos + c) rest rem hashes (entries.drop c) with
        | none => rfl
        | some tail =>
          simp only [Option.map_some, ParseResult.rename, List.map_append, unitBlocks_map, List.map_map]
          have hfix : ∀ rs ∈ (entries.take c).zip
              (expandBlockSeeds SymSeed.left SymSeed.right ((cover pos c).zip bSeeds)),
              (Msg.leaf (id rs.1) rs.2 : Msg Commit).rename secret π = Msg.leaf (id rs.1) rs.2 := by
            intro rs hrs
            have hsalt := expandBlockSeeds_closed hP _
              (fun y hy => hbS _ (List.of_mem_zip hy).2) _ (List.of_mem_zip hrs).2
            simp [Msg.rename, hPs _ hsalt]
          have hmap : List.map (Msg.rename secret π ∘ fun rs => Msg.leaf (id rs.1) rs.2)
              ((entries.take c).zip
                (expandBlockSeeds SymSeed.left SymSeed.right ((cover pos c).zip bSeeds))) =
              List.map (fun rs => (Msg.leaf (id rs.1) rs.2 : Msg Commit))
              ((entries.take c).zip
                (expandBlockSeeds SymSeed.left SymSeed.right ((cover pos c).zip bSeeds))) :=
            List.map_congr_left hfix
          rw [hmap]


/-- The wide cover depends only on the proof's shape and seeds, so renaming leaves it unchanged. -/
theorem wideCoverForProof_rename
    (p : PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit)) :
    wideCoverForProof (PeakProof.rename secret π p) = wideCoverForProof p := by
  unfold wideCoverForProof
  simp [PeakProof.rename]

/-- The cover and initial seeds that `wideCoverForProof` returns stay inside any set that holds the
  proof's seeds. -/
theorem wideCoverForProof_closed {P : SymSeed → Prop}
    (p : PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit)) (hseeds : ∀ s ∈ p.seeds, P s)
    (wc : Option (List (Peak × SymSeed))) (init : List SymSeed)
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
    {P : SymSeed → Prop} (hP : SeedClosed P) (hPs : ∀ s, P s → ¬ secret s)
    (domain : Nat) (p : PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit))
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
      have hpr := parseRuns_rename secret π sg sg' hP hPs wc hwcP
        (expandRuns p.firstHidden p.runLengths) 0 init p.hashes p.entries hinit
      simp only [PeakProof.rename] at hpr ⊢
      rw [hpr]
      cases parseRuns (msgOps Commit sg) id wc 0 (expandRuns p.firstHidden p.runLengths) init
          p.hashes p.entries with
      | none => rfl
      | some parsed =>
        simp only [Option.map_some, ParseResult.rename, List.isEmpty_map]
        have huw : unwrittenBlocks (msgOps Commit sg') (2 ^ p.height - p.unwritten) p.unwritten =
            (unwrittenBlocks (msgOps Commit sg) (2 ^ p.height - p.unwritten) p.unwritten).map
              (Prod.map id (Msg.rename secret π)) := by
          unfold unwrittenBlocks
          simp only [List.map_map]
          congr 1; funext b
          simp [unwrittenHash_rename, unwrittenHash_signed sg' sg]
        have hfeed : feedBlocks (msgOps Commit sg').hashNode []
              (List.map (fun bh => (bh.fst.h, bh.snd))
                (List.map (Prod.map id (Msg.rename secret π)) parsed.blocks ++
                  unwrittenBlocks (msgOps Commit sg') (2 ^ p.height - p.unwritten) p.unwritten)) =
            (feedBlocks (msgOps Commit sg).hashNode []
              (List.map (fun bh => (bh.fst.h, bh.snd))
                (parsed.blocks ++ unwrittenBlocks (msgOps Commit sg) (2 ^ p.height - p.unwritten)
                  p.unwritten))).map (Prod.map id (Msg.rename secret π)) := by
          rw [huw, ← List.map_append, List.map_map]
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
theorem leafSalt_injective {k₁ k₂ j₁ j₂ : Nat} (hj₁ : j₁ < 2 ^ 64) (hj₂ : j₂ < 2 ^ 64)
    (h : deriveSubseed SymSeed.left SymSeed.right 64 0 (.root k₁) 0 j₁ =
      deriveSubseed SymSeed.left SymSeed.right 64 0 (.root k₂) 0 j₂) :
    k₁ = k₂ ∧ j₁ = j₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg SymSeed.rootId h
    rwa [deriveSubseed_rootId, deriveSubseed_rootId] at this
  · have outer : ∀ k j, j < 2 ^ 64 →
        (deriveSubseed SymSeed.left SymSeed.right 64 0 (.root k) 0 j).outerBlock = some ⟨0, j⟩ :=
      fun k j hj => (deriveSubseed_sym_depth_outer ⟨64, 0⟩ ⟨0, j⟩ (.root k)
        (Nat.dvd_zero _) (Nat.one_dvd _) (by dsimp only; omega)
        (by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]; omega)).2
    have := congrArg SymSeed.outerBlock h
    rw [outer k₁ j₁ hj₁, outer k₂ j₂ hj₂] at this
    injection this with this
    injection this

/-- Relabel the contents of every leaf outside branch `A`. -/
def TreeLeaf.relabelBranch {Commit : Type} (inFork : Commit → Bool) (π : Commit → Commit) :
    TreeLeaf Commit SymSeed → TreeLeaf Commit SymSeed
  | .written c s => .written (if inFork c then c else π c) s
  | .unwritten   => .unwritten


/-- Relabelling the secret-salted leaves is exactly relabelling the contents of branch `B`:
    every leaf outside `A` gets `π`, every leaf in `A` is unchanged, salts are unchanged. -/
theorem relabel_eq_relabelBranch [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, TreeLeaf.written d s) ∈ treeLeaves st.tree →
        s = deriveSubseed SymSeed.left SymSeed.right 64 0 (.root (session st)) 0 idx)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, TreeLeaf.written c₁ s₁) ∈ treeLeaves st₁.tree →
          (idx, TreeLeaf.written c₂ s₂) ∈ treeLeaves st₂.tree → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) [DecidablePred (OutsideSalt signedTrees inFork)] :
    ∀ st ∈ signedTrees,
      treeLeaves (SignedTree.relabel (OutsideSalt signedTrees inFork) π st).tree =
        (treeLeaves st.tree).map (Prod.map id (TreeLeaf.relabelBranch inFork π)) := by
  have hbound : ∀ st ∈ signedTrees, ∀ j v, (j, v) ∈ treeLeaves st.tree → j < 2 ^ 64 := by
    intro st hst j v hv
    have hb := (treeLeaves_bounds st.tree _ hv).2
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (hheight st hst)
    dsimp at hb; omega
  intro st hst
  simp only [SignedTree.relabel]
  rw [treeLeaves_map]
  apply List.map_congr_left
  rintro ⟨j, v⟩ hv
  cases v with
  | unwritten => rfl
  | written c s =>
    cases hc : inFork c with
    | false =>
      have hs : OutsideSalt signedTrees inFork s := ⟨st, hst, j, c, hv, hc⟩
      simp [Prod.map, TreeLeaf.relabel, TreeLeaf.relabelBranch, hs, hc]
    | true =>
      have hs : ¬ OutsideSalt signedTrees inFork s := by
        rintro ⟨st₂, hst₂, j₂, c₂, hv₂, hc₂⟩
        obtain ⟨hk, rfl⟩ := leafSalt_injective (hbound st hst _ _ hv) (hbound st₂ hst₂ _ _ hv₂)
          ((hhonest st hst j c s hv).symm.trans (hhonest st₂ hst₂ _ c₂ s hv₂))
        have := hconsistent st hst st₂ hst₂ hk j c s c₂ s hv hv₂
        subst this
        simp [hc] at hc₂
      simp [Prod.map, TreeLeaf.relabel, TreeLeaf.relabelBranch, hs, hc]

/-- **The relabelled world.** Take the world `W` of `crossFork_secrecy` and build `W'` by
    relabelling the contents of every leaf outside `A` by `π`, with the honest writers signing
    the relabelled trees. Then:
    1. `W'` differs from `W` only in `B`'s contents (salts, `A` and the shape are unchanged);
    2. each `A` witness of `W`, with its hashes and signature relabelled, verifies in `W'` and
       reveals exactly the same `A` leaves;
    3. the frame of those relabelled witnesses is exactly `φ.map rename`. -/
theorem crossFork_relabelled_world [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, TreeLeaf.written d s) ∈ treeLeaves st.tree →
        s = deriveSubseed SymSeed.left SymSeed.right 64 0 (.root (session st)) 0 idx)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, TreeLeaf.written c₁ s₁) ∈ treeLeaves st₁.tree →
          (idx, TreeLeaf.written c₂ s₂) ∈ treeLeaves st₂.tree → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Nat)
    (witnesses : List (PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit)))
    (hwit : ∀ p ∈ witnesses,
        ForkWitness (msgOps Commit (honestSigned signedTrees)) signedTrees session inFork domain p)
    [DecidablePred (OutsideSalt signedTrees inFork)]
    (hπ : ∀ a b, π a = π b → a = b) :
    let secret := OutsideSalt signedTrees inFork
    let world' := signedTrees.map (SignedTree.relabel secret π)
    (∀ st ∈ signedTrees, treeLeaves (SignedTree.relabel secret π st).tree =
        (treeLeaves st.tree).map (Prod.map id (TreeLeaf.relabelBranch inFork π))) ∧
    (∀ p ∈ witnesses,
        verifyProofDetail (msgOps Commit (honestSigned world')) domain (PeakProof.rename secret π p) id =
          (verifyProofDetail (msgOps Commit (honestSigned signedTrees)) domain p id).map
            (Prod.map (Msg.rename secret π) id)) ∧
    witnessFrame (witnesses.map (PeakProof.rename secret π)) =
      (witnessFrame witnesses).map (Msg.rename secret π) := by
  intro secret world'
  refine ⟨relabel_eq_relabelBranch π signedTrees session hhonest hconsistent hheight inFork,
    fun p hp => ?_, witnessFrame_rename secret π witnesses⟩
  let K := witnesses.flatMap (·.seeds)
  have hK : ∀ s, DerivableFrom K s → ¬ secret s := by
    rintro s hder ⟨st, hst, j, c, hleaf, hout⟩
    exact crossFork_salt_not_derivable (msgOps Commit (honestSigned signedTrees)) rfl rfl
      (msgOps_collisionResistant Commit _) signedTrees (msgOps_eufCma signedTrees) session hhonest
      hconsistent hheight inFork domain witnesses hwit st hst j c s hleaf hout hder
  exact verifyProofDetail_rename secret π hπ _ _ (honestSigned_relabel secret π hπ signedTrees)
    ⟨fun _ h p => DerivableFrom.left h p, fun _ h p => DerivableFrom.right h p⟩ hK domain p
    (fun s hs => DerivableFrom.base (List.mem_flatMap.mpr ⟨p, hp, hs⟩))

/-- **Cross-fork secrecy, two-world form.** The attacker's view in `W` (the `A` witnesses) and
    its view in the relabelled world `W'` (the same witnesses as `W'`'s writers would produce
    them, see `crossFork_relabelled_world`) pass exactly the same equality tests. -/
theorem crossFork_worlds_indistinguishable [DecidableEq Commit]
    (signedTrees : List (SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat))
    (session : SignedTree Nat Commit (Msg Commit) SymSeed Nat Nat → Nat)
    (hhonest : ∀ st ∈ signedTrees, ∀ idx d s, (idx, TreeLeaf.written d s) ∈ treeLeaves st.tree →
        s = deriveSubseed SymSeed.left SymSeed.right 64 0 (.root (session st)) 0 idx)
    (hconsistent : ∀ st₁ ∈ signedTrees, ∀ st₂ ∈ signedTrees, session st₁ = session st₂ →
        ∀ idx c₁ s₁ c₂ s₂, (idx, TreeLeaf.written c₁ s₁) ∈ treeLeaves st₁.tree →
          (idx, TreeLeaf.written c₂ s₂) ∈ treeLeaves st₂.tree → c₁ = c₂)
    (hheight : ∀ st ∈ signedTrees, st.height ≤ 64)
    (inFork : Commit → Bool) (domain : Nat)
    (witnesses : List (PeakProof Nat Nat SymSeed (Msg Commit) Commit (Msg Commit)))
    (hwit : ∀ p ∈ witnesses,
        ForkWitness (msgOps Commit (honestSigned signedTrees)) signedTrees session inFork domain p)
    [DecidablePred (OutsideSalt signedTrees inFork)]
    (hπ : ∀ a b, π a = π b → a = b) (R₁ R₂ : Recipe Commit) :
    let K := witnesses.flatMap (·.seeds)
    let φ  := witnessFrame witnesses
    let φ' := witnessFrame (witnesses.map (PeakProof.rename (OutsideSalt signedTrees inFork) π))
    R₁.eval K φ = R₂.eval K φ ↔ R₁.eval K φ' = R₂.eval K φ' := by
  intro K φ φ'
  simp only [φ', witnessFrame_rename]
  exact crossFork_secrecy signedTrees session hhonest hconsistent hheight inFork domain witnesses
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
def seedAt (k : Nat) (b : Peak) : SymSeed :=
  deriveSubseed SymSeed.left SymSeed.right 64 0 (.root k) b.h b.p

/-- Salt `i` of session `k`. -/
def salt (k i : Nat) : SymSeed := seedAt k ⟨0, i⟩

/-- Digest `i` of session `k`: `10, 20` in session `7`, and `11, 12, 13` in session `8`. -/
def digest (k i : Nat) : Nat := if k = 7 then (if i = 0 then 10 else 20) else 11 + i

/-- The first `n` leaves of session `k`, signed by author `1` in domain `0`. -/
def signed (k n H : Nat) (hn : n ≤ 2 ^ H) : SignedTree Nat Nat (Msg Nat) SymSeed Nat Nat where
  domain := 0
  author := 1
  seqId  := k
  n      := n
  height := H
  tree   := buildSequenceTree (fun i => (digest k i, salt k i)) n H
  hn_le  := hn
  honest_unwritten := by
    intro idx v hv hle
    rw [buildTree_leaf_eq _ _ _ _ _ hv, ite_eq_right (by omega)]

/-- The forked session, with `B`'s leaf at index `1`. -/
def st : SignedTree Nat Nat (Msg Nat) SymSeed Nat Nat := signed 7 2 1 (by decide)

/-- Session `8` after two leaves. -/
def st₂ : SignedTree Nat Nat (Msg Nat) SymSeed Nat Nat := signed 8 2 1 (by decide)

/-- Session `8` after three leaves. -/
def st₃ : SignedTree Nat Nat (Msg Nat) SymSeed Nat Nat := signed 8 3 2 (by decide)

/-- Every tree the honest writers signed. -/
def trees : List (SignedTree Nat Nat (Msg Nat) SymSeed Nat Nat) := [st, st₂, st₃]

/-- Branch `B` is the commit with digest `20`. -/
def inForkA (c : Nat) : Bool := c != 20

/-- The honest signature on a tree. -/
def sign (t : SignedTree Nat Nat (Msg Nat) SymSeed Nat Nat) : Msg Nat :=
  .sig t.author (.signMsg t.domain (treeHash symLeafHash Msg.node t.tree) t.seqId t.height)

/-- The redacted witness for `10`. It carries only `salt 7 0`, and `B`'s leaf appears only as its
  salted hash. -/
def witnessA : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat) where
  author      := 1
  seqId       := 7
  height      := 1
  unwritten   := 0
  firstHidden := false
  runLengths  := [1, 1]
  seedMode    := .revealed
  seeds       := [salt 7 0]
  hashes      := [.leaf 20 (salt 7 1)]
  entries     := [10]
  signature   := sign st

/-- The loose proof for `12`. Its step seed also derives the salt of the hidden leaf `11`. -/
def witnessLoose : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat) :=
  mkLooseTreeProof 1 8 1 (seedAt 8 (stepBlock 2)) [.leaf 11 (salt 8 0)] 12 (sign st₂)

/-- A non-redacting boundary slice that reveals `11` and `12`. It keeps `cover(0, 3)`, so it also
  carries the salt of the hidden leaf `13`. -/
def witnessSlice : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat) where
  author      := 1
  seqId       := 8
  height      := 2
  unwritten   := 1
  firstHidden := false
  runLengths  := [2, 1]
  seedMode    := .prefix
  seeds       := (peaks 3).map (seedAt 8)
  hashes      := [.leaf 13 (salt 8 2)]
  entries     := [11, 12]
  signature   := sign st₃

/-- Every witness the fork hands out. -/
def witnesses : List (PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat)) :=
  [witnessA, witnessLoose, witnessSlice]

/-- `p` verifies and reveals only commits of branch `A`, as a decidable check. -/
def accepted (p : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat)) : Bool :=
  (verifyProofDetail (msgOps Nat (honestSigned trees)) 0 p id).any fun r =>
    r.2.all fun t => inForkA t.2.1

/-- Unpack `accepted` into the form `ForkWitness` uses. -/
theorem accepted_spec {p : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat)}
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
theorem signed_leaf {k n H : Nat} {hn : n ≤ 2 ^ H} {i d : Nat} {s : SymSeed}
    (h : (i, TreeLeaf.written d s) ∈ treeLeaves (signed k n H hn).tree) :
    d = digest k i ∧ s = salt k i := by
  have := buildTree_leaf_eq _ _ _ _ _ h
  split at this
  · simpa using this
  · cases this

/-- Every index below `n` is a written leaf. -/
theorem signed_mem {k n H : Nat} {hn : n ≤ 2 ^ H} {i : Nat} (hi : i < n) :
    (i, TreeLeaf.written (digest k i) (salt k i)) ∈ treeLeaves (signed k n H hn).tree := by
  have := buildTree_leaf_mem
    (fun i => if i < n then TreeLeaf.written (digest k i) (salt k i) else .unwritten)
    H 0 i (Nat.zero_le _) (by omega)
  rwa [ite_eq_left hi] at this

/-- Every written leaf of `trees` holds the digest and salt of its session at its index. -/
theorem trees_leaf : ∀ t ∈ trees, ∀ i d s, (i, TreeLeaf.written d s) ∈ treeLeaves t.tree →
    d = digest t.seqId i ∧ s = salt t.seqId i := by
  intro t ht i d s h
  simp only [trees, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact signed_leaf h

/-- The example's salts come from its session roots, as the honest-writer hypothesis requires. -/
theorem hhonest : ∀ t ∈ trees, ∀ i d s, (i, TreeLeaf.written d s) ∈ treeLeaves t.tree →
    s = deriveSubseed SymSeed.left SymSeed.right 64 0 (.root t.seqId) 0 i :=
  fun t ht i d s h => (trees_leaf t ht i d s h).2

/-- Trees of one session agree on every digest. `st₂` and `st₃` share session `8`. -/
theorem hconsistent : ∀ t₁ ∈ trees, ∀ t₂ ∈ trees, t₁.seqId = t₂.seqId →
    ∀ i c₁ s₁ c₂ s₂, (i, TreeLeaf.written c₁ s₁) ∈ treeLeaves t₁.tree →
      (i, TreeLeaf.written c₂ s₂) ∈ treeLeaves t₂.tree → c₁ = c₂ := by
  intro t₁ h₁ t₂ h₂ hk i c₁ s₁ c₂ s₂ m₁ m₂
  rw [(trees_leaf t₁ h₁ i c₁ s₁ m₁).1, (trees_leaf t₂ h₂ i c₂ s₂ m₂).1, hk]

/-- Every digest of session `8` is in branch `A`. -/
theorem inside_session8 {n H m : Nat} {hn : n ≤ 2 ^ H} (hm : m ≤ n) (h9 : n ≤ 9) :
    ∀ i < m, ∃ c s, (i, TreeLeaf.written c s) ∈ treeLeaves (signed 8 n H hn).tree ∧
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
  · exact .inl rfl
  · exact .inr ⟨st₂, by simp [trees], by decide +kernel, inside_session8 (by decide +kernel) (by decide)⟩
  · exact .inr ⟨st₃, by simp [trees], rfl, inside_session8 (by decide) (by decide)⟩

/-- **Non-vacuity, kernel-checked.** The concrete fork satisfies every hypothesis of
    `crossFork_secrecy`, uses every seed mode, and has a leaf outside `A` whose salt stays
    underivable. -/
theorem crossFork_nonvacuous :
    (∀ t ∈ trees, t.height ≤ 64) ∧
    (∀ p ∈ witnesses,
      ForkWitness (msgOps Nat (honestSigned trees)) trees (·.seqId) inForkA 0 p) ∧
    witnesses.map (·.seedMode) = [.revealed, .looseStep, .prefix] ∧
    OutsideSalt trees inForkA (salt 7 1) ∧
    ¬ DerivableFrom (witnesses.flatMap (·.seeds)) (salt 7 1) := by
  have hheight : ∀ t ∈ trees, t.height ≤ 64 := by
    intro t ht
    simp only [trees, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  have hst : st ∈ trees := List.mem_cons_self ..
  have hleaf : (1, TreeLeaf.written 20 (salt 7 1)) ∈ treeLeaves st.tree := signed_mem (by decide)
  exact ⟨hheight, witnesses_fork, rfl, ⟨st, hst, 1, 20, hleaf, rfl⟩,
    crossFork_salt_not_derivable (msgOps Nat (honestSigned trees)) rfl rfl
      (msgOps_collisionResistant Nat _) trees (msgOps_eufCma trees) (·.seqId) hhonest hconsistent
      hheight inForkA 0 witnesses witnesses_fork st hst 1 20 (salt 7 1) hleaf rfl⟩

/-- `witnessSlice` with the seed of its hidden block replaced by `B`'s salt. -/
def witnessForged : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat) :=
  { witnessSlice with seeds := [seedAt 8 ⟨1, 0⟩, salt 7 1] }

unseal deriveSubseed in
/-- **Why `VerbatimInside.seeds_honest` is a hypothesis.** Verification does not authenticate a
    `Prefix` seed whose block reveals no leaf. `witnessForged` verifies, reveals only `A`, and is
    cut from a sequence wholly inside `A`, but it hands over the salt of `B`'s leaf. -/
theorem prefix_seed_unauthenticated :
    accepted witnessForged = true ∧ DerivableFrom witnessForged.seeds (salt 7 1) :=
  ⟨by decide +kernel, .base (by simp [witnessForged])⟩

end CrossForkExample

/-! ## 9. Known leak: the pre-fork leaf count

TODO(count-hiding). A redacted fork proof does *not* hide the pre-fork leaf count `n`. The
hidden run `[r, 2^H)` is emitted as one hash per aligned block. A block that is all padding
hashes to the public constant `UNWRITTEN[h]`, so anyone can tell which hidden blocks are
empty. `n` stays hidden only within the block that holds the boundary between written leaves
and padding.

The example forks height-3 trees to their first five leaves. For `n ∈ {5, 6, 7, 8}` the
redacted proofs have the same header, but `n = 5` and `n = 6` are each identified exactly.
This is why CFS treats `B`'s shape as public. `design/cross-fork-secrecy.md` sketches the
planned fix (fixed height plus per-tree chaff for padding blocks). -/

namespace CountLeak

/-- Symbolic operations that accept every signature: slicing never checks it. -/
abbrev ops := msgOps Nat (fun _ _ => true)

/-- The GGM seed of block `b` in a session with root seed `7`. -/
def seedAt (b : Peak) : SymSeed := deriveSubseed SymSeed.left SymSeed.right 64 0 (.root 7) b.h b.p

/-- An honest `Prefix` proof of an `n`-leaf sequence with digests `1, …, n`. -/
def full (n : Nat) : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat) :=
  mkFullTreeProof 1 0 n ((cover 0 n).map seedAt) ((List.range n).map (· + 1)) (.digest 0)

/-- Fork the `n`-leaf sequence to its first five leaves, redacting. -/
def fork (n : Nat) := sliceProof ops (full n) id (· < 5) true

/-- The shape a redacted fork proof shows: height, `unwritten`, first-run kind, run lengths. -/
def forkHeader (n : Nat) : Option (Nat × Nat × Bool × List Nat) :=
  (fork n).map fun (p, _) => (p.height, p.unwritten, p.firstHidden, p.runLengths)

/-- For each hidden hash of the fork proof, whether it equals a public `UNWRITTEN[h]`. -/
def forkPadding (n : Nat) : Option (List Bool) :=
  (fork n).map fun (p, _) => p.hashes.map fun x => (List.range 4).any (x == unwrittenHash ops ·)

unseal deriveSubseed in
/-- The four fork proofs for `n ∈ {5, 6, 7, 8}` have the same header: `unwritten = 0` does
  hide `n` from the header. -/
theorem forks_same_header :
    [5, 6, 7, 8].map forkHeader = List.replicate 4 (some (3, 0, false, [5, 3])) := by
  decide +kernel

unseal deriveSubseed in
/-- The hidden hashes still give `n` away: comparing them with the public padding constants
  identifies `n = 5` and `n = 6` exactly, and leaves only `{7, 8}` ambiguous. -/
theorem forks_padding :
    [5, 6, 7, 8].map forkPadding =
      [some [true, true], some [false, true], some [false, false], some [false, false]] := by
  decide +kernel

end CountLeak

end TwinPeaks.Impl
