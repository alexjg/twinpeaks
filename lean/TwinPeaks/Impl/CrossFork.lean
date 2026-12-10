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
  2. `crossFork_salt_not_derivable`: the union of the seeds of *all* `A`
     witnesses (any number, any sessions) derives no salt of any leaf outside `A`.
-/
import TwinPeaks.Impl.Refinement

namespace TwinPeaks

/-! ## 1. GGM seed provenance -/

/-- The session root a symbolic seed was derived from. -/
def SymSeed.rootId : SymSeed → Nat
  | .root k      => k
  | .left s _ _  => s.rootId
  | .right s _ _ => s.rootId

theorem IsSeedDescendant.rootId_eq {a b : SymSeed} (h : IsSeedDescendant a b) :
    b.rootId = a.rootId := by
  induction h with
  | refl => rfl
  | stepL _ _ _ ih => exact ih
  | stepR _ _ _ ih => exact ih

theorem deriveSubseed_rootId (hAnc pAnc : Nat) (sAnc : SymSeed) (hSub pSub : Nat) :
    (deriveSubseed SymSeed.left SymSeed.right hAnc pAnc sAnc hSub pSub).rootId = sAnc.rootId :=
  (deriveSubseed_isDescendant hAnc pAnc sAnc hSub pSub).rootId_eq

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

/-! ## 3. Cross-fork salt secrecy -/

/-- **Cross-Fork Salt Secrecy.**
    Let `witnesses` be *any* collection of verifying redacted proofs whose revealed commits all
    lie in branch `A` (`inFork`). Then the union of *all* their seeds derives the salt of **no**
    written leaf outside `A`, in any honestly signed tree, in any session.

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
    (hwit : ∀ p ∈ witnesses, p.seedMode = .revealed ∧
        ∃ root rev, verifyProofDetail ops domain p id = some (root, rev) ∧
          ∀ t ∈ rev, inFork t.2.1 = true) :
    ∀ st ∈ signedTrees, ∀ j c s, (j, TreeLeaf.written c s) ∈ treeLeaves st.tree →
      inFork c = false → ¬ DerivableFrom (witnesses.flatMap (·.seeds)) s := by
  intro st hst j c s hleaf hout hder
  rw [derivableFrom_iff_descendant] at hder
  rcases hder with ⟨s', hs'_mem, hdesc⟩
  rcases List.mem_flatMap.mp hs'_mem with ⟨p, hp, hs'p⟩
  rcases hwit p hp with ⟨hrm, root, rev, hver, hrevA⟩
  rcases verifyProof_sound ops hcr signedTrees heuf domain p id root rev hver with
    ⟨stp, hstp, _, _, _, _, _, hrev_in⟩
  rcases redacted_seeds_structure ops hggmL hggmR domain p root rev hver hrm stp
      (.root (session stp)) (hhonest stp hstp) hrev_in s' hs'p with
    ⟨b, _, hbal, hbe64, hcov, rfl⟩
  have hs_eq := hhonest st hst j c s hleaf
  rw [hggmL, hggmR] at hs_eq
  subst hs_eq
  have hsess : session st = session stp := by
    have := hdesc.rootId_eq
    rw [deriveSubseed_rootId, deriveSubseed_rootId] at this
    simpa [SymSeed.rootId] using this
  by_cases hbj : b.ContainsIndex j
  · rcases hcov j hbj with ⟨r, salt, hmem⟩
    have hc_eq := hconsistent st hst stp hstp hsess j c _ r salt hleaf (hrev_in j r salt hmem).2
    have hin := hrevA _ hmem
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

/-! ## 4. Offline guessing attacks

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

/-! ## 5. End-to-end: Twin Peaks over symbolic hashes -/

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
    A peer holding *all* the redacted witnesses for branch `A` (any number, from any sessions),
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
    (hwit : ∀ p ∈ witnesses, p.seedMode = .revealed ∧
        ∃ root rev, verifyProofDetail (msgOps Commit (honestSigned signedTrees)) domain p id = some (root, rev) ∧
          ∀ t ∈ rev, inFork t.2.1 = true)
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

/-! ## 6. Non-vacuity check

One session writes `10` (branch `A`) then `20` (branch `B`). The redacted `A` witness verifies
under `msgOps`/`honestSigned`, carries only `A`'s seed, and exposes `B` only as the salted leaf
hash `H(20 ‖ salt₁)`. (`#guard` runs the compiled evaluator: the kernel cannot reduce the
well-founded `deriveSubseed` fast enough for `decide`.) -/

namespace CrossForkExample

def salt (i : Nat) : SymSeed := deriveSubseed SymSeed.left SymSeed.right 64 0 (.root 7) 0 i

def tree : DyadicTree (TreeLeaf Nat SymSeed) 1 0 :=
  buildSequenceTree (fun i => (if i = 0 then 10 else 20, salt i)) 2 1

def st : SignedTree Nat Nat (Msg Nat) SymSeed Nat Nat where
  domain := 0
  author := 1
  seqId  := 0
  n      := 2
  height := 1
  tree   := tree
  hn_le  := by decide
  honest_unwritten := by
    intro idx v h hle
    simp [tree, buildSequenceTree, buildTree, treeLeaves] at h
    omega

def witnessA : PeakProof Nat Nat SymSeed (Msg Nat) Nat (Msg Nat) where
  author      := 1
  seqId       := 0
  height      := 1
  unwritten   := 0
  firstHidden := false
  runLengths  := [1, 1]
  seedMode    := .revealed
  seeds       := [salt 0]
  hashes      := [.leaf 20 (salt 1)]
  entries     := [10]
  signature   := .sig 1 (.signMsg 0 (.node (.leaf 10 (salt 0)) (.leaf 20 (salt 1))) 0 1)

#guard ((verifyProofDetail (msgOps Nat (honestSigned [st])) 0 witnessA id).map
  (·.2.map (·.2.1))) == some [10]
#guard treeLeaves tree == [(0, .written 10 (salt 0)), (1, .written 20 (salt 1))]
#guard !witnessA.seeds.contains (salt 1)

end CrossForkExample

end TwinPeaks.Impl
