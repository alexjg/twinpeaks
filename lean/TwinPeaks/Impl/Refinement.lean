/-
  =============================================================================
  Twin Peaks — Refinement Proof (`Impl` satisfies `Spec`)
  =============================================================================

  This module bridges the concrete Twin Peaks construction (`TwinPeaks/Impl/*`)
  to the proof-free abstract specification (`TwinPeaks/Spec.lean`):

    1. `twinPeaks_causalSpec : Spec.CausalSpec`
       Discharges the protocol-level DAG invariants (fork prefix, fragment
       own-leaf convexity, and writer-step preservation).

    2. `twinPeaksScheme : Spec.AuthScheme Domain Digest PubKey PrivKey SeqId`
       Packages Twin Peaks (`PeakProof`, `WriterState`, `SeqHistory`,
       `verifyProofDetail`, `writerPushLeaf`, `sliceProof`, `mkFullPeakProof`,
       `admitStepModel`, and symbolic GGM `SymSeed`/`DerivableFrom`) as an
       instance of the abstract `Spec.AuthScheme` interface.

    3. `twinPeaks_satisfies_spec : Spec.SatisfiesSpec twinPeaksScheme honestLog`
       Proves all 7 security and correctness requirements in `Spec.SatisfiesSpec`
       with zero `sorry`s and zero custom axioms.
-/
import TwinPeaks.Spec
import TwinPeaks.Impl.Protocol

namespace TwinPeaks.Impl

open TwinPeaks

/-! ### 1. Causal Specification Discharge -/

/-- Twin Peaks author sequences satisfy `Spec.CausalSpec`. -/
theorem twinPeaks_causalSpec : Spec.CausalSpec where
  fork_prefix := @s2_anc_closed_prefix
  fragment_own_convex := @s2_fragment_own_leaves_convex
  append_preserves_valid := by
    intro _ _ _ _ hc _ _ hv adopted c hcAuth hprev hadAuth hadAnc hadFresh hdist _ _
    exact appendWriterStep_preserves_valid hc hv adopted c hcAuth hprev hadAuth hadAnc hadFresh hdist


/-! ### 2. Helper Lemmas Connecting `parseRuns` to Symbolic Confidentiality & Reunification -/

private theorem validTiling_mem_aligned {pos rem : Nat} {bs : List Peak}
    (ht : ValidTiling pos rem bs) {b : Peak} (hb : b ∈ bs) : b.Aligned := by
  induction ht with
  | nil _ => cases hb
  | cons _ _ hal _ _ ih =>
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact hal
    · exact ih hrest

private theorem unitBlocks_length_eq {α : Type} (pos : Nat) (xs : List α) :
    (unitBlocks pos xs).length = xs.length := by
  induction xs generalizing pos with
  | nil => rfl
  | cons _ rest ih => simp [unitBlocks, ih (pos + 1)]

private theorem unitBlocks_getElem_eq {α : Type} (pos : Nat) (xs : List α)
    (k : Nat) (hk : k < xs.length) :
    (unitBlocks pos xs)[k]'(by rw [unitBlocks_length_eq]; exact hk) =
      (⟨0, pos + k⟩, xs[k]) := by
  induction xs generalizing pos k with
  | nil => cases hk
  | cons x rest ih =>
    cases k with
    | zero => simp [unitBlocks]
    | succ k' =>
      simp only [unitBlocks, List.getElem_cons_succ]
      have h := ih (pos + 1) k' (Nat.lt_of_succ_lt_succ hk)
      rw [h]
      exact Prod.ext (congrArg (Peak.mk 0) (by omega)) rfl

/-- If `parseRuns` consumes a non-empty `entries` list completely (`remEntries = []`),
    then `parsed.revealed` is non-empty. -/
private theorem parseRuns_revealed_nonempty
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve height start wideRoot pos runs seeds hashes entries = some parsed)
    (hne : entries ≠ [])
    (hempty : parsed.remEntries = []) :
    parsed.revealed ≠ [] := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with h; subst h
    exact absurd hempty hne
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp
      · cases hp
      · cases hrec : parseRuns ops resolve height start wideRoot (pos + c)
            rest seeds (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec] at hp
          injection hp with h; subst h
          exact ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec hne hempty
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bs_rem =>
        simp only [hobs] at hp
        rcases bs_rem with ⟨bSeeds, remSeeds⟩
        split at hp
        · cases hp
        · next hlen_ok =>
          cases hrec : parseRuns ops resolve height start wideRoot (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with h; subst h
            by_cases hc0 : c = 0
            · subst hc0
              have hdrop : entries.drop 0 = entries := List.drop_zero
              rw [hdrop] at hrec
              have htail_ne := ih (pos + 0) remSeeds hashes entries tail hrec hne hempty
              intro heq
              simp only [List.append_eq_nil_iff] at heq
              exact htail_ne heq.2
            · have hle : c ≤ entries.length := Nat.not_lt.mp hlen_ok
              have hblen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight height start wideRoot
                (cover pos c) seeds bSeeds remSeeds hobs
              have hsalts_len : (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)).length = c :=
                expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                  (cover_validTiling pos c) hblen
              have htake_len : (entries.take c).length = c := by simp [List.length_take, Nat.min_eq_left hle]
              have hzip_len : ((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))).length = c := by
                rw [List.length_zip, htake_len, hsalts_len, Nat.min_self]
              intro heq
              simp only [List.append_eq_nil_iff] at heq
              have hlen0 : ((unitBlocks pos ((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).map
                  (fun x => (x.1.p, x.2.1, x.2.2))).length = 0 := by
                rw [heq.1]; rfl
              rw [List.length_map, unitBlocks_length_eq, hzip_len] at hlen0
              exact hc0 hlen0

/-- When `parseRuns` runs with `wideRoot = some sRoot`, every revealed `(idx, ref, salt)` has
    `salt = deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot 0 idx`. -/
private theorem parseRuns_wideRoot_exact_salt
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (height start : Nat) (hstart : 2 ^ height ∣ start) (sRoot : Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hlo : start ≤ pos)
    (hhi : pos + runs.foldr (fun rc acc => rc.2 + acc) 0 ≤ start + 2 ^ height)
    (hp : parseRuns ops resolve height start (some sRoot) pos runs seeds hashes entries = some parsed) :
    ∀ idx ref salt, (idx, ref, salt) ∈ parsed.revealed →
      salt = deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot 0 idx := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with h; subst h
    intro _ _ _ hm; cases hm
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    dsimp [List.foldr] at hhi
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp
      · cases hp
      · cases hrec : parseRuns ops resolve height start (some sRoot) (pos + c)
            rest seeds (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec] at hp
          injection hp with h; subst h
          exact ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail
            (by omega) (by omega) hrec
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start (some sRoot) (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bs_rem =>
        simp only [hobs] at hp
        rcases bs_rem with ⟨bSeeds, remSeeds⟩
        split at hp
        · cases hp
        · next hlen_ok =>
          cases hrec : parseRuns ops resolve height start (some sRoot) (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with h; subst h
            intro idx ref salt hmem
            rw [List.mem_append] at hmem
            rcases hmem with hcur | htail
            · rw [List.mem_map] at hcur
              rcases hcur with ⟨⟨blk, ref', salt'⟩, hmem_ub, heq⟩
              injection heq with hidx hpair
              injection hpair with href hsalt
              subst hidx; subst href; subst hsalt
              have hobs_eq : bSeeds = (cover pos c).map (fun b =>
                  deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot b.h b.p) := by
                dsimp [obtainBlockSeeds] at hobs
                injection hobs with hpair; exact (Prod.mk.inj hpair).1.symm
              have hblen : bSeeds.length = (cover pos c).length := by rw [hobs_eq, List.length_map]
              have hlen_c : c ≤ entries.length := Nat.not_lt.mp hlen_ok
              have hsalts_len : (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)).length = c :=
                expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                  (cover_validTiling pos c) hblen
              have htake_len : (entries.take c).length = c := by simp [List.length_take, Nat.min_eq_left hlen_c]
              have hzip_len : ((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))).length = c := by
                rw [List.length_zip, htake_len, hsalts_len, Nat.min_self]
              rcases List.getElem_of_mem hmem_ub with ⟨k, hk, hk_eq⟩
              have hk_lt : k < c := by rw [unitBlocks_length_eq, hzip_len] at hk; exact hk
              rw [unitBlocks_getElem_eq pos _ k (by rw [hzip_len]; exact hk_lt)] at hk_eq
              have hblk_eq : blk = ⟨0, pos + k⟩ := (Prod.mk.inj hk_eq).1.symm
              subst hblk_eq
              have hpair_eq := (Prod.mk.inj hk_eq).2
              rw [List.getElem_zip] at hpair_eq
              have hsalt_eq : salt' = (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))[k]'(by
                  rw [hsalts_len]; exact hk_lt) := (Prod.mk.inj hpair_eq).2.symm
              rw [hsalt_eq]
              rcases expandBlockSeeds_getElem ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                  (cover_validTiling pos c) hblen k hk_lt with ⟨b, sb, hmem_zip, hb_in, hget⟩
              rw [hget]
              rcases List.getElem_of_mem hmem_zip with ⟨bi, hbi, hbi_eq⟩
              have hbi_lt : bi < (cover pos c).length := by
                rw [List.length_zip, hblen, Nat.min_self] at hbi; exact hbi
              rw [List.getElem_zip] at hbi_eq
              have hb_eq : b = (cover pos c)[bi] := (Prod.mk.inj hbi_eq).1.symm
              have hsb_eq : sb = bSeeds[bi]'(by omega) := (Prod.mk.inj hbi_eq).2.symm
              subst hb_eq; subst hsb_eq
              have hsb_val : bSeeds[bi]'(by omega) =
                  deriveSubseed ops.ggmLeft ops.ggmRight height start sRoot
                    (cover pos c)[bi].h (cover pos c)[bi].p := by
                simp [hobs_eq]
              rw [hsb_val]
              have hb_mem : (cover pos c)[bi] ∈ cover pos c := List.getElem_mem hbi_lt
              have hb_al : (cover pos c)[bi].Aligned := validTiling_mem_aligned (cover_validTiling pos c) hb_mem
              have hb_bnds := (cover_validTiling pos c).mem_bounds hb_mem
              have hsub_pk : Peak.SubsetOf (cover pos c)[bi] ⟨height, start⟩ := by
                dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hb_bnds ⊢; omega
              have hh_le : (cover pos c)[bi].h ≤ height :=
                Classical.byContradiction fun hgt => by
                  have hlt : height < (cover pos c)[bi].h := Nat.lt_of_not_le hgt
                  have hpow : 2 ^ height < 2 ^ (cover pos c)[bi].h := Nat.pow_lt_pow_right (by omega) hlt
                  dsimp [Peak.endExcl, Peak.size] at hb_bnds; omega
              have hleaf_sub : Peak.SubsetOf ⟨0, pos + k⟩ (cover pos c)[bi] := by
                dsimp [Peak.SubsetOf, Peak.ContainsIndex, Peak.endExcl, Peak.size] at hb_in ⊢; omega
              exact deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨height, start⟩ (cover pos c)[bi]
                ⟨0, pos + k⟩ sRoot hstart hb_al (Nat.zero_le _) hh_le hleaf_sub hsub_pk
            · exact ih (pos + c) remSeeds hashes (entries.drop c) tail (by omega) (by omega) hrec
                idx ref salt htail

/-- Each block `(bs[bi], bSeeds[bi])` contributes its exact leaf salts to `expandBlockSeeds`. -/
private theorem expandBlockSeeds_block_leaf_salt
    {Seed : Type} (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (bs : List Peak) (bSeeds : List Seed) (hlen : bSeeds.length = bs.length)
    (pos total : Nat) (hvt : ValidTiling pos total bs)
    (bi : Nat) (hbi : bi < bs.length)
    (j : Nat) (hj : bs[bi].ContainsIndex j) :
    ∃ (off : Nat) (hoff : off < total),
      pos + off = j ∧
      (expandBlockSeeds ggmLeft ggmRight (bs.zip bSeeds))[off]'(by
        rw [expandBlockSeeds_length ggmLeft ggmRight pos total bs bSeeds hvt hlen]; exact hoff) =
        deriveSubseed ggmLeft ggmRight bs[bi].h bs[bi].p (bSeeds[bi]'(by omega)) 0 j := by
  induction hvt generalizing bSeeds bi with
  | nil _ => cases hbi
  | @cons p r b rest hbp hal hsz hvt_rest ih =>
    cases bSeeds with
    | nil => simp at hlen
    | cons s srest =>
      have hlen' : srest.length = rest.length := Nat.succ.inj hlen
      cases bi with
      | zero =>
        dsimp only [List.getElem_cons_zero] at hj ⊢
        dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size] at hj
        let off := j - b.p
        have hoff_lt : off < 2 ^ b.h := by omega
        have hoff_r : off < r := by dsimp [Peak.size] at hsz; omega
        have hst_len : (streamBlockSalts ggmLeft ggmRight b.h b.p s).length = 2 ^ b.h :=
          streamBlockSalts_length ggmLeft ggmRight b.h b.p s
        refine ⟨off, hoff_r, by omega, ?_⟩
        simp only [List.zip_cons_cons, expandBlockSeeds]
        rw [List.getElem_append_left (by rw [hst_len]; exact hoff_lt)]
        have hget := streamBlockSalts_getElem ggmLeft ggmRight b.h b.p s off hoff_lt
        have heq_j : b.p + off = j := by omega
        rw [heq_j] at hget
        exact hget
      | succ bi' =>
        dsimp only [List.getElem_cons_succ] at hj ⊢
        have hbi' : bi' < rest.length := Nat.lt_of_succ_lt_succ hbi
        rcases ih srest hlen' bi' hbi' hj with ⟨off', hoff', hpos_eq, hsalt_eq⟩
        have hst_len : (streamBlockSalts ggmLeft ggmRight b.h b.p s).length = b.size :=
          streamBlockSalts_length ggmLeft ggmRight b.h b.p s
        refine ⟨b.size + off', by omega, by omega, ?_⟩
        simp only [List.zip_cons_cons, expandBlockSeeds]
        rw [List.getElem_append_right (by rw [hst_len]; omega)]
        simp only [hst_len, Nat.add_sub_cancel_left]
        exact hsalt_eq

/-- When `parseRuns` runs with `wideRoot = none` and consumes all `seeds` (`parsed.remSeeds = []`),
    there exists a list `revBlocks` of aligned sub-blocks of `⟨height, start⟩` of the same length
    as `seeds`, such that for every `i < seeds.length` and every index `j ∈ revBlocks[i]`,
    `j` appears in `parsed.revealed` with salt `deriveSubseed ... revBlocks[i].h revBlocks[i].p seeds[i] 0 j`. -/
private theorem parseRuns_sliced_blocks_spec
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (height start : Nat)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hlo : start ≤ pos)
    (hhi : pos + runs.foldr (fun rc acc => rc.2 + acc) 0 ≤ start + 2 ^ height)
    (hp : parseRuns ops resolve height start none pos runs seeds hashes entries = some parsed)
    (hremS : parsed.remSeeds = []) :
    ∃ (revBlocks : List Peak) (hlen_rb : revBlocks.length = seeds.length),
      (∀ b ∈ revBlocks, b.Aligned ∧ Peak.SubsetOf b ⟨height, start⟩) ∧
      ∀ (i : Nat) (hi : i < seeds.length) (j : Nat),
        (revBlocks[i]'(by omega)).ContainsIndex j →
        ∃ ref, (j, ref, deriveSubseed ops.ggmLeft ops.ggmRight
          (revBlocks[i]'(by omega)).h (revBlocks[i]'(by omega)).p seeds[i] 0 j) ∈ parsed.revealed := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with h; subst h
    have hs_nil : seeds = [] := hremS
    subst hs_nil
    exact ⟨[], rfl, (by intro _ hm; cases hm), (by intro _ hi _ _; cases hi)⟩
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    dsimp [List.foldr] at hhi
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp
      · cases hp
      · cases hrec : parseRuns ops resolve height start none (pos + c)
            rest seeds (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec] at hp
          injection hp with h; subst h
          exact ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail
            (by omega) (by omega) hrec hremS
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start none (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bs_rem =>
        simp only [hobs] at hp
        rcases bs_rem with ⟨bSeeds, remSeeds⟩
        split at hp
        · cases hp
        · next hlen_ok =>
          cases hrec : parseRuns ops resolve height start none (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with h; subst h
            dsimp [obtainBlockSeeds] at hobs
            split at hobs
            · cases hobs
            · next hseeds_ok =>
              injection hobs with hpair
              rcases Prod.mk.inj hpair with ⟨hbS_eq, hrem_eq⟩
              subst hbS_eq; subst hrem_eq
              have hcov_le : (cover pos c).length ≤ seeds.length := Nat.not_lt.mp hseeds_ok
              rcases ih (pos + c) (seeds.drop (cover pos c).length) hashes (entries.drop c) tail
                  (by omega) (by omega) hrec hremS with
                ⟨tailBlocks, htail_len, htail_valid, htail_spec⟩
              have htot_len : (cover pos c ++ tailBlocks).length = seeds.length := by
                rw [List.length_append, htail_len, List.length_drop]; omega
              refine ⟨cover pos c ++ tailBlocks, htot_len, ?_, ?_⟩
              · intro b hb
                rw [List.mem_append] at hb
                rcases hb with hcur | htl
                · refine ⟨validTiling_mem_aligned (cover_validTiling pos c) hcur, ?_⟩
                  have hbnds := (cover_validTiling pos c).mem_bounds hcur
                  dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbnds ⊢; omega
                · exact htail_valid b htl
              · intro i hi j hj
                have hblen : (seeds.take (cover pos c).length).length = (cover pos c).length := by
                  simp [List.length_take, Nat.min_eq_left hcov_le]
                by_cases hlt : i < (cover pos c).length
                · have hblk_eq : (cover pos c ++ tailBlocks)[i]'(by omega) = (cover pos c)[i] :=
                    List.getElem_append_left hlt
                  rw [hblk_eq] at hj ⊢
                  rcases expandBlockSeeds_block_leaf_salt ops.ggmLeft ops.ggmRight
                      (cover pos c) (seeds.take (cover pos c).length) hblen
                      pos c (cover_validTiling pos c) i hlt j hj with
                    ⟨off, hoff, hpos_eq, hsalt_eq⟩
                  have hsalts_len : (expandBlockSeeds ops.ggmLeft ops.ggmRight
                      ((cover pos c).zip (seeds.take (cover pos c).length))).length = c :=
                    expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) _
                      (cover_validTiling pos c) hblen
                  have hle_e : c ≤ entries.length := Nat.not_lt.mp hlen_ok
                  have htake_len : (entries.take c).length = c := by
                    simp [List.length_take, Nat.min_eq_left hle_e]
                  have hzip_len : ((entries.take c).zip
                      (expandBlockSeeds ops.ggmLeft ops.ggmRight
                        ((cover pos c).zip (seeds.take (cover pos c).length)))).length = c := by
                    rw [List.length_zip, htake_len, hsalts_len, Nat.min_self]
                  let ref := (entries.take c)[off]'(by omega)
                  refine ⟨ref, List.mem_append_left _ ?_⟩
                  rw [List.mem_map]
                  refine ⟨(⟨0, pos + off⟩, ref, (expandBlockSeeds ops.ggmLeft ops.ggmRight
                      ((cover pos c).zip (seeds.take (cover pos c).length)))[off]'(by omega)), ?_, ?_⟩
                  · have hub_lt : off < (unitBlocks pos ((entries.take c).zip
                        (expandBlockSeeds ops.ggmLeft ops.ggmRight
                          ((cover pos c).zip (seeds.take (cover pos c).length))))).length := by
                      rw [unitBlocks_length_eq, hzip_len]; exact hoff
                    have hmem_ub := List.getElem_mem hub_lt
                    rw [unitBlocks_getElem_eq pos _ off (by rw [hzip_len]; exact hoff), List.getElem_zip] at hmem_ub
                    exact hmem_ub
                  · exact Prod.ext hpos_eq (Prod.ext rfl (by rw [hsalt_eq]; simp only [List.getElem_take]))
                · have hge : (cover pos c).length ≤ i := Nat.not_lt.mp hlt
                  have hi' : i - (cover pos c).length < (seeds.drop (cover pos c).length).length := by
                    rw [List.length_drop]; omega
                  have hblk_eq : (cover pos c ++ tailBlocks)[i]'(by omega) =
                      tailBlocks[i - (cover pos c).length]'(by omega) := List.getElem_append_right hge
                  rw [hblk_eq] at hj ⊢
                  rcases htail_spec (i - (cover pos c).length) hi' j hj with ⟨ref, hmem_t⟩
                  have hseed_eq : (seeds.drop (cover pos c).length)[i - (cover pos c).length]'hi' = seeds[i] := by
                    rw [List.getElem_drop]; congr 1; omega
                  rw [hseed_eq] at hmem_t
                  exact ⟨ref, List.mem_append_right _ hmem_t⟩

/-- Re-indexing `entries` via `g : R₁ → R₂` preserves `parseRuns` blocks and remaining counts. -/
private theorem parseRuns_map_entries
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig R₁ R₂ : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (g : R₁ → R₂) (resolve : R₂ → Digest)
    (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List R₁)
    (parsed : ParseResult Hash R₁ Seed)
    (hp : parseRuns ops (fun r => resolve (g r)) height start wideRoot pos runs seeds hashes entries = some parsed) :
    ∃ parsed',
      parseRuns ops resolve height start wideRoot pos runs seeds hashes (entries.map g) = some parsed' ∧
      parsed'.blocks = parsed.blocks ∧
      parsed'.remSeeds = parsed.remSeeds ∧
      parsed'.remHashes = parsed.remHashes ∧
      parsed'.remEntries = parsed.remEntries.map g := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp ⊢
    injection hp with h; subst h
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp ⊢
      split at hp
      · cases hp
      · next hlen =>
        simp only [hlen, ↓reduceIte]
        cases hrec : parseRuns ops (fun r => resolve (g r)) height start wideRoot (pos + c)
            rest seeds (hashes.drop (cover pos c).length) entries with
        | none => simp [hrec] at hp
        | some tail =>
          simp only [hrec] at hp
          injection hp with h; subst h
          rcases ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec with
            ⟨tail', ht', hb', hs', hh', he'⟩
          rw [ht']
          exact ⟨_, rfl, by simp [hb'], hs', hh', he'⟩
    | false =>
      dsimp [parseRuns] at hp ⊢
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bs_rem =>
        simp only [hobs] at hp ⊢
        rcases bs_rem with ⟨bSeeds, remSeeds⟩
        split at hp
        · cases hp
        · next hlen =>
          have hlen_m : ¬ (entries.map g).length < c := by simpa [List.length_map] using hlen
          simp only [hlen_m, ↓reduceIte]
          have hdrop : (entries.map g).drop c = (entries.drop c).map g := (List.map_drop ..).symm
          rw [hdrop]
          cases hrec : parseRuns ops (fun r => resolve (g r)) height start wideRoot (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with h; subst h
            rcases ih (pos + c) remSeeds hashes (entries.drop c) tail hrec with
              ⟨tail', ht', hb', hs', hh', he'⟩
            rw [ht']
            have htake : (entries.map g).take c = (entries.take c).map g := (List.map_take ..).symm
            have hzip_map :
                (((entries.map g).take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))).map
                  (fun rs => ops.hashLeaf (resolve rs.1) rs.2) =
                ((entries.take c).zip (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))).map
                  (fun rs => ops.hashLeaf (resolve (g rs.1)) rs.2) := by
              rw [htake]
              generalize entries.take c = es
              generalize expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds) = ss
              induction es generalizing ss with
              | nil => cases ss <;> rfl
              | cons e es' ih_e =>
                cases ss with
                | nil => rfl
                | cons s ss' => simp [ih_e ss']
            exact ⟨_, rfl, by simp [hb', hzip_map], hs', hh', he'⟩

/-- Re-indexing `entries` of a `PeakProof` via `g : R₁ → R₂` preserves `verifyProof`. -/
private theorem verifyProof_map_entries
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig R₁ R₂ : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash R₁ Sig)
    (g : R₁ → R₂) (resolve : R₂ → Digest)
    (hv : verifyProof ops domain proof (fun r => resolve (g r)) = true) :
    verifyProof ops domain { proof with entries := proof.entries.map g } resolve = true := by
  unfold verifyProof at hv ⊢
  cases hdet : verifyProofDetail ops domain proof (fun r => resolve (g r)) with
  | none => simp [hdet] at hv
  | some rr =>
    have hsome : (verifyProofDetail ops domain { proof with entries := proof.entries.map g } resolve).isSome = true := by
      unfold verifyProofDetail at hdet ⊢
      have hhdr_eq : headerChecksOk ops { proof with entries := proof.entries.map g } =
          headerChecksOk ops proof := by
        unfold headerChecksOk; simp
      rw [hhdr_eq]
      split at hdet; · cases hdet
      next hok =>
        rw [ite_eq_right_iff.mpr (fun h => absurd h hok)]
        dsimp only at hdet ⊢
        split at hdet; · cases hdet
        next wideRoot initSeeds hopt =>
          rw [hopt]
          dsimp only
          cases hp : parseRuns ops (fun r => resolve (g r)) proof.height proof.start wideRoot proof.start
              (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries with
          | none => rw [hp] at hdet; cases hdet
          | some parsed =>
            rw [hp] at hdet
            rcases parseRuns_map_entries ops g resolve proof.height proof.start wideRoot proof.start
                (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries parsed hp with
              ⟨parsed', hp', hb', hs', hh', he'⟩
            rw [hp']
            dsimp only at hdet ⊢
            have hrem_eq : (!parsed'.remSeeds.isEmpty || !parsed'.remHashes.isEmpty || !parsed'.remEntries.isEmpty) =
                (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) := by
              rw [hs', hh', he', List.isEmpty_map]
            rw [hrem_eq]
            split at hdet; · cases hdet
            next hrem =>
              rw [ite_eq_right_iff.mpr (fun h => absurd h hrem), hb']
              cases hfb : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
              | nil => rw [hfb] at hdet; cases hdet
              | cons top rest =>
                cases rest with
                | cons _ _ => rw [hfb] at hdet; cases hdet
                | nil =>
                  rcases top with ⟨topH, root⟩
                  rw [hfb] at hdet
                  dsimp only at hdet ⊢
                  split at hdet
                  · next hc => rw [ite_eq_left_iff.mpr (fun h => absurd hc h)]; rfl
                  · cases hdet
    cases hdet' : verifyProofDetail ops domain { proof with entries := proof.entries.map g } resolve with
    | none => simp [hdet'] at hsome
    | some _ => rfl

/-- Symbolic GGM uniqueness: if two `SymSeed`s `s₁` and `s₂` both descend over the same
    block height `b.h` to the exact same leaf salt at `j`, then `s₁ = s₂`. -/
private theorem symSeed_eq_of_same_leaf_salt
    (b : Peak) (hal : b.Aligned) (s₁ s₂ : SymSeed) (j : Nat) (hj : b.ContainsIndex j)
    (heq : deriveSubseed SymSeed.left SymSeed.right b.h b.p s₁ 0 j =
           deriveSubseed SymSeed.left SymSeed.right b.h b.p s₂ 0 j) :
    s₁ = s₂ := by
  rcases b with ⟨bh, bp⟩
  by_cases hb0 : bh = 0
  · subst hb0
    have h0 : ∀ x : SymSeed, deriveSubseed SymSeed.left SymSeed.right 0 bp x 0 j = x := by
      intro x; rw [deriveSubseed.eq_def]; simp only [Nat.le_refl, ↓reduceIte]
    dsimp only at heq
    rw [h0 s₁, h0 s₂] at heq
    exact heq
  · have hpos : 0 < bh := Nat.pos_of_ne_zero hb0
    let leaf : Peak := ⟨0, j⟩
    have hleaf_al : leaf.Aligned := ⟨j, by simp [leaf, Peak.size]⟩
    have hsub : Peak.SubsetOf leaf ⟨bh, bp⟩ := by
      dsimp [leaf, Peak.SubsetOf, Peak.ContainsIndex, Peak.endExcl, Peak.size] at hj ⊢; omega
    have hd1 := deriveSubseed_sym_depth_outer ⟨bh, bp⟩ leaf s₁ hal hleaf_al hpos hsub
    have hd2 := deriveSubseed_sym_depth_outer ⟨bh, bp⟩ leaf s₂ hal hleaf_al hpos hsub
    have hdepth_eq : s₁.depth = s₂.depth := by
      have h1 : (deriveSubseed SymSeed.left SymSeed.right bh bp s₁ 0 j).depth = s₁.depth + bh := by
        simpa [leaf] using hd1.1
      have h2 : (deriveSubseed SymSeed.left SymSeed.right bh bp s₂ 0 j).depth = s₂.depth + bh := by
        simpa [leaf] using hd2.1
      dsimp only at heq
      rw [heq] at h1; omega
    have hdesc1 : IsSeedDescendant s₁ (deriveSubseed SymSeed.left SymSeed.right bh bp s₁ 0 j) :=
      deriveSubseed_isDescendant bh bp s₁ 0 j
    have hdesc2 : IsSeedDescendant s₂ (deriveSubseed SymSeed.left SymSeed.right bh bp s₁ 0 j) := by
      dsimp only at heq
      rw [heq]; exact deriveSubseed_isDescendant bh bp s₂ 0 j
    exact IsSeedDescendant.eq_of_common_target hdesc1 hdesc2 hdepth_eq


/-! ### 3. Concrete Twin Peaks Instance of `Spec.AuthScheme` -/

/-- Side input required when admitting one incoming loose step into Twin Peaks'
    per-sequence `SeqHistory` tracker (§7.1). -/
structure TwinPeaksAdmitInput (Digest Hash Seed Sig : Type) where
  adopted : List Digest
  extra   : List (Seed × Sig)
  ownRoot : Hash

/-- Convert a Twin Peaks `SignedPeak` into a scheme-agnostic `Spec.HonestBatch`. -/
def signedPeakToHonestBatch {Domain Digest SeqId PubKey : Type}
    (sm : SignedPeak Domain Digest SymSeed SeqId PubKey) :
    Spec.HonestBatch Domain Digest PubKey SeqId SymSeed where
  domain   := sm.domain
  author   := sm.author
  seqId    := sm.seqId
  start    := sm.start
  size     := 2 ^ sm.height
  digestAt := sm.digests
  secretAt := fun idx => deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot 0 idx

/-- Keyless Twin Peaks reunification of a non-redacted (`wideSeeds = true`) proof
    with the full ordered list of `2^height` digests for its peak. -/
def twinPeaksReunite {PubKey SeqId Seed Hash Digest DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (digests : List Digest) : Option (PeakProof PubKey SeqId Seed Hash Digest Sig) :=
  if proof.wideSeeds && (digests.length == 2 ^ proof.height) then
    match proof.seeds with
    | [sRoot] =>
      some (mkFullPeakProof proof.author proof.seqId proof.height proof.start
        sRoot digests proof.signature)
    | _ => none
  else
    none

/-- Package the Twin Peaks construction as an instance of the abstract
    `Spec.AuthScheme` interface (using the symbolic GGM secret model `SymSeed`
    for redaction confidentiality). -/
def twinPeaksScheme {Domain Digest Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq Digest] [DecidableEq Hash]
    (ops : CryptoOps Domain Digest Hash SymSeed SeqId PubKey PrivKey Sig) :
    Spec.AuthScheme Domain Digest PubKey PrivKey SeqId where
  Proof R          := PeakProof PubKey SeqId SymSeed Hash R Sig
  Writer           := WriterState Hash SymSeed
  writerCount w    := w.n
  WriterValid w    := w.stack.reverse.map Prod.fst = peaks w.n
  Tracker          := SeqHistory Digest Hash SymSeed Sig
  trackerCount t   := t.n
  TrackerValid d a s t := SeqHistoryInv ops d a s t
  AdmitInput       := TwinPeaksAdmitInput Digest Hash SymSeed Sig
  IsStepProof p    := IsLooseForm p
  Secret           := SymSeed
  CanDerive        := DerivableFrom
  proofAuthor p    := p.author
  proofSeqId p     := p.seqId
  proofRange p     := (p.start, 2 ^ p.height)
  isRedacted p     := !p.wideSeeds
  exposedSecrets p := p.seeds
  verify d p r     :=
    (verifyProofDetail ops d p r).map fun (_, rev) => rev.map fun (pos, ref, _) => (pos, ref)
  append d sk sid w c :=
    let (w', ownPeak, ownRoot, sibs) := writerPushLeaf ops w c
    (w', mkLoosePeakProof ops d sk sid w.kRoot ownPeak ownRoot sibs c)
  slice p r keep redact :=
    (sliceProof ops p r keep redact).map Prod.fst
  reunite p digests :=
    twinPeaksReunite p digests
  admitStep d author seqId tracker k c input stepProof causalOk :=
    match admitStepModel ops d author seqId tracker k c input.adopted input.extra
            stepProof input.ownRoot causalOk with
    | .advanced next => .advanced next
    | .fallback out fb => .fallback out fb


/-! ### 4. Main Refinement Theorem: Twin Peaks Satisfies `Spec.SatisfiesSpec` -/

/-- **End-to-End Refinement Theorem:**
    Under standard cryptographic soundness (`LawfulCrypto`, `SoundCrypto`) and the
    symbolic GGM salt model (`ggmLeft = SymSeed.left`, `ggmRight = SymSeed.right`),
    `twinPeaksScheme` satisfies every requirement in `Spec.SatisfiesSpec`. -/
theorem twinPeaks_satisfies_spec {Domain Digest Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq Digest] [DecidableEq Hash]
    (ops : CryptoOps Domain Digest Hash SymSeed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedPool : List (SignedPeak Domain Digest SymSeed SeqId PubKey))
    (hsound : SoundCrypto ops signedPool) :
    Spec.SatisfiesSpec (twinPeaksScheme ops) (signedPool.map signedPeakToHonestBatch) where

  unforgeable_and_domain_separated := by
    intro R domain proof resolve revealed hv
    change PeakProof PubKey SeqId SymSeed Hash R Sig at proof
    dsimp [twinPeaksScheme] at hv
    cases hdet : verifyProofDetail ops domain proof resolve with
    | none => simp [hdet] at hv
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq] at hv
      subst hv
      rcases verifyProof_sound ops signedPool hsound domain proof resolve root rev hdet with
        ⟨sm, hsm_mem, hdom, hauth, hseq, hh, hst, hrev_spec⟩
      have hdet_copy := hdet
      unfold verifyProofDetail at hdet_copy
      split at hdet_copy; · cases hdet_copy
      next hnot_hdr =>
        have hhdr : headerChecksOk ops proof = true := by
          cases hb : headerChecksOk ops proof <;> simp [hb] at hnot_hdr <;> rfl
        rcases headerChecksOk_unpack ops proof hhdr with ⟨_, _, _, _, hsum⟩
        dsimp only at hdet_copy
        split at hdet_copy; · cases hdet_copy
        next wideRoot initSeeds hopt =>
          cases hp : parseRuns ops resolve proof.height proof.start wideRoot proof.start
              (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes proof.entries with
          | none => simp [hp] at hdet_copy
          | some parsed =>
            simp only [hp] at hdet_copy
            split at hdet_copy; · cases hdet_copy
            cases hst_f : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
            | nil => simp [hst_f] at hdet_copy
            | cons top rest =>
              cases rest with
              | cons _ _ => simp [hst_f] at hdet_copy
              | nil =>
                simp only [hst_f] at hdet_copy
                split at hdet_copy
                · injection hdet_copy with hpair
                  have hrev_eq : parsed.revealed = rev := (Prod.mk.inj hpair).2
                  have hvt := parseRuns_validTiling ops resolve proof.height proof.start wideRoot
                    proof.start (expandRuns proof.firstHidden proof.runLengths) initSeeds proof.hashes
                    proof.entries parsed hp
                  refine ⟨signedPeakToHonestBatch sm, List.mem_map_of_mem hsm_mem,
                    hdom, hauth, hseq, hst, by simp [signedPeakToHonestBatch, twinPeaksScheme, hh], ?_⟩
                  intro pos ref hmem
                  rw [List.mem_map] at hmem
                  rcases hmem with ⟨⟨pos', ref', salt⟩, hmem_rev, heq⟩
                  injection heq with hp_eq hr_eq
                  subst hp_eq; subst hr_eq
                  have hblk_mem : (⟨0, pos'⟩ : Peak) ∈ parsed.blocks.map Prod.fst :=
                    List.mem_map_of_mem (f := Prod.fst) (hvt.2 pos' ref' salt (hrev_eq ▸ hmem_rev))
                  have hbnds := hvt.1.mem_bounds hblk_mem
                  have hfold : (expandRuns proof.firstHidden proof.runLengths).foldr
                      (fun rc acc => rc.2 + acc) 0 = 2 ^ proof.height := by
                    rw [sumLengths_expandRuns, hsum]
                  rw [hfold] at hbnds
                  dsimp [Peak.endExcl, Peak.size] at hbnds
                  refine ⟨by simp [signedPeakToHonestBatch, hst]; omega,
                          by simp [signedPeakToHonestBatch, hst, hh]; omega,
                          (hrev_spec pos' ref' salt hmem_rev).1⟩
                · cases hdet_copy

  append_complete := by
    intro domain sk seqId w d hbound hvalid
    have h := writerPushLeaf_verifies ops hlawful domain sk seqId w d hbound hvalid
    dsimp only [twinPeaksScheme, Spec.AuthScheme.verifyOk] at h ⊢
    rcases h with ⟨hn, hst, hv⟩
    refine ⟨hn, hst, ?_⟩
    unfold verifyProof at hv
    cases hdet : verifyProofDetail ops domain
        (mkLoosePeakProof ops domain sk seqId w.kRoot
          (writerPushLeaf ops w d).2.1 (writerPushLeaf ops w d).2.2.1 (writerPushLeaf ops w d).2.2.2 d) id with
    | none => simp [hdet] at hv
    | some _ => rfl

  slice_complete := by
    intro R domain proof resolve revealed keep redact hv hne
    change PeakProof PubKey SeqId SymSeed Hash R Sig at proof
    dsimp [twinPeaksScheme] at hv ⊢
    cases hdet : verifyProofDetail ops domain proof resolve with
    | none => simp [hdet] at hv
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq] at hv
      subst hv
      have hmap_filter : ∀ (xs : List (Nat × R × SymSeed)),
          (xs.map (fun (pos, ref, _) => (pos, ref))).filter (fun pr => keep pr.1) =
          (xs.filter (fun tr => keep tr.1)).map (fun (pos, ref, _) => (pos, ref)) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons hd tl ih =>
          rcases hd with ⟨p, r, s⟩
          by_cases hk : keep p = true
          · simp [hk, ih]
          · have hk' : keep p = false := Bool.eq_false_iff.mpr hk
            simp [hk', ih]
      have hne_rev : (rev.filter (fun tr => keep tr.1)).isEmpty = false := by
        rw [hmap_filter rev] at hne
        cases hf : rev.filter (fun tr => keep tr.1) with
        | nil => simp [hf] at hne
        | cons _ _ => rfl
      rcases sliceProof_verifies ops domain proof resolve root rev hdet keep redact hne_rev with
        ⟨out, revBlocks, hs, hv_out⟩
      refine ⟨out, by simp [hs], ?_⟩
      simp only [hv_out, Option.map_some, Option.some.injEq]
      exact (hmap_filter rev).symm

  redact_locks_proof := by
    intro R proof out resolve keep hs
    change PeakProof PubKey SeqId SymSeed Hash R Sig at proof
    change PeakProof PubKey SeqId SymSeed Hash R Sig at out
    dsimp [twinPeaksScheme] at hs ⊢
    cases hsp : sliceProof ops proof resolve keep true with
    | none => simp [hsp] at hs
    | some p =>
      rcases p with ⟨out', revBlocks⟩
      simp only [hsp, Option.map_some] at hs
      injection hs with hout_eq
      subst hout_eq
      have hwf := sliceProof_redact_wideSeeds_false ops proof out' resolve keep revBlocks hsp
      simp [hwf]

  redaction_confidential := by
    intro R domain proof resolve revealed hv hred
    change PeakProof PubKey SeqId SymSeed Hash R Sig at proof
    dsimp [twinPeaksScheme] at hv hred ⊢
    have hwf : proof.wideSeeds = false := by
      cases hw : proof.wideSeeds with
      | false => rfl
      | true => simp [hw] at hred
    cases hdet : verifyProofDetail ops domain proof resolve with
    | none => simp [hdet] at hv
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq] at hv
      subst hv
      rcases verifyProof_sound ops signedPool hsound domain proof resolve root rev hdet with
        ⟨sm, hsm_mem, hdom, hauth, hseq, hh, hst, hrev_spec⟩
      have hdet_copy := hdet
      unfold verifyProofDetail at hdet_copy
      split at hdet_copy; · cases hdet_copy
      next hnot_hdr =>
        have hhdr : headerChecksOk ops proof = true := by
          cases hb : headerChecksOk ops proof <;> simp [hb] at hnot_hdr <;> rfl
        rcases headerChecksOk_unpack ops proof hhdr with ⟨_, _, hdvd, _, hsum⟩
        dsimp only at hdet_copy
        rw [ite_eq_right_iff.mpr (by intro h; rw [hwf] at h; cases h)] at hdet_copy
        dsimp only at hdet_copy
        cases hp : parseRuns ops resolve proof.height proof.start none proof.start
            (expandRuns proof.firstHidden proof.runLengths) proof.seeds proof.hashes proof.entries with
        | none => rw [hp] at hdet_copy; cases hdet_copy
        | some parsed =>
          rw [hp] at hdet_copy
          dsimp only at hdet_copy
          split at hdet_copy; · cases hdet_copy
          next hrem_ok =>
            have hremS : parsed.remSeeds = [] := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hrem_ok
              cases hs : parsed.remSeeds with
              | nil => rfl
              | cons _ _ => simp [hs] at hrem_ok
            cases hst_f : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
            | nil => rw [hst_f] at hdet_copy; cases hdet_copy
            | cons top rest =>
              cases rest with
              | cons _ _ => rw [hst_f] at hdet_copy; cases hdet_copy
              | nil =>
                rw [hst_f] at hdet_copy
                dsimp only at hdet_copy
                split at hdet_copy
                · injection hdet_copy with hpair
                  have hrev_eq : parsed.revealed = rev := (Prod.mk.inj hpair).2
                  have hfold : (expandRuns proof.firstHidden proof.runLengths).foldr
                      (fun rc acc => rc.2 + acc) 0 = 2 ^ proof.height := by
                    rw [sumLengths_expandRuns, hsum]
                  rcases parseRuns_sliced_blocks_spec ops resolve proof.height proof.start proof.start
                      (expandRuns proof.firstHidden proof.runLengths) proof.seeds proof.hashes
                      proof.entries parsed (Nat.le_refl _) (by omega) hp hremS with
                    ⟨revBlocks, hrb_len, hrb_valid, hrb_spec⟩
                  have hseeds_eq : proof.seeds = revBlocks.map (fun b =>
                      deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot b.h b.p) := by
                    refine List.ext_getElem (by rw [List.length_map, hrb_len]) ?_
                    intro i hi1 hi2
                    rw [List.getElem_map]
                    let b := revBlocks[i]'(by omega)
                    have hb_mem : b ∈ revBlocks := List.getElem_mem (by omega)
                    rcases hrb_valid b hb_mem with ⟨hb_al, hb_sub⟩
                    have hbp_in : b.ContainsIndex b.p := by
                      dsimp [Peak.ContainsIndex, Peak.endExcl]; have := b.size_pos; omega
                    rcases hrb_spec i hi1 b.p hbp_in with ⟨ref, hmem_p⟩
                    have hmem_r : (b.p, ref, deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p proof.seeds[i] 0 b.p) ∈ rev :=
                      hrev_eq ▸ hmem_p
                    have hsalt_honest := (hrev_spec b.p ref _ hmem_r).2
                    rw [hggmL, hggmR] at hsalt_honest
                    have hpk_al : (⟨sm.height, sm.start⟩ : Peak).Aligned := by rw [hh, hst]; exact hdvd
                    have hb_sub_sm : Peak.SubsetOf b ⟨sm.height, sm.start⟩ := by rw [hh, hst]; exact hb_sub
                    have hbh_le : b.h ≤ sm.height :=
                      Classical.byContradiction fun hgt => by
                        have hlt : sm.height < b.h := Nat.lt_of_not_le hgt
                        have hpow : 2 ^ sm.height < 2 ^ b.h := Nat.pow_lt_pow_right (by omega) hlt
                        dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hb_sub_sm; omega
                    have hleaf_sub : Peak.SubsetOf ⟨0, b.p⟩ b := by
                      dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]
                      have : 0 < 2 ^ b.h := Nat.two_pow_pos b.h
                      omega
                    have htrans := deriveSubseed_trans SymSeed.left SymSeed.right
                      ⟨sm.height, sm.start⟩ b ⟨0, b.p⟩ sm.sRoot hpk_al hb_al (Nat.zero_le _) hbh_le hleaf_sub hb_sub_sm
                    have heq_leaf : deriveSubseed SymSeed.left SymSeed.right b.h b.p proof.seeds[i] 0 b.p =
                        deriveSubseed SymSeed.left SymSeed.right b.h b.p
                          (deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot b.h b.p) 0 b.p := by
                      rw [htrans]; exact hsalt_honest
                    exact symSeed_eq_of_same_leaf_salt b hb_al proof.seeds[i]
                      (deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot b.h b.p)
                      b.p hbp_in heq_leaf
                  refine ⟨signedPeakToHonestBatch sm, List.mem_map_of_mem hsm_mem, hdom, hauth, hseq, ?_⟩
                  intro idx hlo_i hhi_i hnot_rev
                  dsimp [signedPeakToHonestBatch] at hlo_i hhi_i ⊢
                  rw [hseeds_eq]
                  have hpk_al : (⟨sm.height, sm.start⟩ : Peak).Aligned := by rw [hh, hst]; exact hdvd
                  have hrb_sm : ∀ b ∈ revBlocks, b.Aligned ∧ Peak.SubsetOf b ⟨sm.height, sm.start⟩ := by
                    rw [hh, hst]; exact hrb_valid
                  have hidx_in : (⟨sm.height, sm.start⟩ : Peak).ContainsIndex idx := by
                    dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size]; exact ⟨hlo_i, hhi_i⟩
                  have hidx_hid : ∀ b ∈ revBlocks, ¬ b.ContainsIndex idx := by
                    intro b hb_mem hbin
                    rcases List.getElem_of_mem hb_mem with ⟨i, hi_rb, rfl⟩
                    have hi_s : i < proof.seeds.length := by omega
                    rcases hrb_spec i hi_s idx hbin with ⟨ref, hmem_p⟩
                    have hmem_r := hrev_eq ▸ hmem_p
                    exact hnot_rev ref (List.mem_map_of_mem (f := fun (pos, r, _) => (pos, r)) hmem_r)
                  exact redacted_salt_not_derivable ⟨sm.height, sm.start⟩ hpk_al sm.sRoot
                    revBlocks hrb_sm idx hidx_in hidx_hid
                · cases hdet_copy

  reunite_complete := by
    intro R domain proof resolve revealed digests hv hnot_red hlen hmatch
    change PeakProof PubKey SeqId SymSeed Hash R Sig at proof
    dsimp [twinPeaksScheme] at hv hnot_red hlen hmatch ⊢
    have hwt : proof.wideSeeds = true := by
      cases hw : proof.wideSeeds with
      | true => rfl
      | false => simp [hw] at hnot_red
    cases hdet : verifyProofDetail ops domain proof resolve with
    | none => simp [hdet] at hv
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq] at hv
      subst hv
      have hdet_copy := hdet
      unfold verifyProofDetail at hdet_copy
      split at hdet_copy; · cases hdet_copy
      next hnot_hdr =>
        have hhdr : headerChecksOk ops proof = true := by
          cases hb : headerChecksOk ops proof <;> simp [hb] at hnot_hdr <;> rfl
        rcases headerChecksOk_unpack ops proof hhdr with ⟨hpub_ok, hh_lt, hdvd, hub, hsum⟩
        have hent_ne : proof.entries ≠ [] := by
          unfold headerChecksOk at hhdr
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhdr
          cases he : proof.entries with
          | nil => simp [he] at hhdr
          | cons _ _ => intro h; cases h
        dsimp only at hdet_copy
        split at hdet_copy; · cases hdet_copy
        next wideRoot initSeeds hopt =>
          cases hsd : proof.seeds with
          | nil => rw [hsd] at hopt; cases hopt
          | cons sRoot tail =>
            cases tail with
            | cons _ _ => rw [hsd] at hopt; cases hopt
            | nil =>
              rw [hsd] at hopt
              injection hopt with hopt_p
              rcases Prod.mk.inj hopt_p with ⟨hwr_eq, his_eq⟩
              subst hwr_eq; subst his_eq
              cases hp : parseRuns ops resolve proof.height proof.start (some sRoot) proof.start
                  (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes proof.entries with
              | none => simp [hp] at hdet_copy
              | some parsed =>
                simp only [hp] at hdet_copy
                split at hdet_copy; · cases hdet_copy
                next hrem_ok =>
                  have hremE : parsed.remEntries = [] := by
                    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hrem_ok
                    cases he : parsed.remEntries with
                    | nil => rfl
                    | cons _ _ => simp [he] at hrem_ok
                  cases hst_f : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
                  | nil => simp [hst_f] at hdet_copy
                  | cons top rest =>
                    cases rest with
                    | cons _ _ => simp [hst_f] at hdet_copy
                    | nil =>
                      simp only [hst_f] at hdet_copy
                      split at hdet_copy
                      · next hcond =>
                        have hrev_ne := parseRuns_revealed_nonempty ops resolve proof.height proof.start
                          (some sRoot) proof.start (expandRuns proof.firstHidden proof.runLengths)
                          [] proof.hashes proof.entries parsed hp hent_ne hremE
                        rcases List.exists_mem_of_ne_nil _ hrev_ne with ⟨⟨idx0, ref0, salt0⟩, hmem0⟩
                        have hfold : (expandRuns proof.firstHidden proof.runLengths).foldr
                            (fun rc acc => rc.2 + acc) 0 = 2 ^ proof.height := by
                          rw [sumLengths_expandRuns, hsum]
                        have hsalt_wide := parseRuns_wideRoot_exact_salt ops resolve proof.height
                          proof.start hdvd sRoot proof.start (expandRuns proof.firstHidden proof.runLengths)
                          [] proof.hashes proof.entries parsed (Nat.le_refl _) (by omega) hp
                          idx0 ref0 salt0 hmem0
                        have hvt0 := parseRuns_validTiling ops resolve proof.height proof.start (some sRoot)
                          proof.start (expandRuns proof.firstHidden proof.runLengths) [] proof.hashes
                          proof.entries parsed hp
                        have hbnds0 := hvt0.1.mem_bounds
                          (List.mem_map_of_mem (f := Prod.fst) (hvt0.2 idx0 ref0 salt0 hmem0))
                        rw [hfold] at hbnds0
                        dsimp [Peak.endExcl, Peak.size] at hbnds0
                        have hidx0_in : (⟨proof.height, proof.start⟩ : Peak).ContainsIndex idx0 := by
                          dsimp [Peak.ContainsIndex, Peak.endExcl, Peak.size]; omega
                        have hreun_eq : twinPeaksReunite proof digests =
                            some (mkFullPeakProof proof.author proof.seqId proof.height proof.start
                              sRoot digests proof.signature) := by
                          dsimp [twinPeaksReunite]
                          simp [hwt, hlen, hsd]
                        refine ⟨mkFullPeakProof proof.author proof.seqId proof.height proof.start
                          sRoot digests proof.signature, hreun_eq, ?_⟩
                        have hsig_ok : ops.verify proof.author
                            (ops.hashSign domain top.2 proof.seqId proof.height proof.start) proof.signature = true := by
                          simp only [Bool.and_eq_true] at hcond
                          exact hcond.2
                        rcases hsound.euf_cma proof.author _ proof.signature hsig_ok with
                          ⟨sm', hsm'_mem, hauth', hmsg'⟩
                        rcases hsound.sign_inj _ _ _ _ _ _ _ _ _ _ hmsg' with
                          ⟨hdom', hroot', hseq', hh', hst'⟩
                        have hdigs_sm' := hmatch (signedPeakToHonestBatch sm') (List.mem_map_of_mem hsm'_mem)
                          hdom'.symm hauth' hseq'.symm hst'.symm (by simp [signedPeakToHonestBatch, hh'])
                        have hsRoot_sm' : sRoot = sm'.sRoot := by
                          rcases validTiling_exists_eval ops.hashNode proof.height proof.start hdvd parsed.blocks
                              (by rw [← hfold]; exact hvt0.1) with ⟨r', hev, hfb⟩
                          rw [hst_f] at hfb
                          injection hfb with heq_top
                          have hr'_eq : top.2 = r' := (Prod.mk.inj heq_top).2
                          rw [← hr'_eq] at hev
                          have hleaf_eq := tilingEval_sound_against_tree
                            (fun ds : Digest × SymSeed => ops.hashLeaf ds.1 ds.2) ops.hashNode
                            hsound.node_inj
                            (buildTree (fun idx => (sm'.digests idx,
                              deriveSubseed ops.ggmLeft ops.ggmRight sm'.height sm'.start sm'.sRoot 0 idx))
                              sm'.height sm'.start)
                            (by rw [← hh', ← hst']; exact hev)
                            hroot'
                            idx0 (ops.hashLeaf (resolve ref0) salt0)
                            (hvt0.2 idx0 ref0 salt0 hmem0)
                          rcases hleaf_eq with ⟨⟨d', s'⟩, hmem_tl, hhash_eq⟩
                          have hleaf_f := buildTree_leaf_mem
                            (fun idx => (sm'.digests idx,
                              deriveSubseed ops.ggmLeft ops.ggmRight sm'.height sm'.start sm'.sRoot 0 idx))
                            sm'.height sm'.start idx0
                            (by rw [← hst']; exact hbnds0.2.1)
                            (by rw [← hst', ← hh']; omega)
                          have hpair_eq := treeLeaves_unique_idx _ hmem_tl hleaf_f
                          have hs'_eq : s' = deriveSubseed ops.ggmLeft ops.ggmRight sm'.height sm'.start sm'.sRoot 0 idx0 :=
                            (Prod.mk.inj hpair_eq).2
                          have hsalt_eq := (hsound.leaf_inj _ _ _ _ hhash_eq).2
                          have heq_salt0 : deriveSubseed SymSeed.left SymSeed.right proof.height proof.start sRoot 0 idx0 =
                              deriveSubseed SymSeed.left SymSeed.right proof.height proof.start sm'.sRoot 0 idx0 := by
                            rw [← hggmL, ← hggmR, ← hsalt_wide, hsalt_eq, hs'_eq, ← hh', ← hst']
                          exact symSeed_eq_of_same_leaf_salt ⟨proof.height, proof.start⟩ hdvd sRoot sm'.sRoot
                            idx0 hidx0_in heq_salt0
                        have hv_fin : verifyProof ops domain
                            (mkFullPeakProof (Hash := Hash) proof.author proof.seqId proof.height proof.start
                              sRoot (List.finRange digests.length) proof.signature)
                            (fun i => digests[i]) = true := by
                          apply mkFullPeakProof_verifies_of_sig ops domain proof.author hpub_ok
                            proof.seqId proof.height proof.start hh_lt hdvd hub sRoot digests hlen proof.signature
                          dsimp only
                          have htree_eq :
                              buildTree
                                (fun idx =>
                                  if h : idx - proof.start < digests.length then
                                    (digests[idx - proof.start],
                                      deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sRoot 0 idx)
                                  else
                                    (digests[0]'(by rw [hlen]; exact Nat.two_pow_pos proof.height), sRoot))
                                proof.height proof.start =
                              buildTree
                                (fun idx => (sm'.digests idx,
                                  deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sRoot 0 idx))
                                proof.height proof.start := by
                            apply buildTree_congr_range
                            intro idx hlo_x hhi_x
                            have hlt_x : idx - proof.start < digests.length := by omega
                            simp only [hlt_x, ↓reduceDIte]
                            have hd_eq := hdigs_sm' (idx - proof.start) hlt_x
                            have hadd : sm'.start + (idx - proof.start) = idx := by rw [← hst']; omega
                            dsimp [signedPeakToHonestBatch] at hd_eq
                            rw [hadd] at hd_eq
                            exact Prod.ext hd_eq rfl
                          rw [htree_eq, hsRoot_sm', hh', hst']
                          have hroot_sig : ops.verify proof.author
                              (ops.hashSign domain
                                (treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
                                  (buildTree (fun idx => (sm'.digests idx,
                                    deriveSubseed ops.ggmLeft ops.ggmRight sm'.height sm'.start sm'.sRoot 0 idx))
                                    sm'.height sm'.start))
                                proof.seqId sm'.height sm'.start)
                              proof.signature = true := by
                            rw [← hroot', ← hh', ← hst']
                            exact hsig_ok
                          exact hroot_sig
                        have hdigs_map : (List.finRange digests.length).map (fun i => digests[i]) = digests := by
                          refine List.ext_getElem (by simp) ?_
                          intro i hi1 hi2
                          simp
                        have hv_id := verifyProof_map_entries ops domain
                          (mkFullPeakProof (Hash := Hash) proof.author proof.seqId proof.height proof.start
                            sRoot (List.finRange digests.length) proof.signature)
                          (fun i => digests[i]) id hv_fin
                        dsimp only [mkFullPeakProof] at hv_id
                        rw [hdigs_map] at hv_id
                        dsimp only [Spec.AuthScheme.verifyOk, twinPeaksScheme]
                        unfold verifyProof at hv_id
                        cases hdet_i : verifyProofDetail ops domain
                            (mkFullPeakProof (Hash := Hash) proof.author proof.seqId proof.height proof.start
                              sRoot digests proof.signature) id with
                        | none =>
                          dsimp only [mkFullPeakProof] at hdet_i
                          rw [hdet_i] at hv_id; cases hv_id
                        | some _ => rfl
                      · cases hdet_copy

  admit_nonblocking_and_safe := by
    intro R domain author seqId tracker k c input stepProof causalOk resolve hinv hstep hv_ok
    dsimp [twinPeaksScheme, Spec.AuthScheme.verifyOk] at hinv hstep hv_ok ⊢
    have hv : verifyProof ops domain stepProof resolve = true := by
      unfold verifyProof
      cases hdet : verifyProofDetail ops domain stepProof resolve with
      | none => simp [hdet] at hv_ok
      | some _ => rfl
    have hsound_adm := admitStepModel_sound ops domain author seqId tracker hinv k c
      input.adopted input.extra stepProof input.ownRoot causalOk hstep resolve hv
    cases hadm : admitStepModel ops domain author seqId tracker k c
        input.adopted input.extra stepProof input.ownRoot causalOk with
    | advanced next =>
      rw [hadm] at hsound_adm
      exact hsound_adm
    | fallback out fb =>
      rw [hadm] at hsound_adm
      rcases hsound_adm with ⟨hout, hwf, hvf⟩
      refine ⟨hout, by simp [hwf], ?_⟩
      unfold verifyProof at hvf
      cases hdet : verifyProofDetail ops domain fb resolve with
      | none => simp [hdet] at hvf
      | some _ => simp

end TwinPeaks.Impl
