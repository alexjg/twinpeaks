/-
  =============================================================================
  Twin Peaks — Refinement Proof (`Impl` satisfies `Spec`)
  =============================================================================

  This module connects the concrete Twin Peaks construction (`TwinPeaks/Impl/*`)
  to the proof-free problem specification (`TwinPeaks/Spec.lean`):

    1. **Commit-Graph Geometry** (`forkCutsChainCleanly_holds`):
       Any fork of a commit graph cuts a causal chain into a single prefix, and
       any storage fragment between two forks cuts it into a contiguous slice.

    2. **Commit-Level Slicing & Reunification** (`sliceByCommit`, `reuniteProofs`):
       Adapts Twin Peaks' run-interval proof slicer and full-peak builder to the
       index-free `Spec.Scheme` interface.

    3. **Refined Writer & Receiver States** (`ValidWriter`, `ValidTracker`):
       Uses Lean's dependent types to carry peak-stack and Merkle-root invariants
       internally so `Spec.lean` stays completely free of representation clutter.

    4. **Main Refinement Theorems**:
       • `twinPeaksScheme : Spec.Scheme Domain PubKey PrivKey Digest`
       • `twinPeaks_satisfies_spec : Spec.SatisfiesSpec (twinPeaksScheme ops) ...`
       • `satisfiesSpec_implies_forkRedactionSafe` & `twinPeaks_forkRedactionSafe`
-/
import TwinPeaks.Spec
import TwinPeaks.Impl.Protocol

namespace TwinPeaks.Impl

open TwinPeaks

/-! ## 1. Commit-Graph Causal Chain Geometry -/

/-- Any fork cuts a causal chain into a prefix (`take k`). -/
theorem fork_cuts_chain_at_prefix {Author Commit : Type}
    (G : Spec.CommitGraph Author Commit)
    (commits : List Commit) (inFork : Commit → Bool)
    (hchain : G.CausalChain commits) (hfork : G.IsFork inFork) :
    ∃ k, commits.filter inFork = commits.take k := by
  induction hchain with
  | nil => exact ⟨0, rfl⟩
  | @cons x xs hrel _ ih =>
    by_cases hx : inFork x = true
    · rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, by simp [hx, hk]⟩
    · have hxs_nil : xs.filter inFork = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy hy_in
        exact hx (hfork x y hy_in (hrel y hy))
      have hxf : inFork x = false := Bool.eq_false_iff.mpr hx
      exact ⟨0, by simp [hxf, hxs_nil]⟩

/-- Every commit graph `G` satisfies `G.ForkCutsChainCleanly`. -/
theorem forkCutsChainCleanly_holds {Author Commit : Type}
    (G : Spec.CommitGraph Author Commit) : G.ForkCutsChainCleanly := by
  refine ⟨fork_cuts_chain_at_prefix G, ?_⟩
  intro commits before after hchain hbefore hafter
  induction hchain with
  | nil => exact ⟨0, 0, rfl⟩
  | @cons x xs hrel htail ih =>
    by_cases hb : before x = true
    · rcases ih with ⟨start, len, hslice⟩
      refine ⟨start + 1, len, ?_⟩
      simp [hb, hslice]
    · have hbf : before x = false := Bool.eq_false_iff.mpr hb
      by_cases ha : after x = true
      · have hno_before : ∀ y ∈ xs, before y = false := by
          intro y hy
          cases hby : before y with
          | false => rfl
          | true => exact absurd (hbefore x y hby (hrel y hy)) hb
        have hfilt_eq : xs.filter (fun c => after c && !before c) = xs.filter after := by
          apply List.filter_congr
          intro y hy
          simp [hno_before y hy]
        rcases fork_cuts_chain_at_prefix G xs after htail hafter with ⟨k, hk⟩
        refine ⟨0, k + 1, ?_⟩
        simp [hbf, ha, hfilt_eq, hk]
      · have haf : after x = false := Bool.eq_false_iff.mpr ha
        have hxs_nil : xs.filter (fun c => after c && !before c) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hy_in
          simp only [Bool.and_eq_true] at hy_in
          exact ha (hafter x y hy_in.1 (hrel y hy))
        exact ⟨0, 0, by simp [haf, hxs_nil]⟩


/-! ## 2. `parseRuns` Entry Extraction, Commit-Level Slicing & Reunification -/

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
      rw [ih (pos + 1) k' (Nat.lt_of_succ_lt_succ hk)]
      exact Prod.ext (congrArg (Peak.mk 0) (by omega)) rfl

private theorem unitBlocks_map_snd {α : Type} (pos : Nat) (xs : List α) :
    (unitBlocks pos xs).map Prod.snd = xs := by
  induction xs generalizing pos with
  | nil => rfl
  | cons x rest ih => simp [unitBlocks, ih (pos + 1)]

/-- Whenever `parseRuns` consumes all `entries` (`parsed.remEntries = []`), the
    revealed references in order equal `entries`! -/
private theorem parseRuns_revealed_entries
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (resolve : DigestRef → Digest)
    (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List DigestRef)
    (parsed : ParseResult Hash DigestRef Seed)
    (hp : parseRuns ops resolve height start wideRoot pos runs seeds hashes entries = some parsed)
    (hrem : parsed.remEntries = []) :
    parsed.revealed.map (fun x => x.2.1) = entries := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with h; subst h
    exact hrem.symm
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp; · cases hp
      cases hrec : parseRuns ops resolve height start wideRoot (pos + c)
          rest seeds (hashes.drop (cover pos c).length) entries with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec] at hp
        injection hp with h; subst h
        exact ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec hrem
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bs_rem =>
        rcases bs_rem with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp; · cases hp
        next hlen_ok =>
          cases hrec : parseRuns ops resolve height start wideRoot (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with h; subst h
            have htail_eq := ih (pos + c) remSeeds hashes (entries.drop c) tail hrec hrem
            have hle : c ≤ entries.length := Nat.not_lt.mp hlen_ok
            have hblen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight height start wideRoot
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsalts_len : (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hblen
            have htake_len : (entries.take c).length = c := by simp [List.length_take, Nat.min_eq_left hle]
            have hcur_eq : ((unitBlocks pos ((entries.take c).zip
                (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).map
                (fun x => (x.1.p, x.2.1, x.2.2))).map (fun x => x.2.1) = entries.take c := by
              rw [List.map_map]
              have hcomp : ((fun x : Nat × DigestRef × Seed => x.2.1) ∘
                  (fun x : Peak × DigestRef × Seed => (x.1.p, x.2.1, x.2.2))) =
                  Prod.fst ∘ Prod.snd := rfl
              rw [hcomp, ← List.map_map, unitBlocks_map_snd, List.map_fst_zip (by omega)]
            rw [List.map_append, hcur_eq, htail_eq, List.take_append_drop]

/-- Pair each revealed entry of a proof with its leaf index `pos`. -/
def revealedPositions {Commit : Type} (pos : Nat) :
    List (Bool × Nat) → List Commit → List (Nat × Commit)
  | [], _ => []
  | (true, c) :: rest, entries =>
    revealedPositions (pos + c) rest entries
  | (false, c) :: rest, entries =>
    ((unitBlocks pos (entries.take c)).map fun x => (x.1.p, x.2)) ++
      revealedPositions (pos + c) rest (entries.drop c)

private theorem parseRuns_revealed_positions
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List Commit)
    (parsed : ParseResult Hash Commit Seed)
    (hp : parseRuns ops id height start wideRoot pos runs seeds hashes entries = some parsed) :
    parsed.revealed.map (fun (idx, c, _) => (idx, c)) =
      revealedPositions pos runs entries := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with h; subst h; rfl
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns, revealedPositions] at hp ⊢
      split at hp; · cases hp
      cases hrec : parseRuns ops id height start wideRoot (pos + c)
          rest seeds (hashes.drop (cover pos c).length) entries with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec] at hp
        injection hp with h; subst h
        exact ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec
    | false =>
      dsimp [parseRuns, revealedPositions] at hp ⊢
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bs_rem =>
        rcases bs_rem with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp; · cases hp
        next hlen_ok =>
          cases hrec : parseRuns ops id height start wideRoot (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with h; subst h
            have htail_eq := ih (pos + c) remSeeds hashes (entries.drop c) tail hrec
            have hle : c ≤ entries.length := Nat.not_lt.mp hlen_ok
            have hblen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight height start wideRoot
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsalts_len : (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hblen
            have htake_len : (entries.take c).length = c := by simp [List.length_take, Nat.min_eq_left hle]
            have hcur_eq : ((unitBlocks pos ((entries.take c).zip
                (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).map
                (fun x => (x.1.p, x.2.1, x.2.2))).map (fun (idx, cm, _) => (idx, cm)) =
                (unitBlocks pos (entries.take c)).map (fun x => (x.1.p, x.2)) := by
              refine List.ext_getElem (by simp [unitBlocks_length_eq, htake_len, hsalts_len]) ?_
              intro k hk₁ hk₂
              simp only [List.getElem_map]
              have hk_c : k < c := by simp [unitBlocks_length_eq, htake_len] at hk₂; exact hk₂
              rw [unitBlocks_getElem_eq pos _ k (by simp [htake_len, hsalts_len]; omega),
                  unitBlocks_getElem_eq pos _ k (by omega), List.getElem_zip]
            rw [List.map_append, hcur_eq, htail_eq]

/-- Look up the commit at leaf index `target` in an association list. -/
def lookupPos {Commit : Type} (target : Nat) : List (Nat × Commit) → Option Commit
  | [] => none
  | (idx, c) :: rest => if idx == target then some c else lookupPos target rest

private theorem lookupPos_of_pairwise {Commit : Type} (target : Nat) (c : Commit)
    (xs : List (Nat × Commit))
    (hpw : xs.Pairwise (fun a b => a.1 < b.1))
    (hmem : (target, c) ∈ xs) :
    lookupPos target xs = some c := by
  induction hpw with
  | nil => cases hmem
  | @cons hd tl hrel _ ih =>
    rcases hd with ⟨idx, cm⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | htl
    · injection heq with h1 h2; subst h1 h2
      simp [lookupPos]
    · have hlt : idx < target := hrel (target, c) htl
      have hne : (idx == target) = false := beq_false_of_ne (by omega)
      simp [lookupPos, hne, ih htl]

private theorem lookupPos_none_of_forall_ne {Commit : Type} (target : Nat)
    (xs : List (Nat × Commit))
    (hne : ∀ p ∈ xs, p.1 ≠ target) :
    lookupPos target xs = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, cm⟩
    have h1 : (idx == target) = false := beq_false_of_ne (hne (idx, cm) (List.mem_cons_self ..))
    simp [lookupPos, h1, ih (fun p hp => hne p (List.mem_cons_of_mem _ hp))]

private theorem lookupPos_append {Commit : Type} (target : Nat)
    (xs ys : List (Nat × Commit)) :
    lookupPos target (xs ++ ys) = (lookupPos target xs).or (lookupPos target ys) := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨idx, cm⟩
    dsimp [lookupPos]
    cases idx == target <;> simp [ih]

/-- Convert a commit-level predicate `keep : Commit → Bool` into the leaf-index
    predicate `Nat → Bool` expected by `sliceProof`. -/
def keepIdxForProof {PubKey SeqId Seed Hash Commit Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (keep : Commit → Bool) (idx : Nat) : Bool :=
  let posMap := revealedPositions proof.start
    (expandRuns proof.firstHidden proof.runLengths) proof.entries
  match lookupPos idx posMap with
  | some c => keep c
  | none => false

/-- Slice a `PeakProof` by commit predicate `keep : Commit → Bool`. -/
def sliceByCommit {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (keep : Commit → Bool) (redact : Bool) :
    Option (PeakProof PubKey SeqId Seed Hash Commit Sig) :=
  (sliceProof ops proof id (keepIdxForProof proof keep) redact).map Prod.fst

/-- Structural header preservation of `sliceProof`. -/
private theorem sliceProof_header
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof out : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) (keepIdx : Nat → Bool) (redact : Bool)
    (revBlocks : List Peak)
    (hs : sliceProof ops proof resolve keepIdx redact = some (out, revBlocks)) :
    out.author = proof.author ∧
    out.seqId = proof.seqId ∧
    out.height = proof.height ∧
    out.start = proof.start ∧
    out.signature = proof.signature ∧
    out.wideSeeds = (!redact && proof.wideSeeds) ∧
    (out.wideSeeds = true → out.seeds = proof.seeds) := by
  unfold sliceProof at hs
  dsimp only at hs
  split at hs; · cases hs
  next wideRoot initSeeds _ =>
    split at hs; · cases hs
    next parsed _ =>
      split at hs; · cases hs
      next rawSegs entries' _ =>
        split at hs; · cases hs
        split at hs; · cases hs
        next firstHidden' runLengths' _ =>
          split at hs; · cases hs
          next hashes' subSeeds revealedBlocks _ =>
            injection hs with hpair
            have hout_eq := (Prod.mk.inj hpair).1.symm
            subst hout_eq
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
            intro hw
            dsimp at hw ⊢
            exact ite_eq_left_iff.mpr fun h => absurd hw h

/-- Reunite two non-redacted boundary slices of the same peak into a single
    compact `mkFullPeakProof` (§8.2). -/
def reuniteProofs {PubKey SeqId Seed Hash Commit Sig : Type}
    (p₁ p₂ : PeakProof PubKey SeqId Seed Hash Commit Sig) :
    Option (PeakProof PubKey SeqId Seed Hash Commit Sig) :=
  if !p₁.wideSeeds || !p₂.wideSeeds || p₁.height != p₂.height || p₁.start != p₂.start then
    none
  else
    match p₁.seeds with
    | [sRoot] =>
      let map₁ := revealedPositions p₁.start (expandRuns p₁.firstHidden p₁.runLengths) p₁.entries
      let map₂ := revealedPositions p₂.start (expandRuns p₂.firstHidden p₂.runLengths) p₂.entries
      let combined := map₁ ++ map₂
      match (List.range (2 ^ p₁.height)).mapM (fun off => lookupPos (p₁.start + off) combined) with
      | none => none
      | some allCommits =>
        some (mkFullPeakProof p₁.author p₁.seqId p₁.height p₁.start sRoot allCommits p₁.signature)
    | _ => none

/-- Any verified proof with `hashes = []` and `wideSeeds = true` is structurally
    equal to `mkFullPeakProof` over its `2^height` entries! -/
private theorem compact_nonredacted_eq_full
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (p : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × Seed))
    (hv : verifyProofDetail ops domain p id = some (root, rev))
    (hhashes : p.hashes = [])
    (hwide : p.wideSeeds = true) :
    ∃ sRoot,
      p.seeds = [sRoot] ∧
      p.entries.length = 2 ^ p.height ∧
      rev.map (fun x => (x.1, x.2.1)) =
        (unitBlocks p.start p.entries).map (fun x => (x.1.p, x.2)) ∧
      p = mkFullPeakProof p.author p.seqId p.height p.start sRoot p.entries p.signature := by
  have hv_copy := hv
  unfold verifyProofDetail at hv_copy
  split at hv_copy; · cases hv_copy
  next hnot_hdr =>
  have hhdr : headerChecksOk ops p = true := by
    cases hb : headerChecksOk ops p <;> simp [hb] at hnot_hdr <;> rfl
  rcases headerChecksOk_unpack ops p hhdr with ⟨_, _, _, _, hsum⟩
  have hrun_props : !p.runLengths.isEmpty = true ∧ ∀ c ∈ p.runLengths, 1 ≤ c := by
    unfold headerChecksOk at hhdr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hhdr
    exact ⟨hhdr.1.1.1.2, hhdr.1.1.2⟩
  dsimp only at hv_copy
  cases hsd : p.seeds with
  | nil => rw [hsd] at hv_copy; cases hv_copy
  | cons sRoot tailS =>
    cases tailS with
    | cons _ _ => rw [hsd] at hv_copy; cases hv_copy
    | nil =>
      rw [hsd] at hv_copy
      dsimp only at hv_copy
      have hcov_pos : ∀ pos c, 1 ≤ c → 1 ≤ (cover pos c).length := by
        intro pos c hc
        rw [cover.eq_def]
        have hne : c ≠ 0 := by omega
        simp [hne]
      cases hp : parseRuns ops id p.height p.start (some sRoot) p.start
          (expandRuns p.firstHidden p.runLengths) [] p.hashes p.entries with
      | none => rw [hp] at hv_copy; cases hv_copy
      | some parsed =>
        rw [hp] at hv_copy
        dsimp only at hv_copy
        split at hv_copy; · cases hv_copy
        next hrem_ok =>
        have hremE : parsed.remEntries = [] := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hrem_ok
          cases hd : parsed.remEntries with
          | nil => rfl
          | cons _ _ => simp [hd] at hrem_ok
        have hrev_eq : parsed.revealed = rev := by
          cases hfb : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
          | nil => rw [hfb] at hv_copy; cases hv_copy
          | cons top rest =>
            cases rest with
            | cons _ _ => rw [hfb] at hv_copy; cases hv_copy
            | nil =>
              rcases top with ⟨topH, rt'⟩
              rw [hfb] at hv_copy; dsimp only at hv_copy
              split at hv_copy
              · injection hv_copy with hpair; exact (Prod.mk.inj hpair).2
              · cases hv_copy
        cases hrl : p.runLengths with
        | nil => rw [hrl] at hrun_props; simp at hrun_props
        | cons c₁ cs =>
          have hc₁ : 1 ≤ c₁ := hrun_props.2 c₁ (by rw [hrl]; exact List.mem_cons_self ..)
          cases hfh : p.firstHidden with
          | true =>
            rw [hrl, hfh, hhashes] at hp
            dsimp [expandRuns, parseRuns] at hp
            have hlt : 0 < (cover p.start c₁).length := hcov_pos p.start c₁ hc₁
            simp [hlt] at hp
          | false =>
            cases cs with
            | cons c₂ cs' =>
              have hc₂ : 1 ≤ c₂ := hrun_props.2 c₂ (by rw [hrl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
              rw [hrl, hfh, hhashes] at hp
              dsimp [expandRuns, Bool.not, parseRuns, obtainBlockSeeds] at hp
              split at hp; · cases hp
              have hlt₂ : 0 < (cover (p.start + c₁) c₂).length := hcov_pos (p.start + c₁) c₂ hc₂
              simp [hlt₂] at hp
            | nil =>
              have hc₁_eq : c₁ = 2 ^ p.height := by rw [hrl] at hsum; dsimp [sumLengths] at hsum; omega
              subst hc₁_eq
              have hpos_eq := parseRuns_revealed_positions ops p.height p.start (some sRoot)
                p.start (expandRuns p.firstHidden p.runLengths) [] p.hashes p.entries parsed hp
              rw [hrev_eq, hrl, hfh] at hpos_eq
              dsimp [expandRuns, revealedPositions] at hpos_eq
              simp only [List.append_nil] at hpos_eq
              have hlen_eq : p.entries.length = 2 ^ p.height := by
                have hp_copy := hp
                rw [hrl, hfh] at hp_copy
                dsimp [expandRuns, parseRuns, obtainBlockSeeds] at hp_copy
                split at hp_copy; · cases hp_copy
                next hlen_ok =>
                  have hle : 2 ^ p.height ≤ p.entries.length := Nat.not_lt.mp hlen_ok
                  injection hp_copy with hp_eq
                  have hdrop : p.entries.drop (2 ^ p.height) = [] := by
                    rw [← hremE, ← hp_eq]
                  have hdlen := @List.length_drop _ (2 ^ p.height) p.entries
                  rw [hdrop] at hdlen; dsimp at hdlen; omega
              have htake_eq : p.entries.take (2 ^ p.height) = p.entries :=
                List.take_of_length_le (by omega)
              rw [htake_eq] at hpos_eq
              refine ⟨sRoot, rfl, hlen_eq, hpos_eq, ?_⟩
              cases p
              dsimp [mkFullPeakProof] at hsd hrl hfh hhashes hwide ⊢
              subst hsd hrl hfh hhashes hwide
              rfl


/-! ## 3. Unforgeability Sublist & Symbolic GGM Confidentiality Lemmas -/

private theorem validTiling_mem_aligned {pos rem : Nat} {bs : List Peak}
    (ht : ValidTiling pos rem bs) {b : Peak} (hb : b ∈ bs) : b.Aligned := by
  induction ht with
  | nil _ => cases hb
  | cons _ _ hal _ _ ih =>
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact hal
    · exact ih hrest

/-- Revealed entries of `parseRuns` form an in-order `Sublist` of the underlying
    honest leaf sequence `pos, pos + 1, ...`. -/
private theorem parseRuns_revealed_sublist
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (height start : Nat) (wideRoot : Option Seed)
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List Commit)
    (parsed : ParseResult Hash Commit Seed)
    (f : Nat → Commit)
    (hp : parseRuns ops id height start wideRoot pos runs seeds hashes entries = some parsed)
    (hmatch : ∀ idx c salt, (idx, c, salt) ∈ parsed.revealed → c = f idx) :
    (parsed.revealed.map fun x => x.2.1).Sublist
      ((List.range (runs.foldr (fun rc acc => rc.2 + acc) 0)).map fun off => f (pos + off)) := by
  have range_add_map : ∀ (a b : Nat) (g : Nat → Commit),
      (List.range (a + b)).map g =
        (List.range a).map g ++ (List.range b).map (fun off => g (a + off)) := by
    intro a b g
    rw [List.range_add, List.map_append, List.map_map]
    rfl
  induction runs generalizing pos seeds hashes entries parsed with
  | nil =>
    dsimp [parseRuns] at hp
    injection hp with h; subst h
    exact List.Sublist.slnil
  | cons head rest ih =>
    rcases head with ⟨isHid, c⟩
    dsimp [List.foldr]
    rw [range_add_map c _ (fun off => f (pos + off))]
    have hshift : (fun off => f (pos + (c + off))) = (fun off => f ((pos + c) + off)) := by
      funext off; congr 1; omega
    rw [hshift]
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp
      split at hp; · cases hp
      cases hrec : parseRuns ops id height start wideRoot (pos + c)
          rest seeds (hashes.drop (cover pos c).length) entries with
      | none => simp [hrec] at hp
      | some tail =>
        simp only [hrec] at hp
        injection hp with h; subst h
        have hsub_tl := ih (pos + c) seeds (hashes.drop (cover pos c).length) entries tail hrec hmatch
        exact List.sublist_append_of_sublist_right hsub_tl
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight height start wideRoot (cover pos c) seeds with
      | none => simp [hobs] at hp
      | some bs_rem =>
        rcases bs_rem with ⟨bSeeds, remSeeds⟩
        simp only [hobs] at hp
        split at hp; · cases hp
        next hlen_ok =>
          cases hrec : parseRuns ops id height start wideRoot (pos + c)
              rest remSeeds hashes (entries.drop c) with
          | none => simp [hrec] at hp
          | some tail =>
            simp only [hrec] at hp
            injection hp with h; subst h
            rw [List.map_append]
            have hsub_tl := ih (pos + c) remSeeds hashes (entries.drop c) tail hrec
              (fun idx cm salt hm => hmatch idx cm salt (List.mem_append_right _ hm))
            have hle : c ≤ entries.length := Nat.not_lt.mp hlen_ok
            have hblen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight height start wideRoot
              (cover pos c) seeds bSeeds remSeeds hobs
            have hsalts_len : (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)).length = c :=
              expandBlockSeeds_length ops.ggmLeft ops.ggmRight pos c (cover pos c) bSeeds
                (cover_validTiling pos c) hblen
            have htake_len : (entries.take c).length = c := by simp [List.length_take, Nat.min_eq_left hle]
            have hcur_eq : ((unitBlocks pos ((entries.take c).zip
                (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).map
                (fun x => (x.1.p, x.2.1, x.2.2))).map (fun x => x.2.1) =
                (List.range c).map (fun off => f (pos + off)) := by
              refine List.ext_getElem (by simp [unitBlocks_length_eq, htake_len, hsalts_len]) ?_
              intro off hoff₁ hoff₂
              have hoff_c : off < c := by simp at hoff₂; exact hoff₂
              simp only [List.getElem_map, List.getElem_range]
              have hub_len : off < (unitBlocks pos ((entries.take c).zip
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).length := by
                rw [unitBlocks_length_eq]; simp [htake_len, hsalts_len, hoff_c]
              have hmem_ub := List.getElem_mem hub_len
              rw [unitBlocks_getElem_eq pos _ off (by simp [htake_len, hsalts_len, hoff_c])] at hmem_ub ⊢
              simp only [List.getElem_zip] at hmem_ub ⊢
              have hmem_cur : (pos + off, (entries.take c)[off]'(by omega),
                  (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds))[off]'(by omega)) ∈
                  (unitBlocks pos ((entries.take c).zip
                    (expandBlockSeeds ops.ggmLeft ops.ggmRight ((cover pos c).zip bSeeds)))).map
                    (fun x => (x.1.p, x.2.1, x.2.2)) :=
                List.mem_map_of_mem (f := fun x => (x.1.p, x.2.1, x.2.2)) hmem_ub
              exact hmatch (pos + off) _ _ (List.mem_append_left _ hmem_cur)
            rw [hcur_eq]
            exact List.Sublist.append (List.Sublist.refl _) hsub_tl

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
  have hent := parseRuns_revealed_entries ops resolve height start wideRoot pos runs seeds hashes entries parsed hp hempty
  intro hnil
  rw [hnil] at hent
  exact hne hent.symm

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
    every `seeds[i]` covers an aligned sub-block `revBlocks[i]` of revealed leaves. -/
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

/-- Re-indexing `entries` of a `PeakProof` via `g : R₁ → R₂` preserves `verifyProof`. -/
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
  | some _ =>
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


/-! ## 4. Dependent Refinement Wrappers (`ValidWriter` & `ValidTracker`) -/

/-- Decidable check for canonical loose-form proofs (§4.2). -/
def isLooseFormBool {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : Bool :=
  proof.wideSeeds &&
  ((proof.height == 0 && !proof.firstHidden && proof.runLengths == [1]) ||
   (decide (0 < proof.height) && proof.firstHidden &&
     proof.runLengths == [2 ^ proof.height - 1, 1]))

private theorem isLooseFormBool_iff {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) :
    isLooseFormBool proof = true ↔ IsLooseForm proof := by
  unfold isLooseFormBool IsLooseForm
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)⟩
    · exact ⟨hw, Or.inl ⟨h1, h2, h3⟩⟩
    · exact ⟨hw, Or.inr ⟨h1, h2, h3⟩⟩
  · rintro ⟨hw, (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)⟩
    · exact ⟨hw, Or.inl ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨hw, Or.inr ⟨⟨h1, h2⟩, h3⟩⟩

/-- Bundled writer state carrying its active-peak tiling invariant internally. -/
structure ValidWriter (Commit Hash Seed : Type) where
  state   : WriterState Hash Seed
  commits : List Commit
  h_len   : commits.length = state.n
  h_peaks : state.stack.reverse.map Prod.fst = peaks state.n

def mkValidWriter {Commit Hash Seed : Type} (seed : Seed) : ValidWriter Commit Hash Seed where
  state   := ⟨0, [], seed⟩
  commits := []
  h_len   := rfl
  h_peaks := by simp [peaks, cover]

/-- Sign one commit with a `ValidWriter`, preserving its internal invariants. -/
def validWriterSign {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (sk : PrivKey) (w : ValidWriter Commit Hash Seed) (c : Commit) :
    ValidWriter Commit Hash Seed × PeakProof PubKey SeqId Seed Hash Commit Sig :=
  let seqId := ops.hashSeq w.state.kRoot
  let salt := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.state.kRoot 0 w.state.n
  let leafHash := ops.hashLeaf c salt
  let merged := writerMerge ops.hashNode w.state.stack ⟨0, w.state.n⟩ leafHash
  let ownPeak := merged.1
  let ownRoot := merged.2.1
  let sibs := merged.2.2.1
  let rem := merged.2.2.2
  let st' : WriterState Hash Seed := ⟨w.state.n + 1, (ownPeak, ownRoot) :: rem, w.state.kRoot⟩
  let proof := mkLoosePeakProof ops domain sk seqId w.state.kRoot ownPeak ownRoot sibs c
  have hpeaks' : st'.stack.reverse.map Prod.fst = peaks st'.n := by
    dsimp [st']
    have hvalid_in : ValidTiling 0 w.state.n (w.state.stack.reverse.map Prod.fst) := by
      rw [w.h_peaks]; exact cover_validTiling 0 w.state.n
    have hdec_in : StrictlyDecreasingHeights (w.state.stack.reverse.map Prod.fst) := by
      rw [w.h_peaks]; exact peaks_decreasing w.state.n
    have hal_leaf : (⟨0, w.state.n⟩ : Peak).Aligned := ⟨w.state.n, by simp [Peak.size]⟩
    have hm := writerMerge_spec ops.hashNode w.state.stack ⟨0, w.state.n⟩ leafHash
      hvalid_in hdec_in hal_leaf
    rcases hm with ⟨_, hpk_end, hvt_out, hdec_out, _, _, _⟩
    dsimp [ownPeak, ownRoot, rem, merged] at hvt_out hdec_out hpk_end ⊢
    rw [hpk_end] at hvt_out
    exact validTiling_decreasing_unique hvt_out (cover_validTiling 0 (w.state.n + 1))
      hdec_out (peaks_decreasing (w.state.n + 1))
  (⟨st', w.commits ++ [c], by simp [st', w.h_len], hpeaks'⟩, proof)

/-- Canonical leaf generator over `leaves` for block `(h, p)` with seed `s`
    (proof-irrelevant: uses `leaves[idx]?.getD dummy` with no length proof parameter!). -/
def blockLeafGen {Commit Seed : Type}
    (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (dummy : Commit) (leaves : List Commit)
    (h p : Nat) (s : Seed) (idx : Nat) : Commit × Seed :=
  (leaves[idx]?.getD dummy, deriveSubseed ggmLeft ggmRight h p s 0 idx)

/-- Receiver peak stack with seed-consistency check during merging. -/
def trackerMerge {Hash Seed Sig : Type} [DecidableEq Seed]
    (ggmLeft ggmRight : Seed → Nat → Nat → Seed)
    (hashNode : Hash → Hash → Hash)
    (targetPk : Peak) (sTarget : Seed) :
    List (PeakState Hash Seed Sig) → Peak → Hash →
      Option (Peak × Hash × List (PeakState Hash Seed Sig))
  | [], b, x => some (b, x, [])
  | top :: rest, b, x =>
    if top.peak.h == b.h then
      if top.seed == deriveSubseed ggmLeft ggmRight targetPk.h targetPk.p sTarget top.peak.h top.peak.p then
        trackerMerge ggmLeft ggmRight hashNode targetPk sTarget rest
          ⟨b.h + 1, top.peak.p⟩ (hashNode top.root x)
      else
        none
    else
      some (b, x, top :: rest)

/-- Active receiver state with proven Merkle-root and signature invariants. -/
structure ActiveTracker {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) where
  seqId   : SeqId
  n       : Nat
  stack   : List (PeakState Hash Seed Sig)
  leaves  : List Commit
  h_pub   : ops.validPub author = true
  h_pos   : 0 < n
  h_ub    : n < 2 ^ 64
  h_len   : leaves.length = n
  h_peaks : stack.reverse.map PeakState.peak = peaks n
  h_valid : ∀ e ∈ stack,
    ops.verify author (ops.hashSign domain e.root seqId e.peak.h e.peak.p) e.signature = true ∧
    ∀ dummy : Commit,
      e.root = treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
        (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy leaves e.peak.h e.peak.p e.seed)
          e.peak.h e.peak.p)

/-- Receiver tracker for `(domain, author)` (either empty or actively tracking a session). -/
structure ValidTracker {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) where
  active : Option (ActiveTracker ops domain author)

def ValidTracker.commits {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    {ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig}
    {domain : Domain} {author : PubKey}
    (t : ValidTracker ops domain author) : List Commit :=
  match t.active with
  | none => []
  | some act => act.leaves

/-- When `trackerMerge` succeeds, its output `(pk, rt, rem)` matches `writerMerge`
    and folds sibling `buildTree` roots into `buildTree ... pk.h pk.p`! -/
private theorem trackerMerge_sound
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq Seed]
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (targetPk : Peak) (htarget_al : targetPk.Aligned)
    (sTarget : Seed)
    (leaves : List Commit) (c : Commit)
    (stack : List (PeakState Hash Seed Sig))
    (b : Peak) (x : Hash)
    (pk : Peak) (rt : Hash) (rem : List (PeakState Hash Seed Sig))
    (hvt : ValidTiling 0 b.p (stack.reverse.map PeakState.peak))
    (hdec : StrictlyDecreasingHeights (stack.reverse.map PeakState.peak))
    (hb_al : b.Aligned)
    (hb_end : b.endExcl = leaves.length + 1)
    (hb_sub : Peak.SubsetOf b targetPk)
    (hbh_le : b.h ≤ targetPk.h)
    (hstack_old : ∀ e ∈ stack, ∀ dummy : Commit,
      e.root = treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
        (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy leaves e.peak.h e.peak.p e.seed)
          e.peak.h e.peak.p))
    (hx_root : ∀ dummy : Commit,
      x = treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
        (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy (leaves ++ [c])
          targetPk.h targetPk.p sTarget) b.h b.p))
    (hm : trackerMerge ops.ggmLeft ops.ggmRight ops.hashNode targetPk sTarget stack b x =
      some (pk, rt, rem)) :
    pk.Aligned ∧
    pk.endExcl = leaves.length + 1 ∧
    ValidTiling 0 pk.endExcl (rem.reverse.map PeakState.peak ++ [pk]) ∧
    StrictlyDecreasingHeights (rem.reverse.map PeakState.peak ++ [pk]) ∧
    (∀ e ∈ rem, e ∈ stack ∧ e.peak.endExcl ≤ pk.p) ∧
    (pk = targetPk → ∀ dummy : Commit,
      rt = treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
        (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy (leaves ++ [c])
          targetPk.h targetPk.p sTarget) pk.h pk.p)) := by
  have split_last_tiling : ∀ {pos r : Nat} {bs : List Peak} {last : Peak},
      ValidTiling pos r (bs ++ [last]) →
      last.size ≤ r ∧ last.p + last.size = pos + r ∧ last.Aligned ∧
      ValidTiling pos (r - last.size) bs := by
    intro pos r bs last ht
    induction bs generalizing pos r with
    | nil =>
      simp only [List.nil_append] at ht
      cases ht with
      | cons _ hp hal hle hnil =>
        have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
        have hr0 := hzero hnil
        refine ⟨hle, by omega, hal, ?_⟩
        rw [hr0]; exact ValidTiling.nil pos
    | cons b₀ bs' ih =>
      simp only [List.cons_append] at ht
      cases ht with
      | cons _ hp₀ hal₀ hle₀ htail =>
        rcases ih htail with ⟨hlast_le, hlast_end, hlast_al, hvt'⟩
        refine ⟨by omega, by omega, hlast_al, ?_⟩
        refine ValidTiling.cons b₀ hp₀ hal₀ (by omega) ?_
        have hsub : r - last.size - b₀.size = r - b₀.size - last.size := by omega
        rw [hsub]; exact hvt'
  have dec_split_last : ∀ {bs : List Peak} {last : Peak},
      StrictlyDecreasingHeights (bs ++ [last]) →
      StrictlyDecreasingHeights bs ∧ (∀ b' ∈ bs, last.h < b'.h) := by
    intro bs last hd
    induction bs with
    | nil => exact ⟨StrictlyDecreasingHeights.nil, by intro _ h; cases h⟩
    | cons b₀ bs' ih =>
      cases bs' with
      | nil =>
        cases hd with
        | cons hlt _ =>
          refine ⟨StrictlyDecreasingHeights.single b₀, ?_⟩
          intro b' hb'; simp at hb'; subst hb'; exact hlt
      | cons b₁ bs'' =>
        cases hd with
        | cons hlt hrest =>
          rcases ih hrest with ⟨hd_rest, hall_rest⟩
          refine ⟨StrictlyDecreasingHeights.cons hlt hd_rest, ?_⟩
          intro b' hb'
          simp only [List.mem_cons] at hb'
          rcases hb' with rfl | hmem
          · have := hall_rest b₁ (List.mem_cons_self ..); omega
          · exact hall_rest b' (List.mem_cons.mpr hmem)
  have dec_append_single : ∀ {bs : List Peak} {last : Peak},
      StrictlyDecreasingHeights bs →
      (∀ b' ∈ bs, last.h < b'.h) →
      StrictlyDecreasingHeights (bs ++ [last]) := by
    intro bs last hd hall
    induction bs with
    | nil => exact StrictlyDecreasingHeights.single last
    | cons b₀ bs' ih =>
      cases bs' with
      | nil =>
        exact StrictlyDecreasingHeights.cons (hall b₀ (List.mem_cons_self ..))
          (StrictlyDecreasingHeights.single last)
      | cons b₁ bs'' =>
        cases hd with
        | cons hlt hrest =>
          exact StrictlyDecreasingHeights.cons hlt
            (ih hrest (fun b' hb' => hall b' (List.mem_cons_of_mem _ hb')))
  induction stack generalizing b x with
  | nil =>
    dsimp [trackerMerge] at hm
    injection hm with htuple
    rcases Prod.mk.inj htuple with ⟨rfl, hrest_eq⟩
    rcases Prod.mk.inj hrest_eq with ⟨rfl, rfl⟩
    have hbp0 : b.p = 0 := by
      have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
      exact hzero hvt
    refine ⟨hb_al, hb_end, ?_, StrictlyDecreasingHeights.single b,
      (by intro _ h; cases h), (fun _ => hx_root)⟩
    simp only [List.reverse_nil, List.map_nil, List.nil_append]
    refine ValidTiling.cons b hbp0 hb_al (by dsimp [Peak.endExcl]; omega) ?_
    have : b.endExcl - b.size = 0 := by dsimp [Peak.endExcl]; omega
    rw [this]; exact ValidTiling.nil _
  | cons top rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hvt hdec
    rcases split_last_tiling hvt with ⟨htop_le, htop_end, htop_al, hvt_rest⟩
    rcases dec_split_last hdec with ⟨hdec_rest, hall_rest⟩
    dsimp [trackerMerge] at hm
    by_cases heq_h : top.peak.h = b.h
    · have hbeq : (top.peak.h == b.h) = true := beq_iff_eq.mpr heq_h
      simp only [hbeq, ↓reduceIte] at hm
      split at hm; rotate_left; · cases hm
      next hseed_eq =>
      have hseed : top.seed = deriveSubseed ops.ggmLeft ops.ggmRight
          targetPk.h targetPk.p sTarget top.peak.h top.peak.p := beq_iff_eq.mp hseed_eq
      have htop_sz : top.peak.size = b.size := by dsimp [Peak.size]; rw [heq_h]
      have hdiv_prefix : ∀ {p' r' : Nat} {bs' : List Peak},
          ValidTiling p' r' bs' → (∀ q ∈ bs', b.h + 1 ≤ q.h) →
          2 ^ (b.h + 1) ∣ p' → 2 ^ (b.h + 1) ∣ (p' + r') := by
        intro p' r' bs' hvt' hge' hdvd'
        induction hvt' with
        | nil _ => simpa using hdvd'
        | @cons p₀ r₀ c₀ tl₀ _ _ hle₀ _ ihd =>
          have hc₀ : 2 ^ (b.h + 1) ∣ c₀.size :=
            Nat.pow_dvd_pow 2 (hge' c₀ (List.mem_cons_self ..))
          have := ihd (fun q hq => hge' q (List.mem_cons_of_mem _ hq)) (Nat.dvd_add hdvd' hc₀)
          have heq_add : p₀ + c₀.size + (r₀ - c₀.size) = p₀ + r₀ := by omega
          rwa [heq_add] at this
      have hnew_al : (⟨b.h + 1, top.peak.p⟩ : Peak).Aligned := by
        dsimp [Peak.Aligned, Peak.size]
        have hdiv_r := hdiv_prefix hvt_rest
          (fun q hq => by have := hall_rest q hq; omega) (Nat.dvd_zero _)
        have htop_p_eq : 0 + (b.p - top.peak.size) = top.peak.p := by omega
        rwa [htop_p_eq] at hdiv_r
      have hnew_end : (⟨b.h + 1, top.peak.p⟩ : Peak).endExcl = leaves.length + 1 := by
        dsimp [Peak.endExcl, Peak.size] at htop_end htop_sz hb_end ⊢
        rw [Nat.pow_succ]; omega
      have hbh1_le_pkh : b.h + 1 ≤ pk.h := by
        have hgo : ∀ {st : List (PeakState Hash Seed Sig)} {b₀ p₀ : Peak} {x₀ r₀ : Hash} {rm},
            trackerMerge ops.ggmLeft ops.ggmRight ops.hashNode targetPk sTarget st b₀ x₀ = some (p₀, r₀, rm) →
            b₀.h ≤ p₀.h := by
          intro st; induction st with
          | nil => intro b₀ p₀ x₀ r₀ rm h0; dsimp [trackerMerge] at h0; injection h0 with ht; rw [(Prod.mk.inj ht).1]; exact Nat.le_refl _
          | cons _ _ iht =>
            intro b₀ p₀ x₀ r₀ rm h0; dsimp [trackerMerge] at h0
            split at h0
            · split at h0
              · have := iht h0; dsimp at this; omega
              · cases h0
            · injection h0 with ht; rw [(Prod.mk.inj ht).1]; exact Nat.le_refl _
        exact hgo (b₀ := ⟨b.h + 1, top.peak.p⟩) hm
      by_cases hbh1_t : b.h + 1 ≤ targetPk.h
      · have hnew_sub : Peak.SubsetOf ⟨b.h + 1, top.peak.p⟩ targetPk := by
          rcases aligned_disjoint_or_subset ⟨b.h + 1, top.peak.p⟩ targetPk hnew_al htarget_al hbh1_t with
            hd1 | hd2 | hsub'
          · dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hb_sub hd1 hnew_end hb_end htop_end htop_sz
            have := b.size_pos; dsimp [Peak.size] at this; omega
          · dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hb_sub hd2 htop_end htop_sz
            have := b.size_pos; dsimp [Peak.size] at this; omega
          · exact hsub'
        have htop_sub : Peak.SubsetOf top.peak ⟨b.h + 1, top.peak.p⟩ := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at htop_sz ⊢
          rw [Nat.pow_succ]; omega
        have htop_h_le : top.peak.h ≤ targetPk.h := by omega
        have hnew_rt : ∀ dummy : Commit,
            ops.hashNode top.root x =
            treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
              (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy (leaves ++ [c])
                targetPk.h targetPk.p sTarget) (b.h + 1) top.peak.p) := by
          intro dummy
          have htop_rt := hstack_old top (List.mem_cons_self ..) dummy
          have htop_tree_eq :
              buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy leaves top.peak.h top.peak.p top.seed)
                b.h top.peak.p =
              buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy (leaves ++ [c])
                targetPk.h targetPk.p sTarget) b.h top.peak.p := by
            apply buildTree_congr_range
            intro idx hlo hhi
            have hidx_lt : idx < leaves.length := by
              dsimp [Peak.size] at htop_sz htop_end
              have : top.peak.p + 2 ^ b.h ≤ leaves.length := by
                dsimp [Peak.endExcl, Peak.size] at hb_end; omega
              omega
            have hidx_app : idx < (leaves ++ [c]).length := by simp; omega
            dsimp [blockLeafGen]
            rw [List.getElem?_eq_getElem hidx_lt, List.getElem?_eq_getElem hidx_app,
                Option.getD_some, Option.getD_some, List.getElem_append_left hidx_lt, hseed]
            have hleaf_sub : Peak.SubsetOf ⟨0, idx⟩ top.peak := by
              dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]; rw [heq_h]; omega
            have htrans := deriveSubseed_trans ops.ggmLeft ops.ggmRight targetPk top.peak ⟨0, idx⟩ sTarget
              htarget_al htop_al (Nat.zero_le _) htop_h_le hleaf_sub
              ⟨by dsimp [Peak.SubsetOf] at htop_sub hnew_sub ⊢; omega,
               by dsimp [Peak.SubsetOf] at htop_sub hnew_sub ⊢; omega⟩
            exact Prod.ext rfl htrans
          have h1 : top.root =
              treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
                (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy (leaves ++ [c])
                  targetPk.h targetPk.p sTarget) b.h top.peak.p) := by
            rw [htop_rt]
            cases top with | mk tp tr ts tsg =>
            rcases tp with ⟨th, tpos⟩
            dsimp at heq_h htop_tree_eq ⊢
            subst heq_h
            rw [htop_tree_eq]
          rw [h1, hx_root dummy]
          have hbp_eq : top.peak.p + 2 ^ b.h = b.p := by dsimp [Peak.size] at htop_sz htop_end; omega
          rw [← hbp_eq]; rfl
        have hvt_rest' : ValidTiling 0 (⟨b.h + 1, top.peak.p⟩ : Peak).p (rest.reverse.map PeakState.peak) := by
          dsimp; have : b.p - top.peak.size = top.peak.p := by omega
          rwa [← this]
        rcases ih ⟨b.h + 1, top.peak.p⟩ (ops.hashNode top.root x) hvt_rest' hdec_rest
            hnew_al hnew_end hnew_sub hbh1_t
            (fun e he => hstack_old e (List.mem_cons_of_mem _ he)) hnew_rt hm with
          ⟨hpk_al, hpk_end, hvt_out, hdec_out, hrem_in, hrt_fn⟩
        refine ⟨hpk_al, hpk_end, hvt_out, hdec_out,
          fun e he => ⟨List.mem_cons_of_mem _ (hrem_in e he).1, (hrem_in e he).2⟩, hrt_fn⟩
      · have hne_pk : pk ≠ targetPk := by
          intro heq
          have hpkh : pk.h = targetPk.h := congrArg Peak.h heq
          have : b.h + 1 ≤ targetPk.h := hpkh ▸ hbh1_le_pkh
          exact hbh1_t this
        -- Prove pure tiling/decreasing/rem properties on `rest` without needing `targetPk` bound!
        have hpure : ∀ (st : List (PeakState Hash Seed Sig)) (b₀ : Peak) (x₀ : Hash)
            (pk₀ : Peak) (rt₀ : Hash) (rem₀ : List (PeakState Hash Seed Sig)),
            ValidTiling 0 b₀.p (st.reverse.map PeakState.peak) →
            StrictlyDecreasingHeights (st.reverse.map PeakState.peak) →
            b₀.Aligned →
            b₀.endExcl = leaves.length + 1 →
            trackerMerge ops.ggmLeft ops.ggmRight ops.hashNode targetPk sTarget st b₀ x₀ =
              some (pk₀, rt₀, rem₀) →
            pk₀.Aligned ∧ pk₀.endExcl = leaves.length + 1 ∧
            ValidTiling 0 pk₀.endExcl (rem₀.reverse.map PeakState.peak ++ [pk₀]) ∧
            StrictlyDecreasingHeights (rem₀.reverse.map PeakState.peak ++ [pk₀]) ∧
            (∀ e ∈ rem₀, e ∈ st ∧ e.peak.endExcl ≤ pk₀.p) := by
          intro st; induction st with
          | nil =>
            intro b₀ x₀ pk₀ rt₀ rem₀ hvt₀ _ hal₀ hend₀ hm₀
            dsimp [trackerMerge] at hm₀; injection hm₀ with ht
            rcases Prod.mk.inj ht with ⟨rfl, ht2⟩; rcases Prod.mk.inj ht2 with ⟨rfl, rfl⟩
            have hbp0 : b₀.p = 0 := by
              have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
              exact hzero hvt₀
            refine ⟨hal₀, hend₀, ?_, StrictlyDecreasingHeights.single b₀, by intro _ h; cases h⟩
            simp only [List.reverse_nil, List.map_nil, List.nil_append]
            refine ValidTiling.cons b₀ hbp0 hal₀ (by dsimp [Peak.endExcl]; omega) ?_
            have : b₀.endExcl - b₀.size = 0 := by dsimp [Peak.endExcl]; omega
            rw [this]; exact ValidTiling.nil _
          | cons t₀ rs₀ ihp =>
            intro b₀ x₀ pk₀ rt₀ rem₀ hvt₀ hdec₀ hal₀ hend₀ hm₀
            simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hvt₀ hdec₀
            rcases split_last_tiling hvt₀ with ⟨_, ht₀_end, ht₀_al, hvt_rs₀⟩
            rcases dec_split_last hdec₀ with ⟨hdec_rs₀, hall_rs₀⟩
            dsimp [trackerMerge] at hm₀
            by_cases hh₀ : t₀.peak.h = b₀.h
            · simp only [beq_iff_eq.mpr hh₀, ↓reduceIte] at hm₀
              split at hm₀; rotate_left; · cases hm₀
              have hsz₀ : t₀.peak.size = b₀.size := by dsimp [Peak.size]; rw [hh₀]
              have hal_n : (⟨b₀.h + 1, t₀.peak.p⟩ : Peak).Aligned := by
                dsimp [Peak.Aligned, Peak.size]
                have hdp : ∀ {p' r' : Nat} {bs' : List Peak},
                    ValidTiling p' r' bs' → (∀ q ∈ bs', b₀.h + 1 ≤ q.h) →
                    2 ^ (b₀.h + 1) ∣ p' → 2 ^ (b₀.h + 1) ∣ (p' + r') := by
                  intro p' r' bs' hv' hg' hd'; induction hv' with
                  | nil _ => simpa using hd'
                  | @cons p₁ r₁ c₁ _ _ _ _ _ ihd =>
                    have hc₁ : 2 ^ (b₀.h + 1) ∣ c₁.size := Nat.pow_dvd_pow 2 (hg' c₁ (List.mem_cons_self ..))
                    have := ihd (fun q hq => hg' q (List.mem_cons_of_mem _ hq)) (Nat.dvd_add hd' hc₁)
                    have heq_a : p₁ + c₁.size + (r₁ - c₁.size) = p₁ + r₁ := by omega
                    rwa [heq_a] at this
                have hdr := hdp hvt_rs₀ (fun q hq => by have := hall_rs₀ q hq; omega) (Nat.dvd_zero _)
                have : 0 + (b₀.p - t₀.peak.size) = t₀.peak.p := by omega
                rwa [this] at hdr
              have hend_n : (⟨b₀.h + 1, t₀.peak.p⟩ : Peak).endExcl = leaves.length + 1 := by
                dsimp [Peak.endExcl, Peak.size] at ht₀_end hsz₀ hend₀ ⊢; rw [Nat.pow_succ]; omega
              have hvt_n : ValidTiling 0 (⟨b₀.h + 1, t₀.peak.p⟩ : Peak).p (rs₀.reverse.map PeakState.peak) := by
                dsimp; have : b₀.p - t₀.peak.size = t₀.peak.p := by omega
                rwa [← this]
              rcases ihp ⟨b₀.h + 1, t₀.peak.p⟩ (ops.hashNode t₀.root x₀) pk₀ rt₀ rem₀
                  hvt_n hdec_rs₀ hal_n hend_n hm₀ with ⟨h1, h2, h3, h4, h5⟩
              exact ⟨h1, h2, h3, h4, fun e he => ⟨List.mem_cons_of_mem _ (h5 e he).1, (h5 e he).2⟩⟩
            · simp only [beq_false_of_ne hh₀, Bool.false_eq_true, ↓reduceIte] at hm₀
              injection hm₀ with ht
              rcases Prod.mk.inj ht with ⟨rfl, ht2⟩; rcases Prod.mk.inj ht2 with ⟨rfl, rfl⟩
              have hb_lt : b₀.h < t₀.peak.h := by
                refine Classical.byContradiction fun hge => ?_
                have hgt : t₀.peak.h + 1 ≤ b₀.h := by omega
                have hdvd_bp : 2 ^ (t₀.peak.h + 1) ∣ b₀.p := Nat.dvd_trans (Nat.pow_dvd_pow 2 hgt) hal₀
                have hdp : ∀ {p' r' : Nat} {bs' : List Peak},
                    ValidTiling p' r' bs' → (∀ q ∈ bs', t₀.peak.h + 1 ≤ q.h) →
                    2 ^ (t₀.peak.h + 1) ∣ p' → 2 ^ (t₀.peak.h + 1) ∣ (p' + r') := by
                  intro p' r' bs' hv' hg' hd'; induction hv' with
                  | nil _ => simpa using hd'
                  | @cons p₁ r₁ c₁ _ _ _ _ _ ihd =>
                    have hc₁ : 2 ^ (t₀.peak.h + 1) ∣ c₁.size := Nat.pow_dvd_pow 2 (hg' c₁ (List.mem_cons_self ..))
                    have := ihd (fun q hq => hg' q (List.mem_cons_of_mem _ hq)) (Nat.dvd_add hd' hc₁)
                    have heq_a : p₁ + c₁.size + (r₁ - c₁.size) = p₁ + r₁ := by omega
                    rwa [heq_a] at this
                have hdr := hdp hvt_rs₀ (fun q hq => by have := hall_rs₀ q hq; omega) (Nat.dvd_zero _)
                have hp_eq : 0 + (b₀.p - t₀.peak.size) = t₀.peak.p := by omega
                rw [hp_eq] at hdr
                have hdvd_sz : 2 ^ (t₀.peak.h + 1) ∣ t₀.peak.size := by
                  have : t₀.peak.size = b₀.p - t₀.peak.p := by omega
                  rw [this]; exact Nat.dvd_sub hdvd_bp hdr
                have hle_s := Nat.le_of_dvd t₀.peak.size_pos hdvd_sz
                dsimp [Peak.size] at hle_s; rw [Nat.pow_succ] at hle_s
                have := Nat.two_pow_pos t₀.peak.h; omega
              have hvt_next : ValidTiling 0 b₀.endExcl ((rs₀.reverse.map PeakState.peak ++ [t₀.peak]) ++ [b₀]) :=
                hvt₀.append (ValidTiling.cons b₀ (Nat.zero_add _).symm hal₀ (Nat.le_refl _) (by rw [Nat.sub_self]; exact ValidTiling.nil _))
              have hdec_next : StrictlyDecreasingHeights ((rs₀.reverse.map PeakState.peak ++ [t₀.peak]) ++ [b₀]) := by
                apply dec_append_single hdec₀
                intro q hq; rw [List.mem_append] at hq
                rcases hq with h1 | h2
                · have := hall_rs₀ q h1; omega
                · simp at h2; subst h2; exact hb_lt
              refine ⟨hal₀, hend₀, by simpa [List.append_assoc] using hvt_next,
                by simpa [List.append_assoc] using hdec_next, ?_⟩
              intro e he
              simp only [List.mem_cons] at he
              rcases he with rfl | hmem
              · exact ⟨List.mem_cons_self .., by dsimp [Peak.endExcl]; omega⟩
              · have hbnd := hvt_rs₀.mem_bounds (List.mem_map_of_mem (f := PeakState.peak) (List.mem_reverse.mpr hmem))
                exact ⟨List.mem_cons_of_mem _ hmem, by omega⟩
        have hvt_rest' : ValidTiling 0 (⟨b.h + 1, top.peak.p⟩ : Peak).p (rest.reverse.map PeakState.peak) := by
          dsimp; have : b.p - top.peak.size = top.peak.p := by omega
          rwa [← this]
        rcases hpure rest ⟨b.h + 1, top.peak.p⟩ (ops.hashNode top.root x) pk rt rem
            hvt_rest' hdec_rest hnew_al hnew_end hm with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, h2, h3, h4,
          fun e he => ⟨List.mem_cons_of_mem _ (h5 e he).1, (h5 e he).2⟩,
          fun heq => absurd heq hne_pk⟩
    · simp only [beq_false_of_ne heq_h, Bool.false_eq_true, ↓reduceIte] at hm
      injection hm with htuple
      rcases Prod.mk.inj htuple with ⟨rfl, hrest_eq⟩
      rcases Prod.mk.inj hrest_eq with ⟨rfl, rfl⟩
      have hb_lt_top : b.h < top.peak.h := by
        refine Classical.byContradiction fun hge => ?_
        have hgt : top.peak.h + 1 ≤ b.h := by omega
        have hdvd_bp : 2 ^ (top.peak.h + 1) ∣ b.p := Nat.dvd_trans (Nat.pow_dvd_pow 2 hgt) hb_al
        have hdiv_prefix : ∀ {p' r' : Nat} {bs' : List Peak},
            ValidTiling p' r' bs' → (∀ q ∈ bs', top.peak.h + 1 ≤ q.h) →
            2 ^ (top.peak.h + 1) ∣ p' → 2 ^ (top.peak.h + 1) ∣ (p' + r') := by
          intro p' r' bs' hvt' hge' hdvd'
          induction hvt' with
          | nil _ => simpa using hdvd'
          | @cons p₀ r₀ c₀ tl₀ _ _ _ _ ihd =>
            have hc₀ : 2 ^ (top.peak.h + 1) ∣ c₀.size :=
              Nat.pow_dvd_pow 2 (hge' c₀ (List.mem_cons_self ..))
            have := ihd (fun q hq => hge' q (List.mem_cons_of_mem _ hq)) (Nat.dvd_add hdvd' hc₀)
            have heq_add : p₀ + c₀.size + (r₀ - c₀.size) = p₀ + r₀ := by omega
            rwa [heq_add] at this
        have hdiv_topP := hdiv_prefix hvt_rest
          (fun q hq => by have := hall_rest q hq; omega) (Nat.dvd_zero _)
        have htop_p_eq : 0 + (b.p - top.peak.size) = top.peak.p := by omega
        rw [htop_p_eq] at hdiv_topP
        have hdvd_sz : 2 ^ (top.peak.h + 1) ∣ top.peak.size := by
          have : top.peak.size = b.p - top.peak.p := by omega
          rw [this]; exact Nat.dvd_sub hdvd_bp hdiv_topP
        have hle := Nat.le_of_dvd top.peak.size_pos hdvd_sz
        dsimp [Peak.size] at hle; rw [Nat.pow_succ] at hle
        have := Nat.two_pow_pos top.peak.h; omega
      have hvt_next : ValidTiling 0 b.endExcl ((rest.reverse.map PeakState.peak ++ [top.peak]) ++ [b]) :=
        hvt.append (ValidTiling.cons b (Nat.zero_add _).symm hb_al (Nat.le_refl _) (by rw [Nat.sub_self]; exact ValidTiling.nil _))
      have hdec_next : StrictlyDecreasingHeights ((rest.reverse.map PeakState.peak ++ [top.peak]) ++ [b]) := by
        apply dec_append_single hdec
        intro q hq; rw [List.mem_append] at hq
        rcases hq with h1 | h2
        · have := hall_rest q h1; omega
        · simp at h2; subst h2; exact hb_lt_top
      refine ⟨hb_al, hb_end,
        by simpa [List.append_assoc] using hvt_next,
        by simpa [List.append_assoc] using hdec_next,
        ?_, fun _ => hx_root⟩
      intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | hmem
      · exact ⟨List.mem_cons_self .., by dsimp [Peak.endExcl]; omega⟩
      · have hbnd := hvt_rest.mem_bounds (List.mem_map_of_mem (f := PeakState.peak) (List.mem_reverse.mpr hmem))
        exact ⟨List.mem_cons_of_mem _ hmem, by omega⟩

/-- Fallback helper: produce a redacted proof for any verified 1-commit proof. -/
def fallbackRedacted {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig) :
    PeakProof PubKey SeqId Seed Hash Commit Sig :=
  if isLooseFormBool proof then
    convertLooseToFallback ops proof
  else
    match sliceByCommit ops proof (fun _ => true) true with
    | some fb => fb
    | none => { proof with wideSeeds := false }

private theorem verifyProofDetail_sig
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (ownRoot : Hash) (rev : List (Nat × Commit × Seed))
    (hdet : verifyProofDetail ops domain proof id = some (ownRoot, rev)) :
    headerChecksOk ops proof = true ∧
    ops.verify proof.author
      (ops.hashSign domain ownRoot proof.seqId proof.height proof.start)
      proof.signature = true := by
  unfold verifyProofDetail at hdet
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr] at hdet
  | true =>
    refine ⟨rfl, ?_⟩
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdet
    split at hdet; · cases hdet
    next wr isd _ =>
      cases hp : parseRuns ops id proof.height proof.start wr proof.start
          (expandRuns proof.firstHidden proof.runLengths) isd proof.hashes proof.entries with
      | none => rw [hp] at hdet; cases hdet
      | some parsed =>
        rw [hp] at hdet; dsimp only at hdet
        split at hdet; · cases hdet
        cases hfb_s : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
        | nil => rw [hfb_s] at hdet; cases hdet
        | cons top rest =>
          cases rest with
          | cons _ _ => rw [hfb_s] at hdet; cases hdet
          | nil =>
            rw [hfb_s] at hdet; dsimp only at hdet
            split at hdet
            · next hcond =>
              injection hdet with hpair
              have hr_eq := (Prod.mk.inj hpair).1
              subst hr_eq
              simp only [Bool.and_eq_true] at hcond
              exact hcond.2
            · cases hdet

/-- Ingest an incoming single-commit proof into `ValidTracker` without blocking. -/
def validTrackerIngest {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Seed] [DecidableEq Hash]
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    {domain : Domain} {author : PubKey}
    (t : ValidTracker ops domain author)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig) :
    Spec.IngestResult (ValidTracker ops domain author) (PeakProof PubKey SeqId Seed Hash Commit Sig) :=
  let fb := fallbackRedacted ops proof
  if h_auth : proof.author != author || !isLooseFormBool proof then
    .standalone fb
  else
    match hdet : verifyProofDetail ops domain proof id with
    | none => .standalone fb
    | some (ownRoot, rev) =>
      match proof.entries, proof.seeds with
      | [c], [sOwn] =>
        let targetPk : Peak := ⟨proof.height, proof.start⟩
        let k := proof.start + 2 ^ proof.height - 1
        let curN := match t.active with | none => 0 | some act => act.n
        let seqOk := match t.active with | none => true | some act => proof.seqId == act.seqId
        let curStack := match t.active with | none => [] | some act => act.stack
        let curLeaves := t.commits
        if h_step : !seqOk || curN != k then
          .standalone fb
        else
          let salt := deriveSubseed ops.ggmLeft ops.ggmRight targetPk.h targetPk.p sOwn 0 curN
          let leafHash := ops.hashLeaf c salt
          match hm : trackerMerge ops.ggmLeft ops.ggmRight ops.hashNode targetPk sOwn
              curStack ⟨0, curN⟩ leafHash with
          | none => .standalone fb
          | some (pk, computedRoot, rem) =>
            if h_chk : pk == targetPk && computedRoot == ownRoot then
              have hauthor_eq : proof.author = author := by
                simp only [Bool.or_eq_true, bne_iff_ne, not_or] at h_auth
                exact Classical.byContradiction h_auth.1
              have hd_sig := verifyProofDetail_sig ops domain proof ownRoot rev hdet
              have hhdr_u := headerChecksOk_unpack ops proof hd_sig.1
              have hpub_ok : ops.validPub author = true := hauthor_eq ▸ hhdr_u.1
              have hsig_own : ops.verify author
                  (ops.hashSign domain ownRoot proof.seqId proof.height proof.start)
                  proof.signature = true := hauthor_eq ▸ hd_sig.2
              have hstep_ok : seqOk = true ∧ curN = k := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, not_or] at h_step
                exact ⟨by cases hsq : seqOk <;> simp [hsq] at h_step <;> rfl,
                       Classical.byContradiction h_step.2⟩
              have hchk_ok : pk = targetPk ∧ computedRoot = ownRoot := by
                simp only [Bool.and_eq_true, beq_iff_eq] at h_chk
                exact h_chk
              have hcur_len : curLeaves.length = curN := by
                dsimp [curLeaves, ValidTracker.commits, curN]
                cases t.active with
                | none => rfl
                | some act => exact act.h_len
              have hpow_pos : 0 < 2 ^ proof.height := Nat.two_pow_pos proof.height
              have hk1_eq : curN + 1 = proof.start + 2 ^ proof.height := by
                rw [hstep_ok.2]; dsimp [k]; omega
              have hvt_in : ValidTiling 0 curN (curStack.reverse.map PeakState.peak) := by
                dsimp [curStack, curN]
                cases t.active with
                | none => exact ValidTiling.nil 0
                | some act => rw [act.h_peaks]; exact cover_validTiling 0 act.n
              have hdec_in : StrictlyDecreasingHeights (curStack.reverse.map PeakState.peak) := by
                dsimp [curStack, curN]
                cases t.active with
                | none => exact StrictlyDecreasingHeights.nil
                | some act => rw [act.h_peaks]; exact peaks_decreasing act.n
              have hleaf_sub : Peak.SubsetOf ⟨0, curN⟩ targetPk := by
                dsimp [targetPk, Peak.SubsetOf, Peak.endExcl, Peak.size]; omega
              have hstack_old : ∀ e ∈ curStack, ∀ dummy : Commit,
                  e.root = treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
                    (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy curLeaves
                      e.peak.h e.peak.p e.seed) e.peak.h e.peak.p) := by
                intro e he dummy
                dsimp [curStack, curLeaves, ValidTracker.commits] at he ⊢
                cases ha : t.active with
                | none => rw [ha] at he; cases he
                | some act =>
                  rw [ha] at he
                  exact (act.h_valid e he).2 dummy
              have hx_root : ∀ dummy : Commit,
                  leafHash = treeHash (fun ds => ops.hashLeaf ds.1 ds.2) ops.hashNode
                    (buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy (curLeaves ++ [c])
                      targetPk.h targetPk.p sOwn) 0 curN) := by
                intro dummy
                dsimp [buildTree, treeHash, blockLeafGen, leafHash, salt]
                have hlt_app : curN < (curLeaves ++ [c]).length := by simp [hcur_len]
                rw [List.getElem?_eq_getElem hlt_app, Option.getD_some]
                have hget_c : (curLeaves ++ [c])[curN]'hlt_app = c := by
                  have hge : curLeaves.length ≤ curN := by omega
                  rw [List.getElem_append_right hge]
                  simp [hcur_len]
                rw [hget_c]
              have hms := trackerMerge_sound ops targetPk hhdr_u.2.2.1 sOwn curLeaves c
                curStack ⟨0, curN⟩ leafHash pk computedRoot rem hvt_in hdec_in
                ⟨curN, by simp [Peak.size]⟩ (by dsimp [Peak.endExcl, Peak.size]; omega)
                hleaf_sub (Nat.zero_le _) hstack_old hx_root hm
              have hpeaks_next : ((⟨pk, ownRoot, sOwn, proof.signature⟩ :: rem).reverse.map PeakState.peak) =
                  peaks (curN + 1) := by
                rcases hms with ⟨_, hend_pk, hvt_out, hdec_out, _, _⟩
                have hend_n : pk.endExcl = curN + 1 := by omega
                rw [hend_n] at hvt_out
                simp only [List.reverse_cons]
                rw [List.map_append]
                exact validTiling_decreasing_unique hvt_out (cover_validTiling 0 (curN + 1))
                  hdec_out (peaks_decreasing (curN + 1))
              .compacted {
                active := some {
                  seqId   := proof.seqId
                  n       := curN + 1
                  stack   := ⟨pk, ownRoot, sOwn, proof.signature⟩ :: rem
                  leaves  := curLeaves ++ [c]
                  h_pub   := hpub_ok
                  h_pos   := by omega
                  h_ub    := by omega
                  h_len   := by simp [hcur_len]
                  h_peaks := hpeaks_next
                  h_valid := by
                    intro e he
                    simp only [List.mem_cons] at he
                    rcases he with rfl | hmem_rem
                    · refine ⟨by rw [hchk_ok.1]; exact hsig_own, ?_⟩
                      intro dummy
                      dsimp only
                      rw [← hchk_ok.2, hms.2.2.2.2.2 hchk_ok.1 dummy]
                      rcases hchk_ok with ⟨rfl, _⟩
                      rfl
                    · rcases hms.2.2.2.2.1 e hmem_rem with ⟨he_in, he_end⟩
                      dsimp [curStack, curLeaves, ValidTracker.commits] at he_in ⊢
                      cases ha : t.active with
                      | none => rw [ha] at he_in; cases he_in
                      | some act =>
                        rw [ha] at he_in
                        have hseq_eq : proof.seqId = act.seqId := by
                          have hsq := hstep_ok.1
                          dsimp [seqOk] at hsq; rw [ha] at hsq
                          exact beq_iff_eq.mp hsq
                        rcases act.h_valid e he_in with ⟨hsig_e, hrt_e⟩
                        refine ⟨hseq_eq ▸ hsig_e, ?_⟩
                        intro dummy
                        rw [hrt_e dummy]
                        congr 1
                        apply buildTree_congr_range
                        intro idx hlo_i hhi_i
                        have hpk_le : pk.p ≤ curN := by
                          dsimp [Peak.SubsetOf] at hleaf_sub
                          rw [hchk_ok.1]; exact hleaf_sub.1
                        have hidx_lt : idx < act.leaves.length := by
                          dsimp [Peak.endExcl, Peak.size] at he_end
                          dsimp [curN] at hpk_le; rw [ha] at hpk_le; dsimp at hpk_le
                          have := act.h_len; omega
                        have hidx_app : idx < (act.leaves ++ [c]).length := by simp; omega
                        dsimp [blockLeafGen]
                        rw [List.getElem?_eq_getElem hidx_lt, List.getElem?_eq_getElem hidx_app,
                            Option.getD_some, Option.getD_some, List.getElem_append_left hidx_lt]
                }
              }
            else
              .standalone fb
      | _, _ => .standalone fb

/-- Emit the compacted full-peak proofs from a `ValidTracker`. -/
def validTrackerCompact {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    {domain : Domain} {author : PubKey}
    (t : ValidTracker ops domain author) :
    List (PeakProof PubKey SeqId Seed Hash Commit Sig) :=
  match t.active with
  | none => []
  | some act =>
    act.stack.reverse.map fun e =>
      mkFullPeakProof author act.seqId e.peak.h e.peak.p e.seed
        ((act.leaves.drop e.peak.p).take (2 ^ e.peak.h)) e.signature


/-! ## 5. Concrete `twinPeaksScheme` Instance & Main Refinement Theorems -/

/-- Convert a Twin Peaks `SignedPeak` into a `Spec.SignedBatch`. -/
def signedPeakToBatch {Domain Commit SeqId PubKey : Type}
    (sm : SignedPeak Domain Commit SymSeed SeqId PubKey) :
    Spec.SignedBatch Domain PubKey Commit SymSeed where
  domain  := sm.domain
  author  := sm.author
  entries := (List.range (2 ^ sm.height)).map fun off =>
    let idx := sm.start + off
    (sm.digests idx, deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot 0 idx)

/-- Package Twin Peaks as an instance of `Spec.Scheme`. -/
def twinPeaksScheme {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash]
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig) :
    Spec.Scheme Domain PubKey PrivKey Commit where
  authorOfKey    := ops.pubOf
  Proof          := PeakProof PubKey SeqId SymSeed Hash Commit Sig
  verify d p     :=
    (verifyProofDetail ops d p id).map fun (_, rev) =>
      (p.author, rev.map fun x => x.2.1)
  isCompact p    := p.hashes.isEmpty && (p.seeds.length == 1)
  isRedacted p   := !p.wideSeeds
  SessionSeed    := SymSeed
  Writer         := ValidWriter Commit Hash SymSeed
  newWriter      := mkValidWriter
  writerCommits  := ValidWriter.commits
  sign           := validWriterSign ops
  Tracker        := ValidTracker ops
  newTracker _ _ := ⟨none⟩
  trackedCommits := ValidTracker.commits
  ingest         := validTrackerIngest ops
  compact        := validTrackerCompact ops
  slice          := sliceByCommit ops
  reunite        := reuniteProofs
  Secret         := SymSeed
  exposedSecrets := PeakProof.seeds
  CanDerive      := DerivableFrom


/-! ## 6. Helper Lemmas for `SatisfiesSpec` -/

private theorem verifyProofDetail_entries
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × Seed))
    (hv : verifyProofDetail ops domain proof id = some (root, rev)) :
    rev.map (fun x => x.2.1) = proof.entries ∧ proof.entries ≠ [] := by
  unfold verifyProofDetail at hv
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr] at hv
  | true =>
    have hent_ne : proof.entries ≠ [] := by
      unfold headerChecksOk at hhdr
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hhdr
      cases he : proof.entries with
      | nil => simp [he] at hhdr
      | cons _ _ => intro h; cases h
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
    split at hv; · cases hv
    next wr isd _ =>
      cases hp : parseRuns ops id proof.height proof.start wr proof.start
          (expandRuns proof.firstHidden proof.runLengths) isd proof.hashes proof.entries with
      | none => rw [hp] at hv; cases hv
      | some parsed =>
        rw [hp] at hv; dsimp only at hv
        split at hv; · cases hv
        next hrem_ok =>
          have hremE : parsed.remEntries = [] := by
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hrem_ok
            cases hd : parsed.remEntries with
            | nil => rfl
            | cons _ _ => simp [hd] at hrem_ok
          cases hfb : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
          | nil => rw [hfb] at hv; cases hv
          | cons top rest =>
            cases rest with
            | cons _ _ => rw [hfb] at hv; cases hv
            | nil =>
              rw [hfb] at hv; dsimp only at hv
              split at hv
              · injection hv with hpair
                have hrev_eq := (Prod.mk.inj hpair).2
                subst hrev_eq
                exact ⟨parseRuns_revealed_entries ops id proof.height proof.start wr proof.start
                  (expandRuns proof.firstHidden proof.runLengths) isd proof.hashes proof.entries
                  parsed hp hremE, hent_ne⟩
              · cases hv

private theorem pairwise_map_idx_commit {Commit Seed : Type}
    (xs : List (Nat × Commit × Seed))
    (hpw : xs.Pairwise (fun a b => a.1 < b.1)) :
    (xs.map fun x => (x.1, x.2.1)).Pairwise (fun a b => a.1 < b.1) := by
  induction hpw with
  | nil => exact List.Pairwise.nil
  | @cons hd tl hrel _ ih =>
    refine List.Pairwise.cons ?_ ih
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨y, hy, rfl⟩
    exact hrel y hy

private theorem keepIdxForProof_filter_eq
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × Seed))
    (hv : verifyProofDetail ops domain proof id = some (root, rev))
    (keep : Commit → Bool) :
    rev.filter (fun tr => keepIdxForProof proof keep tr.1) =
      rev.filter (fun tr => keep tr.2.1) := by
  have hv_copy := hv
  unfold verifyProofDetail at hv_copy
  split at hv_copy; · cases hv_copy
  dsimp only at hv_copy
  split at hv_copy; · cases hv_copy
  next wr isd _ =>
    cases hp : parseRuns ops id proof.height proof.start wr proof.start
        (expandRuns proof.firstHidden proof.runLengths) isd proof.hashes proof.entries with
    | none => rw [hp] at hv_copy; cases hv_copy
    | some parsed =>
      rw [hp] at hv_copy; dsimp only at hv_copy
      split at hv_copy; · cases hv_copy
      cases hfb : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
      | nil => rw [hfb] at hv_copy; cases hv_copy
      | cons top rest =>
        cases rest with
        | cons _ _ => rw [hfb] at hv_copy; cases hv_copy
        | nil =>
          rw [hfb] at hv_copy; dsimp only at hv_copy
          split at hv_copy
          · injection hv_copy with hpair
            have hrev_eq := (Prod.mk.inj hpair).2
            subst hrev_eq
            have hpw := (parseRuns_revealed_pairwise ops id proof.height proof.start wr
              proof.start (expandRuns proof.firstHidden proof.runLengths) isd
              proof.hashes proof.entries parsed hp).1
            have hpos := parseRuns_revealed_positions ops proof.height proof.start wr
              proof.start (expandRuns proof.firstHidden proof.runLengths) isd
              proof.hashes proof.entries parsed hp
            have hpw_map := pairwise_map_idx_commit parsed.revealed hpw
            rw [hpos] at hpw_map
            apply List.filter_congr
            intro tr htr
            dsimp [keepIdxForProof]
            have hmem_map : (tr.1, tr.2.1) ∈ revealedPositions proof.start
                (expandRuns proof.firstHidden proof.runLengths) proof.entries := by
              rw [← hpos]
              exact List.mem_map_of_mem (f := fun x => (x.1, x.2.1)) htr
            rw [lookupPos_of_pairwise tr.1 tr.2.1 _ hpw_map hmem_map]
          · cases hv_copy

private theorem filter_map_snd_fst {Commit Seed : Type}
    (xs : List (Nat × Commit × Seed)) (keep : Commit → Bool) :
    (xs.filter (fun tr => keep tr.2.1)).map (fun x => x.2.1) =
      (xs.map (fun x => x.2.1)).filter keep := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    by_cases hk : keep hd.2.1 = true
    · simp [hk, ih]
    · have hkf : keep hd.2.1 = false := Bool.eq_false_iff.mpr hk
      simp [hkf, ih]

/-- Relation between a `ValidWriter` and a `ValidTracker` receiving its proofs in order. -/
private def WriterTrackerSynced
    {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (domain : Domain) (sk : PrivKey)
    (w : ValidWriter Commit Hash SymSeed)
    (t : ValidTracker ops domain (ops.pubOf sk)) : Prop :=
  (w.state.n = 0 ∧ t.active = none) ∨
   ∃ act,
     t.active = some act ∧
     act.seqId = ops.hashSeq w.state.kRoot ∧
     act.n = w.state.n ∧
     act.leaves = w.commits ∧
     act.stack.map (fun e => (e.peak, e.root, e.seed)) =
       w.state.stack.map (fun pr =>
         (pr.1, pr.2, deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.state.kRoot pr.1.h pr.1.p))

/-- When `curStack` carries the exact seeds derived from `kRoot`, `trackerMerge`
    always succeeds and produces the exact same peak, root, and remainder as `writerMerge`! -/
private theorem trackerMerge_matches_writerMerge
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq Seed]
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (kRoot : Seed)
    (wStack : List (Peak × Hash))
    (tStack : List (PeakState Hash Seed Sig))
    (hmatch : tStack.map (fun e => (e.peak, e.root, e.seed)) =
      wStack.map (fun pr =>
        (pr.1, pr.2, deriveSubseed ops.ggmLeft ops.ggmRight 64 0 kRoot pr.1.h pr.1.p)))
    (b : Peak) (x : Hash)
    (hvalid : ValidTiling 0 b.p (wStack.reverse.map Prod.fst))
    (hdec : StrictlyDecreasingHeights (wStack.reverse.map Prod.fst))
    (hal : b.Aligned)
    (hend_le : (writerMerge ops.hashNode wStack b x).1.endExcl ≤ 2 ^ 64) :
    let wm := writerMerge ops.hashNode wStack b x
    let ownPk := wm.1
    let ownRt := wm.2.1
    let wRem := wm.2.2.2
    let sOwn := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 kRoot ownPk.h ownPk.p
    ∃ tRem,
      trackerMerge ops.ggmLeft ops.ggmRight ops.hashNode ownPk sOwn tStack b x =
        some (ownPk, ownRt, tRem) ∧
      tRem.map (fun e => (e.peak, e.root, e.seed)) =
        wRem.map (fun pr =>
          (pr.1, pr.2, deriveSubseed ops.ggmLeft ops.ggmRight 64 0 kRoot pr.1.h pr.1.p)) := by
  have split_last_tiling : ∀ {pos r : Nat} {bs : List Peak} {last : Peak},
      ValidTiling pos r (bs ++ [last]) →
      last.size ≤ r ∧ last.p + last.size = pos + r ∧ last.Aligned ∧
      ValidTiling pos (r - last.size) bs := by
    intro pos r bs last ht
    induction bs generalizing pos r with
    | nil =>
      simp only [List.nil_append] at ht
      cases ht with
      | cons _ hp hal' hle hnil =>
        have hzero : ∀ {p' r' : Nat}, ValidTiling p' r' [] → r' = 0 := fun h => by cases h; rfl
        have hr0 := hzero hnil
        refine ⟨hle, by omega, hal', ?_⟩
        rw [hr0]; exact ValidTiling.nil pos
    | cons b₀ bs' ih =>
      simp only [List.cons_append] at ht
      cases ht with
      | cons _ hp₀ hal₀ hle₀ htail =>
        rcases ih htail with ⟨hlast_le, hlast_end, hlast_al, hvt'⟩
        refine ⟨by omega, by omega, hlast_al, ?_⟩
        refine ValidTiling.cons b₀ hp₀ hal₀ (by omega) ?_
        have hsub : r - last.size - b₀.size = r - b₀.size - last.size := by omega
        rw [hsub]; exact hvt'
  have dec_split_last : ∀ {bs : List Peak} {last : Peak},
      StrictlyDecreasingHeights (bs ++ [last]) →
      StrictlyDecreasingHeights bs ∧ (∀ b' ∈ bs, last.h < b'.h) := by
    intro bs last hd
    induction bs with
    | nil => exact ⟨StrictlyDecreasingHeights.nil, by intro _ h; cases h⟩
    | cons b₀ bs' ih =>
      cases bs' with
      | nil =>
        cases hd with
        | cons hlt _ =>
          refine ⟨StrictlyDecreasingHeights.single b₀, ?_⟩
          intro b' hb'; simp at hb'; subst hb'; exact hlt
      | cons b₁ bs'' =>
        cases hd with
        | cons hlt hrest =>
          rcases ih hrest with ⟨hd_rest, hall_rest⟩
          refine ⟨StrictlyDecreasingHeights.cons hlt hd_rest, ?_⟩
          intro b' hb'
          simp only [List.mem_cons] at hb'
          rcases hb' with rfl | hmem
          · have := hall_rest b₁ (List.mem_cons_self ..); omega
          · exact hall_rest b' (List.mem_cons.mpr hmem)
  induction wStack generalizing tStack b x with
  | nil =>
    cases tStack with
    | cons _ _ => simp at hmatch
    | nil =>
      exact ⟨[], rfl, rfl⟩
  | cons wTop wRest ih =>
    cases tStack with
    | nil => simp at hmatch
    | cons tTop tRest =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hmatch
      rcases hmatch with ⟨⟨hpk_t, hrt_t, hsd_t⟩, hrest_m⟩
      rcases wTop with ⟨topB, leftH⟩
      dsimp at hpk_t hrt_t hsd_t
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hvalid hdec
      rcases split_last_tiling hvalid with ⟨_, htop_end, htop_al, hvt_rest⟩
      rcases dec_split_last hdec with ⟨hdec_rest, hall_rest⟩
      dsimp only [writerMerge] at hend_le ⊢
      by_cases heq_h : topB.h = b.h
      · have hbeq_w : (topB.h == b.h) = true := beq_iff_eq.mpr heq_h
        have hbeq_t : (tTop.peak.h == b.h) = true := by rw [hpk_t]; exact hbeq_w
        simp only [hbeq_w, ↓reduceIte] at hend_le ⊢
        have htop_sz : topB.size = b.size := by dsimp [Peak.size]; rw [heq_h]
        have hnew_al : (⟨b.h + 1, topB.p⟩ : Peak).Aligned := by
          dsimp [Peak.Aligned, Peak.size]
          have hdiv_prefix : ∀ {p' r' : Nat} {bs' : List Peak},
              ValidTiling p' r' bs' → (∀ q ∈ bs', b.h + 1 ≤ q.h) →
              2 ^ (b.h + 1) ∣ p' → 2 ^ (b.h + 1) ∣ (p' + r') := by
            intro p' r' bs' hvt' hge' hdvd'
            induction hvt' with
            | nil _ => simpa using hdvd'
            | @cons p₀ r₀ c₀ tl₀ _ _ _ _ ihd =>
              have hc₀ : 2 ^ (b.h + 1) ∣ c₀.size :=
                Nat.pow_dvd_pow 2 (hge' c₀ (List.mem_cons_self ..))
              have := ihd (fun q hq => hge' q (List.mem_cons_of_mem _ hq)) (Nat.dvd_add hdvd' hc₀)
              have heq_add : p₀ + c₀.size + (r₀ - c₀.size) = p₀ + r₀ := by omega
              rwa [heq_add] at this
          have hdiv_r := hdiv_prefix hvt_rest
            (fun q hq => by have := hall_rest q hq; omega) (Nat.dvd_zero _)
          have htop_p_eq : 0 + (b.p - topB.size) = topB.p := by omega
          rwa [htop_p_eq] at hdiv_r
        have hvt_rest' : ValidTiling 0 (⟨b.h + 1, topB.p⟩ : Peak).p (wRest.reverse.map Prod.fst) := by
          dsimp; have : b.p - topB.size = topB.p := by omega
          rwa [← this]
        let recRes := writerMerge ops.hashNode wRest ⟨b.h + 1, topB.p⟩ (ops.hashNode leftH x)
        have hspec_rec := writerMerge_spec ops.hashNode wRest ⟨b.h + 1, topB.p⟩
          (ops.hashNode leftH x) hvt_rest' hdec_rest hnew_al
        rcases hspec_rec with ⟨hpk_al, hpk_end, _, _, hvt_sibs, _, hev_out⟩
        change recRes.1.endExcl ≤ 2 ^ 64 at hend_le
        have hpk_h_le_64 : recRes.1.h ≤ 64 := by
          refine Classical.byContradiction fun hgt => ?_
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 65 ≤ recRes.1.h)
          dsimp [Peak.endExcl, Peak.size] at hend_le; omega
        have hnew_in_pk : Peak.SubsetOf ⟨b.h + 1, topB.p⟩ recRes.1 := by
          have hmem_new : (⟨b.h + 1, topB.p⟩, ops.hashNode leftH x) ∈
              recRes.2.2.1 ++ [(⟨b.h + 1, topB.p⟩, ops.hashNode leftH x)] :=
            List.mem_append_right _ (List.mem_singleton.mpr rfl)
          have hvt_all := hev_out.validTiling hpk_al
          have hbnd := hvt_all.mem_bounds (List.mem_map_of_mem (f := Prod.fst) hmem_new)
          dsimp [Peak.SubsetOf]; exact hbnd.2
        have htop_in_pk : Peak.SubsetOf topB recRes.1 := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hnew_in_pk htop_sz ⊢
          rw [Nat.pow_succ] at hnew_in_pk; omega
        have htop_h_le : topB.h ≤ recRes.1.h := by
          refine Classical.byContradiction fun hgt => ?_
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : recRes.1.h + 1 ≤ topB.h)
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at htop_in_pk
          rw [Nat.pow_succ] at this
          have := Nat.two_pow_pos recRes.1.h; omega
        have hpk_sub_64 : Peak.SubsetOf recRes.1 ⟨64, 0⟩ := by
          dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hend_le ⊢; omega
        have htrans := deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨64, 0⟩ recRes.1 topB kRoot
          (Nat.dvd_zero _) hpk_al htop_h_le hpk_h_le_64 htop_in_pk hpk_sub_64
        have hseed_chk : (tTop.seed == deriveSubseed ops.ggmLeft ops.ggmRight
            recRes.1.h recRes.1.p
            (deriveSubseed ops.ggmLeft ops.ggmRight 64 0 kRoot recRes.1.h recRes.1.p)
            tTop.peak.h tTop.peak.p) = true := by
          rw [hsd_t, hpk_t, htrans]; exact beq_self_eq_true _
        dsimp only [trackerMerge]
        rw [hbeq_t]
        simp only [↓reduceIte]
        change (∃ tRem, (if (tTop.seed == _) = true then _ else none) = _ ∧ _)
        rw [hseed_chk]
        simp only [↓reduceIte, hpk_t, hrt_t]
        exact ih tRest hrest_m ⟨b.h + 1, topB.p⟩ (ops.hashNode leftH x) hvt_rest' hdec_rest hnew_al hend_le
      · have hbeq_w : (topB.h == b.h) = false := beq_false_of_ne heq_h
        have hbeq_t : (tTop.peak.h == b.h) = false := by rw [hpk_t]; exact hbeq_w
        simp only [hbeq_w, Bool.false_eq_true, ↓reduceIte]
        dsimp only [trackerMerge]
        rw [hbeq_t]
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨tTop :: tRest, rfl, ?_⟩
        simp [hpk_t, hrt_t, hsd_t, hrest_m]

/-- One sequential `sign` + `ingest` step preserves `WriterTrackerSynced`! -/
private theorem synced_step_advances
    {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash]
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey)
    (w : ValidWriter Commit Hash SymSeed)
    (t : ValidTracker ops domain (ops.pubOf sk))
    (hsync : WriterTrackerSynced ops domain sk w t)
    (c : Commit)
    (hbound : w.state.n + 1 < 2 ^ 64) :
    let (w', proof) := validWriterSign ops domain sk w c
    ∃ t',
      validTrackerIngest ops t proof = .compacted t' ∧
      WriterTrackerSynced ops domain sk w' t' := by
  have hstate := hsync
  have hpush_v := writerPushLeaf_verifies ops hlawful domain sk (ops.hashSeq w.state.kRoot)
    w.state c hbound w.h_peaks
  dsimp only [validWriterSign, writerPushLeaf] at hpush_v ⊢
  let salt := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.state.kRoot 0 w.state.n
  let leafHash := ops.hashLeaf c salt
  let wm := writerMerge ops.hashNode w.state.stack ⟨0, w.state.n⟩ leafHash
  let ownPeak := wm.1
  let ownRoot := wm.2.1
  let sibs := wm.2.2.1
  let rem := wm.2.2.2
  let seqId := ops.hashSeq w.state.kRoot
  let proof := mkLoosePeakProof ops domain sk seqId w.state.kRoot ownPeak ownRoot sibs c
  have hv_ok : verifyProof ops domain proof id = true := hpush_v.2.2
  -- Show `verifyProofDetail ops domain proof id = some (ownRoot, rev)`!
  have hm_spec := writerMerge_spec ops.hashNode w.state.stack ⟨0, w.state.n⟩ leafHash
    (w.h_peaks ▸ cover_validTiling 0 w.state.n)
    (w.h_peaks ▸ peaks_decreasing w.state.n)
    ⟨w.state.n, by simp [Peak.size]⟩
  rcases hm_spec with ⟨hpk_al, hpk_end, _, _, hvt_sibs, hdec_sibs, hev_out⟩
  change ownPeak.Aligned at hpk_al
  change ownPeak.endExcl = w.state.n + 1 at hpk_end
  have hpk_sz_pos : 0 < 2 ^ ownPeak.h := Nat.two_pow_pos ownPeak.h
  have hproof_props : proof.author = ops.pubOf sk ∧ proof.seqId = seqId ∧
      proof.height = ownPeak.h ∧ proof.start = ownPeak.p ∧
      proof.entries = [c] ∧
      proof.seeds = [deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.state.kRoot ownPeak.h ownPeak.p] ∧
      proof.signature = ops.sign sk (ops.hashSign domain ownRoot seqId ownPeak.h ownPeak.p) ∧
      isLooseFormBool proof = true := by
    dsimp [proof, mkLoosePeakProof, isLooseFormBool]
    by_cases hh0 : ownPeak.h = 0
    · simp [hh0]
    · have hbeq : (ownPeak.h == 0) = false := beq_false_of_ne hh0
      have hpos : 0 < ownPeak.h := Nat.pos_of_ne_zero hh0
      simp [hbeq, hpos]
  rcases hproof_props with ⟨hp_auth, hp_seq, hp_h, hp_st, hp_ent, hp_sd, hp_sig, hp_loose⟩
  have hdet_root : ∃ rev, verifyProofDetail ops domain proof id = some (ownRoot, rev) := by
    unfold verifyProof at hv_ok
    cases hdet : verifyProofDetail ops domain proof id with
    | none => simp [hdet] at hv_ok
    | some rr =>
      rcases rr with ⟨rt', rev'⟩
      have hrt_eq : rt' = ownRoot := by
        unfold verifyProofDetail at hdet
        split at hdet; · cases hdet
        dsimp only [proof, mkLoosePeakProof] at hdet
        by_cases hh0 : ownPeak.h = 0
        · simp only [beq_iff_eq.mpr hh0, ↓reduceIte] at hdet
          have hwn_eq : ownPeak.p = w.state.n := by
            dsimp [Peak.endExcl, Peak.size] at hpk_end; rw [hh0] at hpk_end; simp at hpk_end; omega
          change ValidTiling ownPeak.p (ownPeak.size - (⟨0, w.state.n⟩ : Peak).size) (sibs.map Prod.fst) at hvt_sibs
          have hsibs_nil : sibs = [] := by
            dsimp [Peak.size] at hvt_sibs; rw [hh0] at hvt_sibs; simp at hvt_sibs
            cases hsibs : sibs with
            | nil => rfl
            | cons s _ => rw [hsibs] at hvt_sibs; cases hvt_sibs with | cons _ _ _ hle _ => have := s.1.size_pos; omega
          have hown_leaf : ownRoot = leafHash := by
            change TilingEval ops.hashNode ownPeak.h ownPeak.p (sibs ++ [(⟨0, w.state.n⟩, leafHash)]) ownRoot at hev_out
            rw [hsibs_nil, List.nil_append] at hev_out
            have hsingle : ∀ {hx Px : Nat} {bh : Peak × Hash} {rx : Hash},
                TilingEval ops.hashNode hx Px [bh] rx → rx = bh.2 := by
              intro hx Px bh rx h
              generalize hbs : [bh] = bs_all at h
              induction h with
              | single _ _ _ => injection hbs with h1; rw [h1]
              | split h1 h2 _ _ =>
                exfalso
                have hne : ∀ {ha Pa : Nat} {ba : List (Peak × Hash)} {ra : Hash},
                    TilingEval ops.hashNode ha Pa ba ra → 1 ≤ ba.length := by
                  intro ha Pa ba ra h'; induction h' with
                  | single _ _ _ => exact Nat.le_refl 1
                  | split _ _ _ _ => simp; omega
                have := hne h1; have := hne h2; have := congrArg List.length hbs; simp at this; omega
            exact hsingle hev_out
          have hcov1 : cover ownPeak.p 1 = [⟨0, ownPeak.p⟩] :=
            cover_aligned_block ⟨0, ownPeak.p⟩ ⟨ownPeak.p, by simp [Peak.size]⟩
          have hpk_sub_64 : Peak.SubsetOf ownPeak ⟨64, 0⟩ := by
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hpk_end ⊢; omega
          have hleaf_sub_pk : Peak.SubsetOf ⟨0, w.state.n⟩ ownPeak := by
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hpk_end ⊢; omega
          have hsalt_tr := deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨64, 0⟩ ownPeak ⟨0, w.state.n⟩
            w.state.kRoot (Nat.dvd_zero _) hpk_al (Nat.zero_le _) (show ownPeak.h ≤ 64 by omega)
            hleaf_sub_pk hpk_sub_64
          dsimp at hsalt_tr
          dsimp [expandRuns, parseRuns, obtainBlockSeeds] at hdet
          rw [hcov1] at hdet
          simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
            expandBlockSeeds, streamBlockSalts, List.append_nil, unitBlocks, feedBlocks, pushAndMerge] at hdet
          split at hdet
          · injection hdet with hp_eq
            have h1 := (Prod.mk.inj hp_eq).1.symm
            rw [h1, hown_leaf]
            dsimp [leafHash, salt]
            congr 1
            rw [← hsalt_tr, hh0, hwn_eq]
          · cases hdet
        · simp only [beq_false_of_ne hh0, Bool.false_eq_true, ↓reduceIte] at hdet
          have hdiv_cov : ∀ k, 2 ^ k ≤ 2 ^ ownPeak.h - 1 → 2 ^ k ∣ ownPeak.p := by
            intro k hk
            have hk_le : k ≤ ownPeak.h := by
              refine Classical.byContradiction fun hgt => ?_
              have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : ownPeak.h ≤ k)
              omega
            exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk_le) hpk_al
          change ValidTiling ownPeak.p (ownPeak.size - (⟨0, w.state.n⟩ : Peak).size) (sibs.map Prod.fst) at hvt_sibs
          change StrictlyDecreasingHeights (sibs.map Prod.fst) at hdec_sibs
          have hsibs_eq_cov : sibs.map Prod.fst = cover ownPeak.p (2 ^ ownPeak.h - 1) := by
            dsimp [Peak.size] at hvt_sibs
            exact validTiling_decreasing_unique hvt_sibs (cover_validTiling ownPeak.p (2 ^ ownPeak.h - 1))
              hdec_sibs (cover_zero_decreasing ownPeak.p (2 ^ ownPeak.h - 1) hdiv_cov)
          have hpos_wn : ownPeak.p + (2 ^ ownPeak.h - 1) = w.state.n := by
            dsimp [Peak.endExcl, Peak.size] at hpk_end; omega
          have hcov1 : cover w.state.n 1 = [⟨0, w.state.n⟩] :=
            cover_aligned_block ⟨0, w.state.n⟩ ⟨w.state.n, by simp [Peak.size]⟩
          have hpk_h_lt : ownPeak.h < 64 := by
            refine Classical.byContradiction fun hge => ?_
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 ≤ ownPeak.h)
            dsimp [Peak.endExcl, Peak.size] at hpk_end; omega
          have hpk_sub_64 : Peak.SubsetOf ownPeak ⟨64, 0⟩ := by
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hpk_end ⊢; omega
          have hleaf_sub_pk : Peak.SubsetOf ⟨0, w.state.n⟩ ownPeak := by
            dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hpk_end ⊢; omega
          have hsalt_tr := deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨64, 0⟩ ownPeak ⟨0, w.state.n⟩
            w.state.kRoot (Nat.dvd_zero _) hpk_al (Nat.zero_le _) (show ownPeak.h ≤ 64 by omega)
            hleaf_sub_pk hpk_sub_64
          dsimp at hsalt_tr
          dsimp [expandRuns, Bool.not, parseRuns] at hdet
          rw [← hsibs_eq_cov] at hdet
          have hnot_lt : ¬ ((sibs.map Prod.snd).length < (sibs.map Prod.fst).length) := by simp
          simp only [hnot_lt, ↓reduceIte, hpos_wn, hcov1, obtainBlockSeeds, List.map_cons,
            List.map_nil, List.zip_cons_cons, List.zip_nil_right, expandBlockSeeds, streamBlockSalts,
            List.append_nil, List.drop_succ_cons, List.drop_zero, unitBlocks] at hdet
          rw [hsalt_tr, List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp)] at hdet
          simp only [List.isEmpty_nil, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hdet
          have hzip_sibs : ∀ (xs : List (Peak × Hash)), (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
            intro xs; induction xs with | nil => rfl | cons q qs ihs => simp [ihs]
          rw [hzip_sibs sibs] at hdet
          change TilingEval ops.hashNode ownPeak.h ownPeak.p (sibs ++ [(⟨0, w.state.n⟩, leafHash)]) ownRoot at hev_out
          have hfeed := hev_out.feedBlocks_eq ops.hashNode [] (by intro _ h; cases h)
          dsimp [pushAndMerge] at hfeed
          simp only [List.map_append, List.map_cons, List.map_nil] at hfeed hdet
          rw [hfeed] at hdet
          dsimp only at hdet
          split at hdet
          · injection hdet with hp_eq; exact (Prod.mk.inj hp_eq).1.symm
          · cases hdet
      subst hrt_eq
      exact ⟨rev', rfl⟩
  rcases hdet_root with ⟨rev, hdet⟩
  -- Check `validTrackerIngest` conditions via `trackerMerge_matches_writerMerge`!
  let sOwn := deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.state.kRoot ownPeak.h ownPeak.p
  have hcur_match :
      (match t.active with | none => 0 | some act => act.n) = w.state.n ∧
      (match t.active with | none => true | some act => proof.seqId == act.seqId) = true ∧
      t.commits = w.commits ∧
      ((match t.active with | none => ([] : List (PeakState Hash SymSeed Sig)) | some act => act.stack).map
        (fun (e : PeakState Hash SymSeed Sig) => (e.peak, e.root, e.seed))) =
        w.state.stack.map (fun pr =>
          (pr.1, pr.2, deriveSubseed ops.ggmLeft ops.ggmRight 64 0 w.state.kRoot pr.1.h pr.1.p)) := by
    rcases hstate with ⟨hn0, hnone⟩ | ⟨act, hsome, hseq_a, hn_a, hlv_a, hst_a⟩
    · rw [hnone]
      have hstack_nil : w.state.stack = [] := by
        have hp0 := w.h_peaks
        rw [hn0] at hp0
        have hc0 : peaks 0 = [] := by rw [peaks, cover.eq_def]; simp
        rw [hc0] at hp0
        cases hs : w.state.stack.reverse with
        | nil => exact List.reverse_eq_nil_iff.mp hs
        | cons _ _ => rw [hs] at hp0; simp at hp0
      have hcomm_nil : w.commits = [] := by
        have hl := w.h_len; rw [hn0] at hl; exact List.eq_nil_of_length_eq_zero hl
      simp [ValidTracker.commits, hnone, hn0, hstack_nil, hcomm_nil]
    · refine ⟨by simp [hsome, hn_a], by simp [hsome, hp_seq, seqId, hseq_a],
              by simp [ValidTracker.commits, hsome, hlv_a], ?_⟩
      simp only [hsome]
      exact hst_a
  rcases hcur_match with ⟨hcurN_eq, hseqOk_eq, hcomm_eq, hstack_m⟩
  have hpk_h_lt : ownPeak.h < 64 := by
    refine Classical.byContradiction fun hge => ?_
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 ≤ ownPeak.h)
    dsimp [Peak.endExcl, Peak.size] at hpk_end; omega
  have hpk_sub_64 : Peak.SubsetOf ownPeak ⟨64, 0⟩ := by
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hpk_end ⊢; omega
  have hleaf_sub_pk : Peak.SubsetOf ⟨0, w.state.n⟩ ownPeak := by
    dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hpk_end ⊢; omega
  have hsalt_eq : deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sOwn 0
      (match t.active with | none => 0 | some act => act.n) = salt := by
    rw [hp_h, hp_st, hcurN_eq]
    exact deriveSubseed_trans ops.ggmLeft ops.ggmRight ⟨64, 0⟩ ownPeak ⟨0, w.state.n⟩
      w.state.kRoot (Nat.dvd_zero _) hpk_al (Nat.zero_le _) (show ownPeak.h ≤ 64 by omega)
      hleaf_sub_pk hpk_sub_64
  rcases trackerMerge_matches_writerMerge ops w.state.kRoot w.state.stack
      (match t.active with | none => [] | some act => act.stack) hstack_m
      ⟨0, w.state.n⟩ leafHash
      (w.h_peaks ▸ cover_validTiling 0 w.state.n)
      (w.h_peaks ▸ peaks_decreasing w.state.n)
      ⟨w.state.n, by simp [Peak.size]⟩
      (by change ownPeak.endExcl ≤ 2 ^ 64; omega) with ⟨tRem, htm, htRem_m⟩
  have hk_eq : (match t.active with | none => 0 | some act => act.n) =
      proof.start + 2 ^ proof.height - 1 := by
    rw [hcurN_eq, hp_h, hp_st]; dsimp [Peak.endExcl, Peak.size] at hpk_end; omega
  have hpk_eq_p : (⟨proof.height, proof.start⟩ : Peak) = ownPeak := by
    rcases ownPeak with ⟨oh, op⟩; rw [hp_h, hp_st]
  have htm' : trackerMerge ops.ggmLeft ops.ggmRight ops.hashNode ⟨proof.height, proof.start⟩ sOwn
      (match t.active with | none => [] | some act => act.stack)
      ⟨0, match t.active with | none => 0 | some act => act.n⟩
      (ops.hashLeaf c (deriveSubseed ops.ggmLeft ops.ggmRight proof.height proof.start sOwn 0
        (match t.active with | none => 0 | some act => act.n))) =
      some (⟨proof.height, proof.start⟩, ownRoot, tRem) := by
    rw [hsalt_eq, hcurN_eq, hpk_eq_p]
    exact htm
  -- Unfold `validTrackerIngest` and step cleanly using `split`!
  have hingest : ∃ t' act',
      validTrackerIngest ops t proof = .compacted t' ∧
      t'.active = some act' ∧
      act'.seqId = proof.seqId ∧
      act'.n = (match t.active with | none => 0 | some act => act.n) + 1 ∧
      act'.leaves = t.commits ++ [c] ∧
      act'.stack = ⟨⟨proof.height, proof.start⟩, ownRoot, sOwn, proof.signature⟩ :: tRem := by
    unfold validTrackerIngest
    split
    · next hbad => rw [hp_auth, hp_loose] at hbad; simp at hbad
    · split
      · next hnone => rw [hdet] at hnone; cases hnone
      · next rt1 rev1 hsome =>
        rw [hdet] at hsome; injection hsome with hp1
        rcases Prod.mk.inj hp1 with ⟨rfl, rfl⟩
        rw [hp_ent, hp_sd]
        dsimp only
        split
        · next hbad_s =>
          cases hta : t.active <;> simp [hta] at hseqOk_eq hk_eq hbad_s
          · omega
          · rcases hbad_s with h1 | h2
            · exact False.elim (h1 hseqOk_eq)
            · exact False.elim (h2 hk_eq)
        · dsimp only [sOwn] at htm'
          split
          · next hnone_m =>
            cases hta : t.active <;> simp only [hta] at htm' hnone_m
            · rw [htm'] at hnone_m; cases hnone_m
            · rw [htm'] at hnone_m; cases hnone_m
          · next pk1 rt_c rem1 hsome_m =>
            have hp2 : some (({ h := proof.height, p := proof.start } : Peak), ownRoot, tRem) =
                some (pk1, rt_c, rem1) := by
              cases hta : t.active <;> simp only [hta] at htm' hsome_m <;> exact htm'.symm.trans hsome_m
            injection hp2 with hp2'
            rcases Prod.mk.inj hp2' with ⟨rfl, hp3⟩
            rcases Prod.mk.inj hp3 with ⟨rfl, rfl⟩
            split
            · exact ⟨_, _, rfl, rfl, rfl, (by dsimp only; cases t.active <;> rfl), rfl, rfl⟩
            · next hbad_c => simp at hbad_c
  rcases hingest with ⟨t', act', hing, ht_act, ha_seq, ha_n, ha_lv, ha_st⟩
  refine ⟨t', hing, Or.inr ⟨act', ht_act, ?_, ?_, ?_, ?_⟩⟩
  · rw [ha_seq, hp_seq]
  · rw [ha_n, hcurN_eq]
  · rw [ha_lv, hcomm_eq]
  · rw [ha_st, hpk_eq_p, List.map_cons, htRem_m]
    exact congrArg (· :: _) (Prod.ext rfl (Prod.ext rfl rfl))

private theorem streamSession_go_synced
    {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash]
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey)
    (w : ValidWriter Commit Hash SymSeed)
    (t : ValidTracker ops domain (ops.pubOf sk))
    (hsync : WriterTrackerSynced ops domain sk w t)
    (cs : List Commit)
    (hbound : w.state.n + cs.length < 2 ^ 64) :
    ∃ finalT,
      Spec.Scheme.streamSession.go (twinPeaksScheme ops) domain sk w t cs = some finalT ∧
      finalT.commits = w.commits ++ cs := by
  induction cs generalizing w t with
  | nil =>
    refine ⟨t, rfl, ?_⟩
    rw [List.append_nil]
    rcases hsync with ⟨hn0, hnone⟩ | ⟨act, hsome, _, _, hlv, _⟩
    · have hl := w.h_len; rw [hn0] at hl
      simp [ValidTracker.commits, hnone, List.eq_nil_of_length_eq_zero hl]
    · simp [ValidTracker.commits, hsome, hlv]
  | cons c cs' ih =>
    simp only [List.length_cons] at hbound
    rcases synced_step_advances ops hlawful domain sk w t hsync c (by omega) with
      ⟨t', hing, hsync'⟩
    have hing' : validTrackerIngest ops t (validWriterSign ops domain sk w c).2 = .compacted t' := hing
    dsimp only [Spec.Scheme.streamSession.go, twinPeaksScheme]
    rw [hing']
    have hwn' : (validWriterSign ops domain sk w c).1.state.n = w.state.n + 1 := rfl
    have hwc' : (validWriterSign ops domain sk w c).1.commits = w.commits ++ [c] := rfl
    rcases ih (validWriterSign ops domain sk w c).1 t' hsync' (by rw [hwn']; omega) with
      ⟨finalT, hgo, hfin_c⟩
    exact ⟨finalT, hgo, hfin_c.trans (by rw [hwc', List.append_assoc]; rfl)⟩

private theorem sliceByCommit_empty_of_verified
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × Seed))
    (hv : verifyProofDetail ops domain proof id = some (root, rev))
    (keep : Commit → Bool) (redact : Bool)
    (hempty : (rev.map fun x => x.2.1).filter keep = []) :
    sliceByCommit ops proof keep redact = none := by
  have hfilt_eq := keepIdxForProof_filter_eq ops domain proof root rev hv keep
  have hrev_filt_nil : rev.filter (fun tr => keepIdxForProof proof keep tr.1) = [] := by
    rw [hfilt_eq]
    have hm := filter_map_snd_fst rev keep
    rw [hempty] at hm
    cases hf : rev.filter (fun tr => keep tr.2.1) with
    | nil => rfl
    | cons _ _ => rw [hf] at hm; simp at hm
  unfold sliceByCommit sliceProof
  have hv_copy := hv
  unfold verifyProofDetail at hv_copy
  cases hhdr : headerChecksOk ops proof with
  | false =>
    -- Even if `sliceProof` doesn't check `headerChecksOk`, wait: `hv` guarantees `hhdr = true`!
    simp [hhdr] at hv_copy
  | true =>
    have hrun_pos : ∀ r ∈ expandRuns proof.firstHidden proof.runLengths, 1 ≤ r.2 := by
      unfold headerChecksOk at hhdr
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hhdr
      have hls := hhdr.1.1.2
      have hgo : ∀ (b : Bool) (ls : List Nat), (∀ c ∈ ls, 1 ≤ c) → ∀ r ∈ expandRuns b ls, 1 ≤ r.2 := by
        intro b ls hl
        induction ls generalizing b with
        | nil => intro _ h; cases h
        | cons x xs ih =>
          intro r hr; simp only [expandRuns, List.mem_cons] at hr
          rcases hr with rfl | ht
          · exact hl x (List.mem_cons_self ..)
          · exact ih (!b) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) r ht
      exact hgo proof.firstHidden proof.runLengths hls
    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv_copy
    dsimp only at hv_copy ⊢
    split at hv_copy
    · cases hv_copy
    · next wr isd hsome =>
      split
      · rfl
      · next wr2 isd2 hsome2 =>
        have hpair_w : (wr, isd) = (wr2, isd2) := by
          have h1 : some (wr, isd) = some (wr2, isd2) := hsome.symm.trans hsome2
          injection h1
        rcases Prod.mk.inj hpair_w with ⟨rfl, rfl⟩
        cases hp : parseRuns ops id proof.height proof.start wr proof.start
            (expandRuns proof.firstHidden proof.runLengths) isd proof.hashes proof.entries with
        | none => rfl
        | some parsed =>
          rw [hp] at hv_copy; dsimp only at hv_copy
          split at hv_copy; · cases hv_copy
          cases hfb : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
          | nil => rw [hfb] at hv_copy; cases hv_copy
          | cons top rest =>
            cases rest with
            | cons _ _ => rw [hfb] at hv_copy; cases hv_copy
            | nil =>
              rw [hfb] at hv_copy; dsimp only at hv_copy
              split at hv_copy
              · injection hv_copy with hpair
                have hrev_eq := (Prod.mk.inj hpair).2
                subst hrev_eq
                rcases sliceRunsRaw_of_parseRuns ops id proof.height proof.start wr
                    (keepIdxForProof proof keep) proof.start
                    (expandRuns proof.firstHidden proof.runLengths) isd
                    proof.hashes proof.entries parsed hrun_pos hp with
                  ⟨rawSegs, entries', hraw, _, _, _, hent_eq, _, _, _⟩
                rw [hraw]
                rw [hrev_filt_nil] at hent_eq
                simp [hent_eq]
              · cases hv_copy

private theorem fallbackRedacted_spec
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × Seed)) (c : Commit)
    (hv : verifyProofDetail ops domain proof id = some (root, rev))
    (hrev_c : rev.map (fun x => x.2.1) = [c]) :
    let fb := fallbackRedacted ops proof
    fb.wideSeeds = false ∧
    fb.author = proof.author ∧
    ∃ rtF revF,
      verifyProofDetail ops domain fb id = some (rtF, revF) ∧
      revF.map (fun x => x.2.1) = [c] := by
  unfold fallbackRedacted
  by_cases hl : isLooseFormBool proof = true
  · simp only [hl, ↓reduceIte]
    have hloose := (isLooseFormBool_iff proof).mp hl
    have hv_b : verifyProof ops domain proof id = true := by unfold verifyProof; simp [hv]
    rcases convertLooseToFallback_verifies ops domain proof hloose id hv_b with ⟨hwf, hvf⟩
    unfold verifyProof at hvf
    cases hdet_f : verifyProofDetail ops domain (convertLooseToFallback ops proof) id with
    | none => simp [hdet_f] at hvf
    | some rf =>
      rcases rf with ⟨rtF, revF⟩
      have hent_p := (verifyProofDetail_entries ops domain proof root rev hv).1
      have hent_f := (verifyProofDetail_entries ops domain (convertLooseToFallback ops proof) rtF revF hdet_f).1
      have hf_ent : (convertLooseToFallback ops proof).entries = proof.entries := rfl
      refine ⟨hwf, rfl, rtF, revF, rfl, ?_⟩
      rw [hent_f, hf_ent, ← hent_p, hrev_c]
  · have hlf : isLooseFormBool proof = false := Bool.eq_false_iff.mpr hl
    simp only [hlf, Bool.false_eq_true, ↓reduceIte]
    have hfilt_eq := keepIdxForProof_filter_eq ops domain proof root rev hv (fun _ => true)
    have hfilt_true : rev.filter (fun _ => true) = rev :=
      List.filter_eq_self.mpr fun _ _ => rfl
    have hrev_ne : (rev.filter fun tr => keepIdxForProof proof (fun _ => true) tr.1).isEmpty = false := by
      rw [hfilt_eq, hfilt_true]
      cases hr : rev with
      | nil => rw [hr] at hrev_c; simp at hrev_c
      | cons _ _ => rfl
    rcases sliceProof_verifies ops domain proof id root rev hv
        (keepIdxForProof proof (fun _ => true)) true hrev_ne with
      ⟨out, rb, hs, hv_out⟩
    have hhdr_s := sliceProof_header ops proof out id _ true rb hs
    have hsc : sliceByCommit ops proof (fun _ => true) true = some out := by
      unfold sliceByCommit; simp [hs]
    rw [hsc]
    dsimp only
    rw [hfilt_eq, hfilt_true] at hv_out
    exact ⟨by simp [hhdr_s.2.2.2.2.2.1], hhdr_s.1, root, rev, hv_out, hrev_c⟩

private theorem take_add_drop {α : Type} (xs : List α) (a b : Nat) :
    xs.take a ++ (xs.drop a).take b = xs.take (a + b) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs' ih =>
    cases a with
    | zero => simp
    | succ a' =>
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, Nat.succ_add]
      exact congrArg (x :: ·) (ih a')


/-! ## 7. Main Refinement Theorems -/

/-- **End-to-End Refinement Theorem:**
    Under standard cryptographic soundness (`LawfulCrypto`, `SoundCrypto`) and
    symbolic GGM domain separation (`ggmLeft = SymSeed.left`, `ggmRight = SymSeed.right`),
    `twinPeaksScheme` satisfies every requirement in `Spec.SatisfiesSpec`. -/
theorem twinPeaks_satisfies_spec {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash]
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedPool : List (SignedPeak Domain Commit SymSeed SeqId PubKey))
    (hsound : SoundCrypto ops signedPool) :
    Spec.SatisfiesSpec (twinPeaksScheme ops) (signedPool.map signedPeakToBatch) where

  unforgeable := by
    intro domain proof author commits hauth_v
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof
    dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth_v
    cases hdet : verifyProofDetail ops domain proof id with
    | none => simp [hdet] at hauth_v
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth_v
      rcases hauth_v with ⟨hauth_eq, hcomm_eq⟩
      subst hauth_eq hcomm_eq
      rcases verifyProofDetail_entries ops domain proof root rev hdet with ⟨hent_eq, hent_ne⟩
      have hcomm_ne : rev.map (fun x => x.2.1) ≠ [] := hent_eq ▸ hent_ne
      rcases verifyProof_sound ops signedPool hsound domain proof id root rev hdet with
        ⟨sm, hsm_mem, hdom, hsm_auth, _, hh, hst, hrev_spec⟩
      have hdet_copy := hdet
      unfold verifyProofDetail at hdet_copy
      split at hdet_copy; · cases hdet_copy
      next hnot_hdr =>
        have hhdr : headerChecksOk ops proof = true := by
          cases hb : headerChecksOk ops proof <;> simp [hb] at hnot_hdr <;> rfl
        rcases headerChecksOk_unpack ops proof hhdr with ⟨_, _, _, _, hsum⟩
        dsimp only at hdet_copy
        split at hdet_copy; · cases hdet_copy
        next wr isd _ =>
          cases hp : parseRuns ops id proof.height proof.start wr proof.start
              (expandRuns proof.firstHidden proof.runLengths) isd proof.hashes proof.entries with
          | none => rw [hp] at hdet_copy; cases hdet_copy
          | some parsed =>
            rw [hp] at hdet_copy; dsimp only at hdet_copy
            split at hdet_copy; · cases hdet_copy
            cases hfb : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
            | nil => rw [hfb] at hdet_copy; cases hdet_copy
            | cons top rest =>
              cases rest with
              | cons _ _ => rw [hfb] at hdet_copy; cases hdet_copy
              | nil =>
                rw [hfb] at hdet_copy; dsimp only at hdet_copy
                split at hdet_copy
                · injection hdet_copy with hpair
                  have hrev_eq := (Prod.mk.inj hpair).2
                  subst hrev_eq
                  have hsub := parseRuns_revealed_sublist ops proof.height proof.start wr
                    proof.start (expandRuns proof.firstHidden proof.runLengths) isd
                    proof.hashes proof.entries parsed sm.digests hp
                    (fun idx cm salt hm => (hrev_spec idx cm salt hm).1)
                  have hfold : (expandRuns proof.firstHidden proof.runLengths).foldr
                      (fun rc acc => rc.2 + acc) 0 = 2 ^ sm.height := by
                    rw [sumLengths_expandRuns, hsum, hh]
                  rw [hfold, ← hst] at hsub
                  refine ⟨hcomm_ne, signedPeakToBatch sm, List.mem_map_of_mem hsm_mem,
                    hdom, hsm_auth, ?_⟩
                  change (parsed.revealed.map fun x => x.2.1).Sublist
                    ((signedPeakToBatch sm).entries.map Prod.fst)
                  dsimp [signedPeakToBatch]
                  rw [List.map_map]
                  exact hsub
                · cases hdet_copy

  newWriter_empty := fun _ => rfl

  sign_complete := by
    intro domain sk writer c hbound
    change ValidWriter Commit Hash SymSeed at writer
    dsimp [twinPeaksScheme, Spec.Scheme.Authenticates] at hbound ⊢
    rw [writer.h_len] at hbound
    have hpush := writerPushLeaf_verifies ops hlawful domain sk
      (ops.hashSeq writer.state.kRoot) writer.state c hbound writer.h_peaks
    dsimp [validWriterSign, writerPushLeaf] at hpush ⊢
    rcases hpush with ⟨_, _, hv⟩
    unfold verifyProof at hv
    let proof := mkLoosePeakProof ops domain sk (ops.hashSeq writer.state.kRoot) writer.state.kRoot
      (writerMerge ops.hashNode writer.state.stack ⟨0, writer.state.n⟩
        (ops.hashLeaf c (deriveSubseed ops.ggmLeft ops.ggmRight 64 0 writer.state.kRoot 0 writer.state.n))).1
      (writerMerge ops.hashNode writer.state.stack ⟨0, writer.state.n⟩
        (ops.hashLeaf c (deriveSubseed ops.ggmLeft ops.ggmRight 64 0 writer.state.kRoot 0 writer.state.n))).2.1
      (writerMerge ops.hashNode writer.state.stack ⟨0, writer.state.n⟩
        (ops.hashLeaf c (deriveSubseed ops.ggmLeft ops.ggmRight 64 0 writer.state.kRoot 0 writer.state.n))).2.2.1 c
    change (verifyProofDetail ops domain proof id).isSome = true at hv
    refine ⟨rfl, ?_⟩
    cases hdet : verifyProofDetail ops domain proof id with
    | none => simp [hdet] at hv
    | some rr =>
      rcases rr with ⟨rt, rev⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      have hent := (verifyProofDetail_entries ops domain proof rt rev hdet).1
      have hp_auth : proof.author = ops.pubOf sk := by
        dsimp [proof, mkLoosePeakProof]; split <;> rfl
      have hp_ent : proof.entries = [c] := by
        dsimp [proof, mkLoosePeakProof]; split <;> rfl
      exact ⟨hp_auth, hent.trans hp_ent⟩

  newTracker_empty := fun _ _ => rfl

  in_order_compacts := by
    intro domain sk seed commits hbound
    dsimp [Spec.Scheme.streamSession]
    have hsync0 : WriterTrackerSynced ops domain sk (mkValidWriter seed) ⟨none⟩ :=
      Or.inl ⟨rfl, rfl⟩
    rcases streamSession_go_synced ops hlawful domain sk (mkValidWriter seed)
        ⟨none⟩ hsync0 commits (by simpa [mkValidWriter] using hbound) with
      ⟨tracker, hgo, hcomm⟩
    exact ⟨tracker, hgo, hcomm⟩

  ingest_nonblocking := by
    intro domain author tracker proof c hauth_v
    change ValidTracker ops domain author at tracker
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof
    dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth_v ⊢
    cases hdet0 : verifyProofDetail ops domain proof id with
    | none => simp [hdet0] at hauth_v
    | some rr0 =>
      rcases rr0 with ⟨root0, rev0⟩
      simp only [hdet0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth_v
      rcases hauth_v with ⟨hauth_eq, hrev0_c⟩
      have hfb_spec := fallbackRedacted_spec ops domain proof root0 rev0 c hdet0 hrev0_c
      rcases hfb_spec with ⟨hfb_ws, hfb_auth, rtF, revF, hfb_det, hfb_c⟩
      have hfb_goal :
          (!(fallbackRedacted ops proof).wideSeeds) = true ∧
          ((verifyProofDetail ops domain (fallbackRedacted ops proof) id).map
            fun x => ((fallbackRedacted ops proof).author, x.2.map fun y => y.2.1)) =
            some (author, [c]) := by
        refine ⟨by simp [hfb_ws], ?_⟩
        rw [hfb_det]
        simp [hfb_auth, hauth_eq, hfb_c]
      have hent_p : proof.entries = [c] := by
        have he := (verifyProofDetail_entries ops domain proof root0 rev0 hdet0).1
        exact he.symm.trans hrev0_c
      have hcases :
          (∃ next, validTrackerIngest ops tracker proof = .compacted next ∧
            next.commits = tracker.commits ++ [c]) ∨
          validTrackerIngest ops tracker proof = .standalone (fallbackRedacted ops proof) := by
        unfold validTrackerIngest
        split
        · exact Or.inr rfl
        · split
          · exact Or.inr rfl
          · next ownRoot rev _ =>
            split
            · next c1 sOwn heq1 _ =>
              have hc1_eq : c1 = c := by rw [hent_p] at heq1; injection heq1 with h1; exact h1.symm
              subst hc1_eq
              dsimp only
              split
              · exact Or.inr rfl
              · split
                · exact Or.inr rfl
                · next pk computedRoot rem _ =>
                  split
                  · exact Or.inl ⟨_, rfl, rfl⟩
                  · exact Or.inr rfl
            · exact Or.inr rfl
      rcases hcases with ⟨next, hing, hc⟩ | hstand
      · rw [hing]; exact hc
      · rw [hstand]; exact hfb_goal

  compact_logarithmic := by
    intro domain author tracker
    change ValidTracker ops domain author at tracker
    dsimp [twinPeaksScheme, validTrackerCompact, ValidTracker.commits]
    cases hact : tracker.active with
    | none =>
      dsimp only
      refine ⟨Spec.Scheme.AuthenticatesAll.nil, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro h; exact absurd rfl h
      · intro h hpow
        have := Nat.two_pow_pos h
        simp at hpow; omega
    | some act =>
      dsimp only
      have hc0 : 0 < act.leaves.length := by rw [act.h_len]; exact act.h_pos
      let dummy := act.leaves[0]'hc0
      have hentry_ok : ∀ e ∈ act.stack.reverse,
          let chunk := (act.leaves.drop e.peak.p).take (2 ^ e.peak.h)
          let full : PeakProof PubKey SeqId SymSeed Hash Commit Sig :=
            mkFullPeakProof author act.seqId e.peak.h e.peak.p e.seed chunk e.signature
          (twinPeaksScheme ops).Authenticates domain full author chunk := by
        intro e he_rev
        have he_in : e ∈ act.stack := List.mem_reverse.mp he_rev
        have hpk_in : e.peak ∈ peaks act.n := by
          rw [← act.h_peaks]; exact List.mem_map_of_mem (f := PeakState.peak) he_rev
        have hbnds := (cover_validTiling 0 act.n).mem_bounds hpk_in
        have hal := validTiling_mem_aligned (cover_validTiling 0 act.n) hpk_in
        have hub_e : e.peak.p + 2 ^ e.peak.h < 2 ^ 64 := by
          dsimp [Peak.endExcl, Peak.size] at hbnds; have := act.h_ub; omega
        have hh_lt : e.peak.h < 64 := by
          refine Classical.byContradiction fun hge => ?_
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 64 ≤ e.peak.h)
          omega
        let chunk := (act.leaves.drop e.peak.p).take (2 ^ e.peak.h)
        have hchunk_len : chunk.length = 2 ^ e.peak.h := by
          dsimp [chunk]; rw [List.length_take, List.length_drop, act.h_len]
          dsimp [Peak.endExcl, Peak.size] at hbnds; omega
        rcases act.h_valid e he_in with ⟨hsig_e, hrt_e⟩
        have hv_fin : verifyProof ops domain
            (mkFullPeakProof (Hash := Hash) author act.seqId e.peak.h e.peak.p
              e.seed (List.finRange chunk.length) e.signature)
            (fun i => chunk[i]) = true := by
          apply mkFullPeakProof_verifies_of_sig ops domain author act.h_pub
            act.seqId e.peak.h e.peak.p hh_lt hal hub_e e.seed chunk hchunk_len e.signature
          dsimp only
          have htree_eq :
              buildTree
                (fun idx =>
                  if h : idx - e.peak.p < chunk.length then
                    (chunk[idx - e.peak.p],
                      deriveSubseed ops.ggmLeft ops.ggmRight e.peak.h e.peak.p e.seed 0 idx)
                  else
                    (chunk[0]'(by rw [hchunk_len]; exact Nat.two_pow_pos e.peak.h), e.seed))
                e.peak.h e.peak.p =
              buildTree (blockLeafGen ops.ggmLeft ops.ggmRight dummy act.leaves e.peak.h e.peak.p e.seed)
                e.peak.h e.peak.p := by
            apply buildTree_congr_range
            intro idx hlo_i hhi_i
            have hlt_c : idx - e.peak.p < chunk.length := by rw [hchunk_len]; omega
            have hlt_l : idx < act.leaves.length := by
              rw [act.h_len]; dsimp [Peak.endExcl, Peak.size] at hbnds; omega
            simp only [hlt_c, ↓reduceDIte]
            dsimp [blockLeafGen, chunk]
            rw [List.getElem?_eq_getElem hlt_l, Option.getD_some,
                List.getElem_take, List.getElem_drop]
            have hadd : e.peak.p + (idx - e.peak.p) = idx := by omega
            exact Prod.ext (by simp [hadd]) rfl
          rw [htree_eq, ← hrt_e dummy]
          exact hsig_e
        have hmap_fin : (List.finRange chunk.length).map (fun i => chunk[i]) = chunk := by
          refine List.ext_getElem (by simp) fun i _ _ => by simp
        have hv_id := verifyProof_map_entries ops domain
          (mkFullPeakProof (Hash := Hash) author act.seqId e.peak.h e.peak.p
            e.seed (List.finRange chunk.length) e.signature)
          (fun i => chunk[i]) id hv_fin
        dsimp only [mkFullPeakProof] at hv_id
        rw [hmap_fin] at hv_id
        unfold verifyProof at hv_id
        dsimp [Spec.Scheme.Authenticates, twinPeaksScheme]
        cases hdet_c : verifyProofDetail ops domain
            (mkFullPeakProof author act.seqId e.peak.h e.peak.p e.seed chunk e.signature) id with
        | none =>
          dsimp [mkFullPeakProof] at hdet_c; rw [hdet_c] at hv_id; cases hv_id
        | some rc =>
          rcases rc with ⟨rtC, revC⟩
          have hent_c := (verifyProofDetail_entries ops domain _ rtC revC hdet_c).1
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
          exact ⟨rfl, hent_c⟩
      have htiling_all : ∀ (pos rem : Nat) (es : List (PeakState Hash SymSeed Sig)),
          ValidTiling pos rem (es.map PeakState.peak) →
          pos + rem ≤ act.leaves.length →
          (∀ e ∈ es,
            let chunk := (act.leaves.drop e.peak.p).take (2 ^ e.peak.h)
            (twinPeaksScheme ops).Authenticates domain
              (mkFullPeakProof author act.seqId e.peak.h e.peak.p e.seed chunk e.signature)
              author chunk) →
          (twinPeaksScheme ops).AuthenticatesAll domain author
            (es.map fun e =>
              mkFullPeakProof author act.seqId e.peak.h e.peak.p e.seed
                ((act.leaves.drop e.peak.p).take (2 ^ e.peak.h)) e.signature)
            ((act.leaves.drop pos).take rem) := by
        intro pos rem es
        induction es generalizing pos rem with
        | nil =>
          intro hvt _ _
          cases hvt
          simp only [List.take_zero]
          exact Spec.Scheme.AuthenticatesAll.nil
        | cons e es' ihe =>
          intro hvt hle_tot hall
          simp only [List.map_cons] at hvt ⊢
          cases hvt with
          | cons _ hp_eq _ hsz_le htail =>
            have he_ok := hall e (List.mem_cons_self ..)
            have htail_ok := ihe (pos + e.peak.size) (rem - e.peak.size) htail (by omega)
              (fun e' he' => hall e' (List.mem_cons_of_mem _ he'))
            have hjoin : (act.leaves.drop e.peak.p).take (2 ^ e.peak.h) ++
                (act.leaves.drop (pos + e.peak.size)).take (rem - e.peak.size) =
                (act.leaves.drop pos).take rem := by
              rw [hp_eq]
              dsimp [Peak.size] at hsz_le ⊢
              rw [← List.drop_drop, take_add_drop]
              have hadd : 2 ^ e.peak.h + (rem - 2 ^ e.peak.h) = rem := by omega
              rw [hadd]
            rw [← hjoin]
            exact Spec.Scheme.AuthenticatesAll.cons he_ok htail_ok
      have hvt_act : ValidTiling 0 act.n (act.stack.reverse.map PeakState.peak) := by
        rw [act.h_peaks]; exact cover_validTiling 0 act.n
      have hall_auth := htiling_all 0 act.n act.stack.reverse hvt_act
        (by rw [act.h_len]; omega) hentry_ok
      have hdrop0 : (act.leaves.drop 0).take act.n = act.leaves := by
        rw [List.drop_zero]
        exact List.take_of_length_le (by rw [act.h_len]; exact Nat.le_refl _)
      rw [hdrop0] at hall_auth
      have hlen_proofs : (act.stack.reverse.map fun e =>
          mkFullPeakProof (Hash := Hash) author act.seqId e.peak.h e.peak.p e.seed
            ((act.leaves.drop e.peak.p).take (2 ^ e.peak.h)) e.signature).length =
          (peaks act.n).length := by
        have h1 : (act.stack.reverse.map PeakState.peak).length = act.stack.reverse.length :=
          List.length_map PeakState.peak
        rw [List.length_map, ← h1, act.h_peaks]
      refine ⟨hall_auth, ?_, ?_, ?_⟩
      · intro (p : PeakProof PubKey SeqId SymSeed Hash Commit Sig) hp
        change p ∈ act.stack.reverse.map _ at hp
        rw [List.mem_map] at hp
        rcases hp with ⟨e, _, rfl⟩
        simp [mkFullPeakProof]
      · intro _
        rw [hlen_proofs, act.h_len]
        have := act.h_pos
        exact peaks_length_le_log2 act.n (by omega)
      · intro h hpow
        rw [act.h_len] at hpow
        rw [hlen_proofs, hpow]
        exact peaks_pow2_length h

  slice_empty := by
    intro domain proof author commits keep redact hauth_v hempty
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof
    dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth_v ⊢
    cases hdet : verifyProofDetail ops domain proof id with
    | none => simp [hdet] at hauth_v
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth_v
      rcases hauth_v with ⟨_, rfl⟩
      exact sliceByCommit_empty_of_verified ops domain proof root rev hdet keep redact hempty

  slice_complete := by
    intro domain proof author commits keep redact hauth_v hne
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof
    dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth_v ⊢
    cases hdet : verifyProofDetail ops domain proof id with
    | none => simp [hdet] at hauth_v
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth_v
      rcases hauth_v with ⟨hauth_eq, rfl⟩
      have hfilt_eq := keepIdxForProof_filter_eq ops domain proof root rev hdet keep
      have hne_rev : (rev.filter fun tr => keepIdxForProof proof keep tr.1).isEmpty = false := by
        rw [hfilt_eq]
        have hm := filter_map_snd_fst rev keep
        cases hf : rev.filter (fun tr => keep tr.2.1) with
        | nil => rw [hf] at hm; exact absurd hm.symm hne
        | cons _ _ => rfl
      rcases sliceProof_verifies ops domain proof id root rev hdet
          (keepIdxForProof proof keep) redact hne_rev with
        ⟨out, rb, hs, hv_out⟩
      have hhdr_s := sliceProof_header ops proof out id _ redact rb hs
      refine ⟨out, by unfold sliceByCommit; simp [hs], ?_⟩
      rw [hv_out, hfilt_eq]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      exact ⟨hhdr_s.1.trans hauth_eq, filter_map_snd_fst rev keep⟩

  slice_redact_marks_redacted := by
    intro proof keep out hs
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof out
    dsimp [twinPeaksScheme, sliceByCommit] at hs ⊢
    cases hsp : sliceProof ops proof id (keepIdxForProof proof keep) true with
    | none => simp [hsp] at hs
    | some pr =>
      simp only [hsp, Option.map_some, Option.some.injEq] at hs
      subst hs
      have hwf := sliceProof_redact_wideSeeds_false ops proof pr.1 id _ pr.2 hsp
      simp [hwf]

  redaction_preserved := by
    intro proof keep redact out hred hs
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof out
    dsimp [twinPeaksScheme, sliceByCommit] at hred hs ⊢
    cases hsp : sliceProof ops proof id (keepIdxForProof proof keep) redact with
    | none => simp [hsp] at hs
    | some pr =>
      simp only [hsp, Option.map_some, Option.some.injEq] at hs
      subst hs
      have hhdr_s := sliceProof_header ops proof pr.1 id _ redact pr.2 hsp
      have hwf : proof.wideSeeds = false := by cases hw : proof.wideSeeds <;> simp_all
      simp [hhdr_s.2.2.2.2.2.1, hwf]

  redacted_cannot_reunite := by
    intro p₁ p₂ hred
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at p₁ p₂
    dsimp [twinPeaksScheme, reuniteProofs] at hred ⊢
    rcases hred with h1 | h2
    · simp [h1]
    · simp [h2]

  canDerive_mem := fun _ _ hm => DerivableFrom.base hm

  redaction_confidential := by
    intro domain proof author revealed hauth_v hred
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof
    dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth_v hred ⊢
    have hwf : proof.wideSeeds = false := by
      cases hw : proof.wideSeeds <;> simp_all
    cases hdet : verifyProofDetail ops domain proof id with
    | none => simp [hdet] at hauth_v
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth_v
      rcases hauth_v with ⟨hauth_eq, rfl⟩
      rcases verifyProof_sound ops signedPool hsound domain proof id root rev hdet with
        ⟨sm, hsm_mem, hdom, hsm_auth, _, hh, hst, hrev_spec⟩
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
        cases hp : parseRuns ops id proof.height proof.start none proof.start
            (expandRuns proof.firstHidden proof.runLengths) proof.seeds proof.hashes proof.entries with
        | none => rw [hp] at hdet_copy; cases hdet_copy
        | some parsed =>
          rw [hp] at hdet_copy; dsimp only at hdet_copy
          split at hdet_copy; · cases hdet_copy
          next hrem_ok =>
            have hremS : parsed.remSeeds = [] := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hrem_ok
              cases hs : parsed.remSeeds with
              | nil => rfl
              | cons _ _ => simp [hs] at hrem_ok
            cases hfb : feedBlocks ops.hashNode [] (parsed.blocks.map fun bh => (bh.1.h, bh.2)) with
            | nil => rw [hfb] at hdet_copy; cases hdet_copy
            | cons top rest =>
              cases rest with
              | cons _ _ => rw [hfb] at hdet_copy; cases hdet_copy
              | nil =>
                rw [hfb] at hdet_copy; dsimp only at hdet_copy
                split at hdet_copy
                · injection hdet_copy with hpair
                  have hrev_eq := (Prod.mk.inj hpair).2
                  have hfold : (expandRuns proof.firstHidden proof.runLengths).foldr
                      (fun rc acc => rc.2 + acc) 0 = 2 ^ proof.height := by
                    rw [sumLengths_expandRuns, hsum]
                  rcases parseRuns_sliced_blocks_spec ops id proof.height proof.start proof.start
                      (expandRuns proof.firstHidden proof.runLengths) proof.seeds proof.hashes
                      proof.entries parsed (Nat.le_refl _) (by omega) hp hremS with
                    ⟨revBlocks, hrb_len, hrb_valid, hrb_spec⟩
                  have hseeds_eq : proof.seeds = revBlocks.map (fun b =>
                      deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot b.h b.p) := by
                    refine List.ext_getElem (by rw [List.length_map, hrb_len]) ?_
                    intro i hi1 _
                    rw [List.getElem_map]
                    let b := revBlocks[i]'(by omega)
                    have hb_mem : b ∈ revBlocks := List.getElem_mem (by omega)
                    rcases hrb_valid b hb_mem with ⟨hb_al, hb_sub⟩
                    have hbp_in : b.ContainsIndex b.p := by
                      dsimp [Peak.ContainsIndex, Peak.endExcl]; have := b.size_pos; omega
                    rcases hrb_spec i hi1 b.p hbp_in with ⟨cm, hmem_p⟩
                    have hmem_r : (b.p, cm, deriveSubseed ops.ggmLeft ops.ggmRight b.h b.p proof.seeds[i] 0 b.p) ∈ rev :=
                      hrev_eq ▸ hmem_p
                    have hsalt_honest := (hrev_spec b.p cm _ hmem_r).2
                    rw [hggmL, hggmR] at hsalt_honest
                    have hpk_al : (⟨sm.height, sm.start⟩ : Peak).Aligned := by rw [hh, hst]; exact hdvd
                    have hb_sub_sm : Peak.SubsetOf b ⟨sm.height, sm.start⟩ := by rw [hh, hst]; exact hb_sub
                    have hbh_le : b.h ≤ sm.height :=
                      Classical.byContradiction fun hgt => by
                        have hpow : 2 ^ sm.height < 2 ^ b.h :=
                          Nat.pow_lt_pow_right (by omega : 1 < 2) (Nat.lt_of_not_le hgt)
                        dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hb_sub_sm; omega
                    have hleaf_sub : Peak.SubsetOf ⟨0, b.p⟩ b := by
                      dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]
                      have := Nat.two_pow_pos b.h; omega
                    have htrans := deriveSubseed_trans SymSeed.left SymSeed.right
                      ⟨sm.height, sm.start⟩ b ⟨0, b.p⟩ sm.sRoot hpk_al hb_al (Nat.zero_le _) hbh_le hleaf_sub hb_sub_sm
                    have heq_leaf : deriveSubseed SymSeed.left SymSeed.right b.h b.p proof.seeds[i] 0 b.p =
                        deriveSubseed SymSeed.left SymSeed.right b.h b.p
                          (deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot b.h b.p) 0 b.p := by
                      rw [htrans]; exact hsalt_honest
                    exact symSeed_eq_of_same_leaf_salt b hb_al proof.seeds[i]
                      (deriveSubseed SymSeed.left SymSeed.right sm.height sm.start sm.sRoot b.h b.p)
                      b.p hbp_in heq_leaf
                  refine ⟨signedPeakToBatch sm, List.mem_map_of_mem hsm_mem, hdom,
                    hsm_auth.trans hauth_eq, ?_⟩
                  intro c (secret : SymSeed) hmem_ent hnot_rev
                  change (c, secret) ∈ (signedPeakToBatch sm).entries at hmem_ent
                  dsimp [signedPeakToBatch] at hmem_ent
                  rw [List.mem_map] at hmem_ent
                  rcases hmem_ent with ⟨off, hoff_r, heq_pair⟩
                  simp only [List.mem_range] at hoff_r
                  injection heq_pair with hc_eq hsec_eq
                  subst hc_eq hsec_eq
                  rw [hseeds_eq]
                  let idx := sm.start + off
                  have hpk_al : (⟨sm.height, sm.start⟩ : Peak).Aligned := by rw [hh, hst]; exact hdvd
                  have hrb_sm : ∀ b ∈ revBlocks, b.Aligned ∧ Peak.SubsetOf b ⟨sm.height, sm.start⟩ := by
                    rw [hh, hst]; exact hrb_valid
                  have hidx_in : (⟨sm.height, sm.start⟩ : Peak).ContainsIndex idx := by
                    dsimp [idx, Peak.ContainsIndex, Peak.endExcl, Peak.size]; omega
                  have hidx_hid : ∀ b ∈ revBlocks, ¬ b.ContainsIndex idx := by
                    intro b hb_mem hbin
                    rcases List.getElem_of_mem hb_mem with ⟨i, hi_rb, rfl⟩
                    have hi_s : i < proof.seeds.length := by rw [← hrb_len]; exact hi_rb
                    rcases hrb_spec i hi_s idx hbin with ⟨cm, hmem_p⟩
                    have hmem_r := hrev_eq ▸ hmem_p
                    have hcm_eq : cm = sm.digests idx := (hrev_spec idx cm _ hmem_r).1
                    subst hcm_eq
                    exact hnot_rev (List.mem_map_of_mem (f := fun x => x.2.1) hmem_r)
                  exact redacted_salt_not_derivable ⟨sm.height, sm.start⟩ hpk_al sm.sRoot
                    revBlocks hrb_sm idx hidx_in hidx_hid
                · cases hdet_copy

  boundary_split_reunites := by
    intro domain proof author commits inLeft leftProof rightProof hauth_v hcomp hnot_red hsL hsR
    change PeakProof PubKey SeqId SymSeed Hash Commit Sig at proof leftProof rightProof
    have hauth_copy := hauth_v
    dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth_copy hcomp hnot_red ⊢
    have hwt : proof.wideSeeds = true := by cases hw : proof.wideSeeds <;> simp_all
    have hhashes : proof.hashes = [] := by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hcomp
      exact hcomp.1
    cases hdet : verifyProofDetail ops domain proof id with
    | none => simp [hdet] at hauth_copy
    | some rr =>
      rcases rr with ⟨root, rev⟩
      simp only [hdet, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth_copy
      rcases hauth_copy with ⟨hauth_eq, hrev_comm⟩
      rcases compact_nonredacted_eq_full ops domain proof root rev hdet hhashes hwt with
        ⟨sRoot, hsd, hlen_p, hpos_p, hp_full⟩
      have hent_p := (verifyProofDetail_entries ops domain proof root rev hdet).1
      have hcomm_eq_ent : proof.entries = commits := hent_p.symm.trans hrev_comm
      -- Both `commits.filter inLeft` and `commits.filter (!inLeft)` are non-empty since `slice` returned `some`!
      have hne_L : commits.filter inLeft ≠ [] := by
        intro hnil
        have hnone := sliceByCommit_empty_of_verified ops domain proof root rev hdet inLeft false
          (hrev_comm ▸ hnil)
        change sliceByCommit ops proof inLeft false = some leftProof at hsL
        rw [hnone] at hsL; cases hsL
      have hne_R : commits.filter (fun c => !inLeft c) ≠ [] := by
        intro hnil
        have hnone := sliceByCommit_empty_of_verified ops domain proof root rev hdet (fun c => !inLeft c) false
          (hrev_comm ▸ hnil)
        change sliceByCommit ops proof (fun c => !inLeft c) false = some rightProof at hsR
        rw [hnone] at hsR; cases hsR
      have hfiltL := keepIdxForProof_filter_eq ops domain proof root rev hdet inLeft
      have hfiltR := keepIdxForProof_filter_eq ops domain proof root rev hdet (fun c => !inLeft c)
      have hne_revL : (rev.filter fun tr => keepIdxForProof proof inLeft tr.1).isEmpty = false := by
        rw [hfiltL]
        have hm := filter_map_snd_fst rev inLeft
        rw [hrev_comm] at hm
        cases hf : rev.filter (fun tr => inLeft tr.2.1) with
        | nil => rw [hf] at hm; exact absurd hm.symm hne_L
        | cons _ _ => rfl
      have hne_revR : (rev.filter fun tr => keepIdxForProof proof (fun c => !inLeft c) tr.1).isEmpty = false := by
        rw [hfiltR]
        have hm := filter_map_snd_fst rev (fun c => !inLeft c)
        rw [hrev_comm] at hm
        cases hf : rev.filter (fun tr => !inLeft tr.2.1) with
        | nil => rw [hf] at hm; exact absurd hm.symm hne_R
        | cons _ _ => rfl
      rcases sliceProof_verifies ops domain proof id root rev hdet
          (keepIdxForProof proof inLeft) false hne_revL with ⟨outL, rbL, hspL, hvL⟩
      rcases sliceProof_verifies ops domain proof id root rev hdet
          (keepIdxForProof proof (fun c => !inLeft c)) false hne_revR with ⟨outR, rbR, hspR, hvR⟩
      change sliceByCommit ops proof inLeft false = some leftProof at hsL
      change sliceByCommit ops proof (fun c => !inLeft c) false = some rightProof at hsR
      unfold sliceByCommit at hsL hsR
      rw [hspL] at hsL; injection hsL with hL_eq; subst hL_eq
      rw [hspR] at hsR; injection hsR with hR_eq; subst hR_eq
      have hhdrL := sliceProof_header ops proof outL id _ false rbL hspL
      have hhdrR := sliceProof_header ops proof outR id _ false rbR hspR
      have hwL : outL.wideSeeds = true := by simp [hhdrL.2.2.2.2.2.1, hwt]
      have hwR : outR.wideSeeds = true := by simp [hhdrR.2.2.2.2.2.1, hwt]
      have hsdL : outL.seeds = [sRoot] := (hhdrL.2.2.2.2.2.2 hwL).trans hsd
      -- Extract `revealedPositions` of `outL` and `outR` from `hvL` and `hvR`!
      have hmap_pos_of_det : ∀ (q : PeakProof PubKey SeqId SymSeed Hash Commit Sig)
          (rtQ : Hash) (revQ : List (Nat × Commit × SymSeed)),
          verifyProofDetail ops domain q id = some (rtQ, revQ) →
          revealedPositions q.start (expandRuns q.firstHidden q.runLengths) q.entries =
            revQ.map (fun x => (x.1, x.2.1)) ∧
          (revQ.map (fun x => (x.1, x.2.1))).Pairwise (fun a b => a.1 < b.1) := by
        intro q rtQ revQ hdQ
        unfold verifyProofDetail at hdQ
        split at hdQ; · cases hdQ
        dsimp only at hdQ
        split at hdQ; · cases hdQ
        next wrQ isdQ _ =>
          cases hpQ : parseRuns ops id q.height q.start wrQ q.start
              (expandRuns q.firstHidden q.runLengths) isdQ q.hashes q.entries with
          | none => rw [hpQ] at hdQ; cases hdQ
          | some parsedQ =>
            rw [hpQ] at hdQ; dsimp only at hdQ
            split at hdQ; · cases hdQ
            cases hfbQ : feedBlocks ops.hashNode [] (parsedQ.blocks.map fun bh => (bh.1.h, bh.2)) with
            | nil => rw [hfbQ] at hdQ; cases hdQ
            | cons topQ restQ =>
              cases restQ with
              | cons _ _ => rw [hfbQ] at hdQ; cases hdQ
              | nil =>
                rw [hfbQ] at hdQ; dsimp only at hdQ
                split at hdQ
                · injection hdQ with hp_q
                  have hr_eq := (Prod.mk.inj hp_q).2
                  subst hr_eq
                  exact ⟨(parseRuns_revealed_positions ops q.height q.start wrQ q.start
                    (expandRuns q.firstHidden q.runLengths) isdQ q.hashes q.entries parsedQ hpQ).symm,
                    pairwise_map_idx_commit parsedQ.revealed
                      (parseRuns_revealed_pairwise ops id q.height q.start wrQ q.start
                        (expandRuns q.firstHidden q.runLengths) isdQ q.hashes q.entries parsedQ hpQ).1⟩
                · cases hdQ
      rw [hfiltL] at hvL
      rw [hfiltR] at hvR
      rcases hmap_pos_of_det outL root _ hvL with ⟨hmapL, hpwL⟩
      rcases hmap_pos_of_det outR root _ hvR with ⟨hmapR, hpwR⟩
      -- Show `lookupPos (proof.start + off) (map₁ ++ map₂) = some commits[off]` for all `off < 2 ^ proof.height`!
      have hcomm_len : commits.length = 2 ^ proof.height := hcomm_eq_ent ▸ hlen_p
      have hlookup_each : ∀ (off : Nat) (hoff : off < 2 ^ proof.height),
          lookupPos (proof.start + off)
            (revealedPositions outL.start (expandRuns outL.firstHidden outL.runLengths) outL.entries ++
             revealedPositions outR.start (expandRuns outR.firstHidden outR.runLengths) outR.entries) =
            some (commits[off]'(by omega)) := by
        intro off hoff
        rw [lookupPos_append, hmapL, hmapR]
        -- Find `(proof.start + off, commits[off], salt)` in `rev`!
        have hoff_rev : off < rev.length := by
          have hl := congrArg List.length hrev_comm
          rw [List.length_map, hcomm_len] at hl; omega
        have hget_pos : (rev[off]'hoff_rev).1 = proof.start + off ∧
            (rev[off]'hoff_rev).2.1 = commits[off]'(by omega) := by
          have h1 := congrArg (fun xs => xs[off]?) hpos_p
          rw [hcomm_eq_ent] at h1
          have hub_l : off < ((unitBlocks proof.start commits).map fun x => (x.1.p, x.2)).length := by
            simp [unitBlocks_length_eq, hcomm_len, hoff]
          have hrm_l : off < (rev.map fun x => (x.1, x.2.1)).length := by simp [hoff_rev]
          rw [List.getElem?_eq_getElem hrm_l, List.getElem?_eq_getElem hub_l, Option.some.injEq] at h1
          simp only [List.getElem_map] at h1
          rw [unitBlocks_getElem_eq proof.start commits off (by omega)] at h1
          exact Prod.mk.inj h1
        have hmem_rev : rev[off]'hoff_rev ∈ rev := List.getElem_mem hoff_rev
        by_cases hin : inLeft (commits[off]'(by omega)) = true
        · have hmem_fL : rev[off]'hoff_rev ∈ rev.filter (fun tr => inLeft tr.2.1) := by
            rw [List.mem_filter]; exact ⟨hmem_rev, by rw [hget_pos.2]; exact hin⟩
          have hmem_mL : (proof.start + off, commits[off]'(by omega)) ∈
              (rev.filter fun tr => inLeft tr.2.1).map (fun x => (x.1, x.2.1)) := by
            have hm := List.mem_map_of_mem (f := fun x : Nat × Commit × SymSeed => (x.1, x.2.1)) hmem_fL
            rwa [hget_pos.1, hget_pos.2] at hm
          rw [lookupPos_of_pairwise _ _ _ hpwL hmem_mL]; rfl
        · have hinf : inLeft (commits[off]'(by omega)) = false := Bool.eq_false_iff.mpr hin
          -- Show `proof.start + off` is NOT in `mapL`!
          have hnone_L : lookupPos (proof.start + off)
              ((rev.filter fun tr => inLeft tr.2.1).map fun x => (x.1, x.2.1)) = none := by
            apply lookupPos_none_of_forall_ne
            intro pr hpr heq_idx
            rw [List.mem_map] at hpr
            rcases hpr with ⟨tr, htr_f, rfl⟩
            rw [List.mem_filter] at htr_f
            rcases htr_f with ⟨htr_mem, htr_in⟩
            -- Since `rev` has pairwise strictly increasing `.1` indices, `tr.1 = proof.start + off = rev[off].1`
            -- implies `tr = rev[off]`!
            rcases List.getElem_of_mem htr_mem with ⟨j, hj, rfl⟩
            have hget_j : (rev[j]'hj).1 = proof.start + j := by
              have hj_c : j < commits.length := by
                have hl := congrArg List.length hrev_comm
                rw [List.length_map] at hl; omega
              have h1 := congrArg (fun xs => xs[j]?) hpos_p
              rw [hcomm_eq_ent] at h1
              have hub_j : j < ((unitBlocks proof.start commits).map fun x => (x.1.p, x.2)).length := by
                simp [unitBlocks_length_eq, hj_c]
              have hrm_j : j < (rev.map fun x => (x.1, x.2.1)).length := by simp [hj]
              rw [List.getElem?_eq_getElem hrm_j, List.getElem?_eq_getElem hub_j, Option.some.injEq] at h1
              simp only [List.getElem_map] at h1
              rw [unitBlocks_getElem_eq proof.start commits j hj_c] at h1
              exact (Prod.mk.inj h1).1
            have hj_eq : j = off := by dsimp at heq_idx; rw [hget_j] at heq_idx; omega
            subst hj_eq
            rw [hget_pos.2, hinf] at htr_in; cases htr_in
          have hmem_fR : rev[off]'hoff_rev ∈ rev.filter (fun tr => !inLeft tr.2.1) := by
            rw [List.mem_filter]; exact ⟨hmem_rev, by rw [hget_pos.2, hinf]; rfl⟩
          have hmem_mR : (proof.start + off, commits[off]'(by omega)) ∈
              (rev.filter fun tr => !inLeft tr.2.1).map (fun x => (x.1, x.2.1)) := by
            have hm := List.mem_map_of_mem (f := fun x : Nat × Commit × SymSeed => (x.1, x.2.1)) hmem_fR
            rwa [hget_pos.1, hget_pos.2] at hm
          rw [hnone_L, lookupPos_of_pairwise _ _ _ hpwR hmem_mR]; rfl
      -- Now evaluate `mapM` over `List.range (2 ^ proof.height)` to `some commits`!
      have hmapM_eq : (List.range (2 ^ proof.height)).mapM (fun off =>
          lookupPos (proof.start + off)
            (revealedPositions outL.start (expandRuns outL.firstHidden outL.runLengths) outL.entries ++
             revealedPositions outR.start (expandRuns outR.firstHidden outR.runLengths) outR.entries)) =
          some commits := by
        have hgo : ∀ (k : Nat) (hk : k ≤ 2 ^ proof.height),
            (List.range k).mapM (fun off =>
              lookupPos (proof.start + off)
                (revealedPositions outL.start (expandRuns outL.firstHidden outL.runLengths) outL.entries ++
                 revealedPositions outR.start (expandRuns outR.firstHidden outR.runLengths) outR.entries)) =
            some (commits.take k) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k' ihk =>
            intro hk
            rw [List.range_succ, List.mapM_append, ihk (by omega)]
            simp only [List.mapM_cons, List.mapM_nil, hlookup_each k' hk]
            have htake_s : commits.take (k' + 1) = commits.take k' ++ [commits[k']'(by omega)] := by
              have hlt_c : k' < commits.length := by omega
              rw [List.take_add_one, List.getElem?_eq_getElem hlt_c]; simp
            rw [htake_s]; rfl
        rw [hgo (2 ^ proof.height) (Nat.le_refl _), List.take_of_length_le (by omega)]
      have hreun_eq : reuniteProofs outL outR = some proof := by
        unfold reuniteProofs
        rw [hhdrL.2.2.2.1, hhdrR.2.2.2.1] at hmapM_eq
        rw [hwL, hwR, hhdrL.2.2.1, hhdrR.2.2.1, hhdrL.2.2.2.1, hhdrR.2.2.2.1, hsdL]
        simp only [Bool.not_true, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rw [hmapM_eq, hhdrL.1, hhdrL.2.1, hhdrL.2.2.2.2.1, ← hcomm_eq_ent]
        dsimp only
        rw [← hp_full]
      refine ⟨proof, hreun_eq, hcomp, by simp [hwt], ?_⟩
      exact hauth_v


/-- **Generic Commit-Graph Fork Theorem:**
    *Any* authentication scheme `S` satisfying `Spec.SatisfiesSpec S signedLog`
    automatically satisfies the end-to-end commit-graph fork & redaction
    guarantee `Spec.ForkRedactionSafe S signedLog`! -/
theorem satisfiesSpec_implies_forkRedactionSafe
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    {signedLog : List (Spec.SignedBatch Domain Author Commit S.Secret)}
    (hspec : Spec.SatisfiesSpec S signedLog) :
    Spec.ForkRedactionSafe S signedLog := by
  intro G domain proofs history inFork _ hgraph
  dsimp only
  let forked := S.forkProofs proofs inFork
  -- Helper: characterize every `p' ∈ forked`
  have hmem_forked : ∀ p' ∈ forked,
      ∃ p ∈ proofs, ∃ a cs,
        S.slice p inFork true = some p' ∧
        S.Authenticates domain p a cs ∧
        S.Authenticates domain p' a (cs.filter inFork) := by
    intro p' hp'
    dsimp [forked, Spec.Scheme.forkProofs] at hp'
    rw [List.mem_filterMap] at hp'
    rcases hp' with ⟨p, hp_in, hslice_p⟩
    rcases hgraph.all_valid p hp_in with ⟨a, cs, hauth_p⟩
    by_cases hnil : cs.filter inFork = []
    · rw [hspec.slice_empty domain p a cs inFork true hauth_p hnil] at hslice_p
      cases hslice_p
    · rcases hspec.slice_complete domain p a cs inFork true hauth_p hnil with
        ⟨sliced, hs_eq, hauth_s⟩
      rw [hslice_p] at hs_eq
      injection hs_eq with heq
      subst heq
      exact ⟨p, hp_in, a, cs, hslice_p, hauth_p, hauth_s⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- 1a. `all_valid` on `forked`
    intro p' hp'
    rcases hmem_forked p' hp' with ⟨_, _, a, cs, _, _, hauth_p'⟩
    exact ⟨a, cs.filter inFork, hauth_p'⟩
  · -- 1b. `covers_all` on `history.filter inFork`
    intro c hc_filt
    rw [List.mem_filter] at hc_filt
    rcases hc_filt with ⟨hc_hist, hc_fork⟩
    rcases hgraph.covers_all c hc_hist with ⟨p, hp_in, cs, hauth_p, hc_cs⟩
    have hne : cs.filter inFork ≠ [] := by
      intro hnil
      have hm : c ∈ cs.filter inFork := List.mem_filter.mpr ⟨hc_cs, hc_fork⟩
      rw [hnil] at hm; cases hm
    rcases hspec.slice_complete domain p (G.authorOf c) cs inFork true hauth_p hne with
      ⟨p', hs_p', hauth_p'⟩
    have hp'_in : p' ∈ forked := by
      dsimp [forked, Spec.Scheme.forkProofs]
      exact List.mem_filterMap.mpr ⟨p, hp_in, hs_p'⟩
    exact ⟨p', hp'_in, cs.filter inFork, hauth_p', List.mem_filter.mpr ⟨hc_cs, hc_fork⟩⟩
  · -- 1c. `within_hist` on `forked`
    intro p' hp' a' cs' hauth_p' c hc_cs'
    rcases hmem_forked p' hp' with ⟨p, hp_in, a, cs, _, hauth_p, hauth_f⟩
    dsimp [Spec.Scheme.Authenticates] at hauth_p' hauth_f
    rw [hauth_f] at hauth_p'
    injection hauth_p' with hpair
    have hcs_eq := (Prod.mk.inj hpair).2.symm
    subst hcs_eq
    rw [List.mem_filter] at hc_cs'
    exact List.mem_filter.mpr ⟨hgraph.within_hist p hp_in a cs hauth_p c hc_cs'.1, hc_cs'.2⟩
  · -- 2. Every surviving proof is marked redacted
    intro p' hp'
    rcases hmem_forked p' hp' with ⟨p, _, _, _, hslice_p, _, _⟩
    exact hspec.slice_redact_marks_redacted p inFork p' hslice_p
  · -- 3. Every surviving proof is permanently un-reunitable
    intro p₁ hp₁ p₂
    rcases hmem_forked p₁ hp₁ with ⟨p, _, _, _, hslice_p, _, _⟩
    exact hspec.redacted_cannot_reunite p₁ p₂
      (Or.inl (hspec.slice_redact_marks_redacted p inFork p₁ hslice_p))
  · -- 4. Zero leakage of excluded commits' blinding secrets
    intro p' hp'
    rcases hmem_forked p' hp' with ⟨_, _, a, cs, hslice_p, _, hauth_p'⟩
    have hred_p' := hspec.slice_redact_marks_redacted _ inFork p' hslice_p
    rcases hspec.redaction_confidential domain p' a (cs.filter inFork) hauth_p' hred_p' with
      ⟨batch, hbatch_in, hdom_b, _, hconf⟩
    refine ⟨batch, hbatch_in, hdom_b, ?_⟩
    intro c secret hmem_b hout_fork
    have hnot_in : c ∉ cs.filter inFork := by
      intro hm
      rw [List.mem_filter] at hm
      rw [hout_fork] at hm; exact Bool.noConfusion hm.2
    exact hconf c secret hmem_b hnot_in

/-- **Twin Peaks Commit-Graph Fork & Redaction Theorem:**
    Twin Peaks satisfies `Spec.ForkRedactionSafe`. -/
theorem twinPeaks_forkRedactionSafe {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash]
    (ops : CryptoOps Domain Commit Hash SymSeed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedPool : List (SignedPeak Domain Commit SymSeed SeqId PubKey))
    (hsound : SoundCrypto ops signedPool) :
    Spec.ForkRedactionSafe (twinPeaksScheme ops) (signedPool.map signedPeakToBatch) :=
  satisfiesSpec_implies_forkRedactionSafe
    (twinPeaks_satisfies_spec ops hlawful hggmL hggmR signedPool hsound)

end TwinPeaks.Impl
