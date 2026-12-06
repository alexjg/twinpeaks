/-
  =============================================================================
  Twin Peaks — Plain Merkle Tree Refinement Proof (`Impl` satisfies `Spec`)
  =============================================================================

  Connects the plain-Merkle-tree Twin Peaks implementation (`TwinPeaks/Impl/*`)
  to the proof-free problem specification (`TwinPeaks/Spec.lean`):

    1. **Commit-Graph Geometry** (`forkCutsChainCleanly_holds`):
       Any fork cuts a causal chain into a prefix, and any fragment cuts it
       into a contiguous slice.

    2. **Commit-Level Slicing & Keyless Reunification** (`sliceByCommit`, `reuniteProofs`):
       Adapts `sliceProof` and `reuniteSlices` to the index-free `Spec.Scheme` API.

    3. **Refined Single-Proof Tracker** (`ValidTracker`):
       Wraps `TrackerState` with its compact-proof invariant so `compact` always
       returns a **single** zero-hash proof for any non-empty session (`compact_single`).

    4. **Main Refinement Theorems.** `twinPeaksScheme ops : Spec.Scheme Domain PubKey PrivKey Commit`
       is defined for any seed type `Seed`; a secret is derivable when the scheme's own GGM
       functions reach it (`GgmDerivable ops`).
       • §4.1 `twinPeaks_satisfies_auth : Spec.SatisfiesAuthSpec (twinPeaksScheme ops) ...`
         for **any** `Seed`, under `LawfulCrypto ops` and `SoundCrypto ops signedTrees`
         (`CollisionResistant ops` and `EufCma ops signedTrees`). Each law is also a separate
         theorem taking only what its proof uses: `twinPeaks_unforgeable` uses
         `CollisionResistant` and `EufCma`; `twinPeaks_sign_complete` and
         `twinPeaks_in_order_compacts` use `LawfulCrypto`; every other law uses no cryptographic
         assumption.
       • §4.2 `twinPeaks_satisfies_secrecy : Spec.SatisfiesSecrecySpec (twinPeaksScheme ops) ...`
         for **symbolic** seeds (`Seed := SymSeed SeqId`, `ops.ggmLeft = SymSeed.left`,
         `ops.ggmRight = SymSeed.right`), under `SoundCrypto` and `SymbolicSeeds` (honest seed
         derivation and pad separation); `GgmDerivable ops` is then `DerivableFrom`
         (`ggmDerivable_iff_derivableFrom`). Opacity of redacted proofs comes from
         `redacted_hidden_blocks_blinded`.
       • §4.3 `twinPeaks_satisfies_spec`: both, for symbolic seeds.

    5. **Commit-Graph Forks.** `satisfiesAuthSpec_implies_forkAuthenticated` (any scheme);
       `twinPeaks_forkAuthenticated` (any `Seed`, no cryptographic assumption: forking uses only
       the slicing and redaction laws); `satisfiesSpec_implies_forkRedactionSafe` (any scheme) and
       `twinPeaks_forkRedactionSafe` (symbolic seeds).
-/
import TwinPeaks.Spec
import TwinPeaks.Impl.Protocol
import TwinPeaks.Impl.CountHiding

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

/-! ## 2. Commit-Level Slicing, Reunification & Refined Tracker -/

/-- Extract `(leafIndex, commit)` pairs directly from a proof's `runLengths` and `entries`. -/
def extractIndexedEntries {Commit : Type} (pos : Nat) :
    List (Bool × Nat) → List Commit → List (Nat × Commit)
  | [], _ => []
  | (true, c) :: rest, entries => extractIndexedEntries (pos + c) rest entries
  | (false, c) :: rest, entries =>
    (unitBlocks pos (entries.take c)).map (fun x => (x.1.p, x.2)) ++
      extractIndexedEntries (pos + c) rest (entries.drop c)

private theorem extractIndexedEntries_eq_parseRuns
    {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) (runs : List (Bool × Nat))
    (seeds : List Seed) (hashes : List Hash) (entries : List Commit)
    (parsed : ParseResult Hash Commit Seed)
    (hp : parseRuns ops sid id wideCover pos runs seeds hashes entries = some parsed) :
    extractIndexedEntries pos runs entries = parsed.revealed.map (fun t => (t.1, t.2.1)) := by
  induction runs generalizing pos seeds hashes entries parsed with
  | nil => dsimp [parseRuns] at hp; injection hp with hp; subst hp; rfl
  | cons hd tl ih =>
    rcases hd with ⟨isHid, c⟩
    cases isHid with
    | true =>
      dsimp [parseRuns] at hp; split at hp; · cases hp
      · cases hrec : parseRuns ops sid id wideCover (pos + c) tl seeds (hashes.drop (cover pos c).length) entries with
        | none => rw [hrec] at hp; cases hp
        | some tail => rw [hrec] at hp; injection hp with hp; subst hp; exact ih (pos + c) seeds _ entries tail hrec
    | false =>
      dsimp [parseRuns] at hp
      cases hobs : obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds with
      | none => rw [hobs] at hp; cases hp
      | some bp =>
        rcases bp with ⟨bSeeds, remSeeds⟩; rw [hobs] at hp; dsimp only at hp
        split at hp; · cases hp
        · next hlenE =>
          cases hrec : parseRuns ops sid id wideCover (pos + c) tl remSeeds hashes (entries.drop c) with
          | none => rw [hrec] at hp; cases hp
          | some tail =>
            rw [hrec] at hp; injection hp with hp; subst hp
            have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight sid wideCover (cover pos c) seeds bSeeds remSeeds hobs
            have hsaltsLen := expandBlockSeeds_length ops.ggmLeft ops.ggmRight sid pos c (cover pos c) bSeeds
              (cover_validTiling pos c) hbLen
            have hcurELen : (entries.take c).length = c := by rw [List.length_take]; omega
            dsimp only [extractIndexedEntries]
            rw [List.map_append, ih (pos + c) remSeeds hashes (entries.drop c) tail hrec]
            congr 1
            have hunit_zip : ∀ (p0 : Nat) (es : List Commit) (ss : List Seed),
                es.length = ss.length →
                (unitBlocks p0 es).map (fun x => (x.1.p, x.2)) =
                ((unitBlocks p0 (es.zip ss)).map (fun x => (x.1.p, x.2.1, x.2.2))).map (fun t => (t.1, t.2.1)) := by
              intro p0 es ss hl
              induction es generalizing p0 ss with
              | nil => cases ss with | nil => rfl | cons _ _ => simp at hl
              | cons e es' ihe =>
                cases ss with
                | nil => simp at hl
                | cons s ss' =>
                  simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
                  simp [unitBlocks, ihe (p0 + 1) ss' hl]
            exact hunit_zip pos (entries.take c)
              (expandBlockSeeds ops.ggmLeft ops.ggmRight sid ((cover pos c).zip bSeeds)) (by omega)

/-- Index-free commit-level slicing adapter over `sliceProof`: translates the commit-level `keep`
    into an index-level one and passes `redact` through unchanged, so (as in §8.1 and the Rust
    `slice_proof`) `redact = false` fails on a proof that does not carry prefix seeds. -/
def sliceByCommit {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (keep : Commit → Bool) (redact : Bool) :
    Option (PeakProof PubKey SeqId Seed Hash Commit Sig) :=
  let indexed := extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries
  let keepIdx (idx : Nat) : Bool :=
    match indexed.find? (fun p => p.1 == idx) with
    | some (_, c) => keep c
    | none        => false
  (sliceProof ops proof id keepIdx redact).map Prod.fst

private theorem find?_pairwise_unique {α : Type} {xs : List (Nat × α)}
    (hpw : xs.Pairwise (fun a b => a.1 < b.1))
    {idx : Nat} {v : α} (hm : (idx, v) ∈ xs) :
    xs.find? (fun p => p.1 == idx) = some (idx, v) := by
  induction hpw with
  | nil => cases hm
  | @cons hd tl hrel _ ih =>
    rcases hd with ⟨hdi, hdv⟩
    simp only [List.mem_cons, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | hmt
    · simp [List.find?]
    · have hlt : hdi < idx := hrel _ hmt
      have hne : (hdi == idx) = false := beq_false_of_ne (by omega)
      simp [List.find?, hne, ih hmt]

/-- Verified tracker invariant: either empty, or `compactTracker` returns ONE verified 0-hash
    `SeedMode.prefix` proof for `tr.leaves`! -/
structure ValidTracker {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) where
  state : TrackerState Commit Hash Seed SeqId Sig
  hinv  : state.leaves = [] ∨
    (∃ sid h uw pad root sig,
      state.seqId = some sid ∧
      state.latest = some (h, uw, pad, root, sig) ∧
      verifyProof ops domain
        (mkFullTreeProof author sid state.leaves.length (state.frontier.map (·.seed)) pad state.leaves sig)
        id = true)

/-- `GgmDerivable ops known s`: `s` is in `known` or is reached from it by the scheme's own GGM
    functions `ops.ggmLeft` / `ops.ggmRight` (under any sequence ID, height and position). This is
    `twinPeaksScheme`'s `CanDerive`. For symbolic seeds it is `DerivableFrom`
    (`ggmDerivable_iff_derivableFrom`). -/
inductive GgmDerivable {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig) (known : List Seed) :
    Seed → Prop where
  | base {s : Seed} : s ∈ known → GgmDerivable ops known s
  | left {s : Seed} (sid : SeqId) (h p : Nat) :
      GgmDerivable ops known s → GgmDerivable ops known (ops.ggmLeft s sid h p)
  | right {s : Seed} (sid : SeqId) (h p : Nat) :
      GgmDerivable ops known s → GgmDerivable ops known (ops.ggmRight s sid h p)
/-- Concrete `Spec.Scheme` instance for Plain-Merkle-Tree Twin Peaks, for any seed type. A secret is
    derivable from known ones when it is reachable by the scheme's own GGM functions
    (`GgmDerivable ops`). -/
def twinPeaksScheme {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig] [DecidableEq Seed]
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig) :
    Spec.Scheme Domain PubKey PrivKey Commit where
  authorOfKey    := ops.pubOf
  Proof          := PeakProof PubKey SeqId Seed Hash Commit Sig
  verify domain p :=
    (verifyProofDetail ops domain p id).map (fun (_, rev) => (p.author, rev.map (fun t => t.2.1)))
  isCompact p    := p.hashes.isEmpty
  isRedacted p   := p.seedMode == .revealed
  isSplittable p := p.seedMode == .prefix ||
    (p.seedMode == .looseStep && 2 ^ p.height - p.unwritten == 1)
  SessionSeed    := Seed
  Writer         := WriterState Commit Seed
  newWriter seed := ⟨[], seed⟩
  writerCommits w := w.commits
  sign domain sk w c :=
    let res := writerSignStep ops domain sk w [] c
    (res.1, res.2.1)
  Tracker domain author := ValidTracker ops domain author
  newTracker _ _ := ⟨⟨none, [], [], none⟩, Or.inl rfl⟩
  trackedCommits tr := tr.state.leaves
  ingest {domain author} tr proof :=
    match h : ingestProof ops domain author tr.state proof with
    | Sum.inl next =>
      .compacted ⟨next, by
        unfold ingestProof at h
        by_cases ha : (proof.author != author) = true
        · simp only [ha, ↓reduceIte] at h; cases h
        · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
          cases hv : verifyProofDetail ops domain proof id with
          | none => rw [hv] at h; cases h
          | some pair =>
            rw [hv] at h
            rcases pair with ⟨root, rev⟩
            cases rev with
            | nil => cases h
            | cons e tl =>
              cases tl with
              | cons _ _ => cases h
              | nil =>
                rcases e with ⟨k, d, _⟩
                change (if (proof.seedMode == .looseStep &&
                    (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) &&
                    k == tr.state.leaves.length) = true then _ else _) = Sum.inl next at h
                by_cases hcond : (proof.seedMode == .looseStep &&
                    (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) &&
                    k == tr.state.leaves.length) = true
                · simp only [hcond, ↓reduceIte] at h
                  cases hs : proof.seeds with
                  | nil => rw [hs] at h; cases h
                  | cons sStep rs =>
                    cases rs with
                    | cons _ _ => rw [hs] at h; cases h
                    | nil =>
                      rw [hs] at h; dsimp only at h
                      cases hta : tryAdvanceFrontier ops proof.seqId tr.state.frontier k d sStep proof.height proof.unwritten proof.pad root with
                      | none => rw [hta] at h; cases h
                      | some nextF =>
                        rw [hta] at h; dsimp only at h
                        change (if verifyProof ops domain
                            (mkFullTreeProof author proof.seqId (tr.state.leaves ++ [d]).length
                              (nextF.map (·.seed)) proof.pad (tr.state.leaves ++ [d]) proof.signature) id = true
                          then _ else _) = Sum.inl next at h
                        by_cases hfull : verifyProof ops domain
                            (mkFullTreeProof author proof.seqId (tr.state.leaves ++ [d]).length
                              (nextF.map (·.seed)) proof.pad (tr.state.leaves ++ [d]) proof.signature) id = true
                        · simp only [hfull, ↓reduceIte, Sum.inl.injEq] at h
                          subst h
                          right
                          exact ⟨proof.seqId, proof.height, proof.unwritten, proof.pad, root, proof.signature,
                            rfl, rfl, hfull⟩
                        · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h; cases h⟩
    | Sum.inr fb => .standalone fb
  compact {_ author} tr := compactTracker author tr.state
  slice p keep redact := sliceByCommit ops p keep redact
  reunite p₁ p₂ := reuniteSlices ops p₁ p₂
  Secret := Seed
  exposedSecrets p := p.seeds
  CanDerive := GgmDerivable ops
  Shape := ProofShape
  shape p := p.shape
  hiddenSpans p := p.hiddenBlocks.map (fun b => (b.p, b.size))

/-! ## 3. Helper Lemmas for In-Order Frontier Collapse, Reunification & Redaction -/

/-- `peaks (k + 1)` equals the kept blocks of `peaks k` with `endExcl ≤ (stepBlock (k + 1)).p`
    followed by `stepBlock (k + 1)`, and the merged suffix of `peaks k` tiles `[sb.p, k)`! -/
private theorem peaks_succ_decomp (k : Nat) :
    let n := k + 1
    let sb := stepBlock n
    let kept := (peaks k).filter (fun b => decide (b.endExcl ≤ sb.p))
    let merged := (peaks k).filter (fun b => decide (sb.p ≤ b.p))
    peaks k = kept ++ merged ∧
    kept ++ [sb] = peaks n ∧
    ValidTiling sb.p (k - sb.p) merged ∧
    (∀ b ∈ merged, b.h ≤ sb.h ∧ b.SubsetOf sb) := by
  intro n sb kept merged
  have hn1 : 1 ≤ n := by omega
  have hsb_al : sb.Aligned := stepBlock_aligned n hn1
  have hsb_end : sb.endExcl = n := stepBlock_endExcl n hn1
  have hsb_pos : 0 < sb.size := sb.size_pos
  have hsb_p_le : sb.p ≤ k := by dsimp [Peak.endExcl] at hsb_end; omega
  have hvt_k : ValidTiling 0 k (peaks k) := cover_validTiling 0 k
  have hdec_k : StrictlyDecreasingHeights (peaks k) := peaks_decreasing k
  -- Every block `b ∈ peaks k` is either wholly left of `sb.p` (`b.endExcl ≤ sb.p`) or starts at `≥ sb.p`!
  -- Why can't any `b ∈ peaks k` straddle `sb.p` (`b.p < sb.p < b.endExcl`)?
  -- Because `sb.p` is a multiple of `2^sb.h` (`sb.Aligned`), so any aligned block straddling `sb.p`
  -- has `b.h > sb.h`, hence `b.endExcl ≥ sb.p + 2^sb.h = n = k + 1 > k`, contradicting `b.endExcl ≤ k`!
  have hno_straddle : ∀ b ∈ peaks k, b.endExcl ≤ sb.p ∨ sb.p ≤ b.p := by
    intro b hb
    by_cases hle : sb.p ≤ b.p
    · exact Or.inr hle
    · left
      have hbal := validTiling_mem_aligned hvt_k hb
      have hbnd := ValidTiling.mem_bounds hvt_k hb
      refine Classical.byContradiction fun hgt => ?_
      by_cases hbh : b.h ≤ sb.h
      · rcases aligned_disjoint_or_subset b sb hbal hsb_al hbh with hd1 | hd2 | hsub
        · omega
        · have := b.size_pos; dsimp [Peak.endExcl] at *; omega
        · dsimp [Peak.SubsetOf] at hsub; omega
      · have hsb_lt : sb.h ≤ b.h := by omega
        rcases aligned_disjoint_or_subset sb b hsb_al hbal hsb_lt with hd1 | hd2 | hsub
        · dsimp [Peak.endExcl] at *; omega
        · omega
        · dsimp [Peak.SubsetOf, Peak.endExcl] at hsub hsb_end hbnd; omega
  -- Split `peaks k = kept ++ merged` by induction on `ValidTiling`!
  have hsplit_vt : ∀ {p0 r0 : Nat} {bs : List Peak},
      ValidTiling p0 r0 bs →
      (∀ b ∈ bs, b.endExcl ≤ sb.p ∨ sb.p ≤ b.p) →
      bs = bs.filter (fun b => decide (b.endExcl ≤ sb.p)) ++
           bs.filter (fun b => decide (sb.p ≤ b.p)) ∧
      (∀ b ∈ bs.filter (fun b => decide (b.endExcl ≤ sb.p)), b.endExcl ≤ sb.p) ∧
      (p0 ≤ sb.p → sb.p ≤ p0 + r0 →
        ValidTiling p0 (sb.p - p0) (bs.filter (fun b => decide (b.endExcl ≤ sb.p))) ∧
        ValidTiling sb.p (p0 + r0 - sb.p) (bs.filter (fun b => decide (sb.p ≤ b.p)))) := by
    intro p0 r0 bs ht
    induction ht with
    | nil p1 =>
      intro _
      refine ⟨rfl, (by intro _ h; cases h), fun h1 h2 => ?_⟩
      have heq : sb.p = p1 := by omega
      subst heq; simp only [Nat.sub_self, Nat.add_zero]
      exact ⟨ValidTiling.nil _, ValidTiling.nil _⟩
    | @cons p1 r1 b0 rest0 hp0 hal0 hle0 htail0 iht =>
      intro hns
      rcases iht (fun b hb => hns b (List.mem_cons_of_mem _ hb)) with ⟨heqR, hkeptR, hvtR⟩
      rcases hns b0 (List.mem_cons_self ..) with hleft | hright
      · have hnotR : ¬ (sb.p ≤ b0.p) := by have := b0.size_pos; dsimp [Peak.endExcl] at hleft; omega
        simp only [List.filter_cons, hleft, decide_true, hnotR, decide_false, List.cons_append]
        refine ⟨congrArg (b0 :: ·) heqR, ?_, fun h1 h2 => ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | h
          · exact hleft
          · exact hkeptR b h
        · have hb0_end : p1 + b0.size ≤ sb.p := by dsimp [Peak.endExcl] at hleft; omega
          rcases hvtR hb0_end (by omega) with ⟨htL, htR⟩
          refine ⟨ValidTiling.cons b0 hp0 hal0 (by omega) ?_, ?_⟩
          · rw [show sb.p - p1 - b0.size = sb.p - (p1 + b0.size) by omega]; exact htL
          · rw [show p1 + r1 - sb.p = p1 + b0.size + (r1 - b0.size) - sb.p by omega]; exact htR
      · -- `sb.p ≤ b0.p`: ALL remaining blocks in `rest0` also have `sb.p ≤ b.p`, so `kept = []`!
        have hnotL : ¬ (b0.endExcl ≤ sb.p) := by have := b0.size_pos; dsimp [Peak.endExcl]; omega
        have hall_R : ∀ b ∈ rest0, ¬ (b.endExcl ≤ sb.p) ∧ sb.p ≤ b.p := by
          intro b hb
          have hbnd := ValidTiling.mem_bounds htail0 hb
          have := b.size_pos; have := b0.size_pos; dsimp [Peak.endExcl] at hbnd ⊢
          exact ⟨by omega, by omega⟩
        have hkept_nil : rest0.filter (fun b => decide (b.endExcl ≤ sb.p)) = [] := by
          rw [List.filter_eq_nil_iff]; intro b hb; simp [(hall_R b hb).1]
        have hmerg_all : rest0.filter (fun b => decide (sb.p ≤ b.p)) = rest0 := by
          rw [List.filter_eq_self]; intro b hb; simp [(hall_R b hb).2]
        simp only [List.filter_cons, hnotL, decide_false, hright, decide_true, hkept_nil, hmerg_all, List.nil_append]
        refine ⟨rfl, (by intro _ h; cases h), fun h1 h2 => ?_⟩
        have heq_p : sb.p = p1 := by omega
        subst heq_p
        refine ⟨by rw [Nat.sub_self]; exact ValidTiling.nil _, ?_⟩
        rw [show sb.p + r1 - sb.p = r1 by omega]
        exact ValidTiling.cons b0 hp0 hal0 hle0 htail0
  rcases hsplit_vt hvt_k hno_straddle with ⟨hkm_eq, hkept_le, hvt_both⟩
  rcases hvt_both (Nat.zero_le _) (by omega) with ⟨hvt_kept, hvt_merged⟩
  rw [Nat.sub_zero] at hvt_kept
  rw [Nat.zero_add] at hvt_merged
  -- Show `kept ++ [sb]` is a `ValidTiling 0 n` with `StrictlyDecreasingHeights`, hence `= peaks n`!
  have hvt_new : ValidTiling 0 n (kept ++ [sb]) := by
    have hvt_sb : ValidTiling (0 + sb.p) sb.size [sb] := by
      rw [Nat.zero_add]
      refine ValidTiling.cons sb rfl hsb_al (Nat.le_refl _) ?_
      rw [Nat.sub_self]; exact ValidTiling.nil _
    have h1 := ValidTiling.append hvt_kept hvt_sb
    have heq_n : sb.p + sb.size = n := hsb_end
    rwa [heq_n] at h1
  have hdec_new : StrictlyDecreasingHeights (kept ++ [sb]) := by
    -- Every `b ∈ kept` has `b.h > sb.h` (because `b.endExcl ≤ sb.p`, `b` is in `peaks k` with `2^sb.h ∣ sb.p`,
    -- and if `b.h ≤ sb.h`, wait: `kept` is a prefix of `peaks k`, so `kept` has `StrictlyDecreasingHeights`;
    -- let `last` be the last element of `kept` -> `last.endExcl = sb.p`, so `2^sb.h ∣ sb.p`, wait:
    -- `last` ended at `sb.p`, so `last.p + 2^last.h = sb.p`! If `last.h ≤ sb.h`, then `last.h < sb.h`?
    -- If `last.h = sb.h`: `2^(sb.h+1) ∣ last.p + 2^sb.h = sb.p` -> no, `2^(sb.h+1) ∣ sb.p + 2^sb.h = n`, contradicting `sb.h = stepHeight n n`!
    -- Even simpler: `kept` tiles `[0, sb.p)` and `StrictlyDecreasingHeights kept` => `kept = peaks sb.p`!
    -- Every block in `peaks sb.p` has `2^b.h` appearing in the binary expansion of `sb.p`; since `2^(sb.h+1) ∣ n` is FALSE
    -- and `sb.p = n - 2^sb.h`, `2^(sb.h + 1) ∣ sb.p`! Therefore EVERY block of `peaks sb.p` has `b.h ≥ sb.h + 1 > sb.h`!)
    have hdiv_sbp : 2 ^ (sb.h + 1) ∣ sb.p := by
      have hdiv_n : 2 ^ sb.h ∣ n := stepHeight_dvd n n
      rcases hdiv_n with ⟨q, hq⟩
      have hq_odd : q % 2 = 1 := by
        refine Classical.byContradiction fun heven => ?_
        have hq2 : q % 2 = 0 := by omega
        have hdiv_next : 2 ^ (sb.h + 1) ∣ n := by
          refine ⟨q / 2, ?_⟩
          rw [Nat.pow_succ, Nat.mul_assoc, show 2 * (q / 2) = q by omega, ← hq]
        have hle_next : 2 ^ (sb.h + 1) ≤ n := by
          rcases hdiv_next with ⟨r, hr⟩
          cases r with
          | zero => simp at hr
          | succ r' => rw [hr]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        have hmax := stepHeight_maximal n n (sb.h + 1) hn1 hdiv_next hle_next
        dsimp [sb, stepBlock] at hmax; omega
      have hsb_p_eq : sb.p = 2 ^ sb.h * (q - 1) := by
        have h1 : sb.p + 2 ^ sb.h = 2 ^ sb.h * q := by dsimp [Peak.endExcl, Peak.size] at hsb_end; omega
        cases q with
        | zero => simp at hq
        | succ q' => simp [Nat.mul_succ] at h1 ⊢; omega
      refine ⟨(q - 1) / 2, ?_⟩
      rw [hsb_p_eq, Nat.pow_succ, Nat.mul_assoc, show 2 * ((q - 1) / 2) = q - 1 by omega]
    -- Every block in `kept` has `b.h > sb.h` (because `2^(sb.h + 1) ∣ sb.p` and `kept = peaks sb.p`)!
    have hdec_kept : StrictlyDecreasingHeights kept := by
      have hpref : ∀ {xs ys : List Peak}, StrictlyDecreasingHeights (xs ++ ys) → StrictlyDecreasingHeights xs := by
        intro xs ys h
        induction xs with
        | nil => exact StrictlyDecreasingHeights.nil
        | cons x rest ihx =>
          cases rest with
          | nil => exact StrictlyDecreasingHeights.single x
          | cons x₂ rest₂ =>
            cases h with
            | cons hlt hr => exact StrictlyDecreasingHeights.cons hlt (ihx hr)
      rw [hkm_eq] at hdec_k; exact hpref hdec_k
    have hkept_gt : ∀ b ∈ kept, sb.h < b.h := by
      -- Since `kept` is a `ValidTiling 0 sb.p` with `StrictlyDecreasingHeights`, `kept = peaks sb.p`!
      have hkept_eq : kept = peaks sb.p :=
        validTiling_decreasing_unique hvt_kept (cover_validTiling 0 sb.p) hdec_kept (peaks_decreasing sb.p)
      -- Every block in `cover p0 r0` when `2^(sb.h+1) ∣ p0` and `2^(sb.h+1) ∣ r0` has `b.h ≥ sb.h + 1`!
      have hcover_ge : ∀ p0 r0, 2 ^ (sb.h + 1) ∣ p0 → 2 ^ (sb.h + 1) ∣ r0 →
          ∀ b ∈ cover p0 r0, sb.h < b.h := by
        intro p0 r0
        induction r0 using Nat.strongRecOn generalizing p0 with
        | _ r0 ih =>
          intro hp0 hr0 b hb
          rw [cover.eq_def] at hb
          split at hb
          · cases hb
          · next hr0_ne =>
            have hr0_pos : 0 < r0 := Nat.pos_of_ne_zero hr0_ne
            have hle_pow : 2 ^ (sb.h + 1) ≤ r0 := by
              rcases hr0 with ⟨q, hq⟩
              cases q with | zero => simp at hq; omega | succ q' => rw [hq]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
            have hsh_ge : sb.h + 1 ≤ stepHeight p0 r0 := stepHeight_maximal p0 r0 (sb.h + 1) hr0_pos hp0 hle_pow
            simp only [List.mem_cons] at hb
            rcases hb with rfl | htl
            · dsimp; omega
            · have hstep_div : 2 ^ (sb.h + 1) ∣ 2 ^ stepHeight p0 r0 := Nat.pow_dvd_pow 2 hsh_ge
              have hstep_pos : 0 < 2 ^ stepHeight p0 r0 := Nat.two_pow_pos _
              exact ih (r0 - 2 ^ stepHeight p0 r0) (by omega) (p0 + 2 ^ stepHeight p0 r0)
                (Nat.dvd_add hp0 hstep_div) (Nat.dvd_sub hr0 hstep_div) b htl
      rw [hkept_eq]
      exact hcover_ge 0 sb.p (Nat.dvd_zero _) hdiv_sbp
    -- Append `[sb]` to `StrictlyDecreasingHeights kept` where all elements have `b.h > sb.h`!
    have happ_dec : ∀ xs, StrictlyDecreasingHeights xs → (∀ b ∈ xs, sb.h < b.h) →
        StrictlyDecreasingHeights (xs ++ [sb]) := by
      intro xs hdx hgt
      induction hdx with
      | nil => exact StrictlyDecreasingHeights.single sb
      | single x => exact StrictlyDecreasingHeights.cons (hgt x (List.mem_cons_self ..)) (StrictlyDecreasingHeights.single sb)
      | cons hlt hr ih =>
        exact StrictlyDecreasingHeights.cons hlt (ih (fun b hb => hgt b (List.mem_cons_of_mem _ hb)))
    exact happ_dec kept hdec_kept hkept_gt
  have hpeaks_eq : kept ++ [sb] = peaks n :=
    validTiling_decreasing_unique hvt_new (cover_validTiling 0 n) hdec_new (peaks_decreasing n)
  refine ⟨hkm_eq, hpeaks_eq, hvt_merged, ?_⟩
  intro b hb
  have hbnd := ValidTiling.mem_bounds hvt_merged hb
  have hsub_b : b.SubsetOf sb := by dsimp [Peak.SubsetOf, Peak.endExcl] at hbnd hsb_end ⊢; omega
  have hh_le : b.h ≤ sb.h := by
    have hpow : 2 ^ b.h ≤ 2 ^ sb.h := by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsub_b; omega
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
  exact ⟨hh_le, hsub_b⟩

/-! ## 4. Main Refinement Theorems

  §4.1 proves the laws of `Spec.SatisfiesAuthSpec` for any seed type; §4.2 proves the laws of
  `Spec.SatisfiesSecrecySpec` for symbolic seeds; §4.3 combines them into `Spec.SatisfiesSpec`. -/

/-- Cryptographic assumptions for authenticity (explicit premises, zero axioms): collision
    resistance, idealised as injectivity and domain separation of the hashes
    (`CollisionResistant`), and unforgeability of signatures relative to the log of honestly
    signed trees (`EufCma`). Meaningful for any seed type. -/
structure SoundCrypto {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (signedTrees : List (SignedTree Domain Commit Hash Seed SeqId PubKey)) : Prop where
  cr         : CollisionResistant ops
  euf        : EufCma ops signedTrees

/-- Assumptions of the symbolic secrecy model (explicit premises, zero axioms), stated for
    symbolic seeds `SymSeed SeqId`. Only the secrecy laws (§4.2) use them. -/
structure SymbolicSeeds {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey)) : Prop where
  /-- Every honest tree's leaf salts and padding pad come from one root key `K_root`:
      `salt[idx] = GGM(K_root)[idx]`, derived under the tree's own `seqId`, and
      `pad = hashPad K_root n` (§3.2, §3.3). -/
  honestSeed : ∀ st ∈ signedTrees,
    ∃ rootSeed : SymSeed SeqId,
      st.pad = ops.hashPad rootSeed st.n ∧
      ∀ idx d s, idx < st.n → (idx, (d, s)) ∈ treeLeaves st.tree →
        s = deriveSubseed ops.ggmLeft ops.ggmRight st.seqId 64 0 rootSeed 0 idx
  /-- Symbolic domain separation of the padding pad (`K_PAD` vs. `K_GGM_L` / `K_GGM_R`):
      `hashPad K_root n` is not a GGM descendant of any proper sub-block seed of `K_root`
      (under any sequence ID),
      so no seed a proof can carry derives the pad. -/
  padSeparated : ∀ (rootSeed : SymSeed SeqId) (sid : SeqId) (n h p : Nat), h < 64 →
    ¬ IsSeedDescendant (deriveSubseed ops.ggmLeft ops.ggmRight sid 64 0 rootSeed h p)
        (ops.hashPad rootSeed n)
/-- Written `(commit, secret)` entry extractor (leaf indices `< n`) shared by `signedTreeToBatch`
    and `pairwise_mem_sublist`. -/
def leafWrittenEntry {Commit Seed : Type} (n : Nat) (p : Nat × (Commit × Seed)) : Option (Commit × Seed) :=
  if p.1 < n then some p.2 else none

def signedTreeToBatch {Domain Commit Hash Seed SeqId PubKey : Type}
    (st : SignedTree Domain Commit Hash Seed SeqId PubKey) :
    Spec.SignedBatch Domain PubKey Commit Seed :=
  { domain  := st.domain
    author  := st.author
    entries := (treeLeaves st.tree).filterMap (leafWrittenEntry st.n)
    padding := some st.pad }

/-- Helper: indices in `treeLeaves (t : DyadicTree L h p)` are strictly increasing! -/
private theorem treeLeaves_pairwise {L : Type} {h p : Nat} (t : DyadicTree L h p) :
    (treeLeaves t).Pairwise (fun a b => a.1 < b.1) ∧
    ∀ x ∈ treeLeaves t, p ≤ x.1 ∧ x.1 < p + 2 ^ h := by
  induction t with
  | leaf p₀ v => exact ⟨List.Pairwise.cons (by intro _ hm; cases hm) List.Pairwise.nil, by intro x hx; simp [treeLeaves] at hx; subst hx; simp⟩
  | @node h' p' l r ihl ihr =>
    rcases ihl with ⟨hpwl, hbl⟩
    rcases ihr with ⟨hpwr, hbr⟩
    refine ⟨?_, ?_⟩
    · simp only [treeLeaves, List.pairwise_append]
      exact ⟨hpwl, hpwr, fun a ha b hb => by have := hbl a ha; have := hbr b hb; omega⟩
    · intro x hx
      simp only [treeLeaves, List.mem_append] at hx
      rcases hx with hl | hr
      · have := hbl x hl; rw [Nat.pow_succ]; omega
      · have := hbr x hr; rw [Nat.pow_succ]; omega

/-- Helper: any strictly increasing list of `(idx, d, s)` whose `(idx, .written d s)` all belong
    to `treeLeaves t` has `map (·.2.1)` a `Sublist` of `(signedTreeToBatch st).commits`! -/
private theorem pairwise_mem_sublist {Commit Seed : Type} (n : Nat)
    (xs : List (Nat × Commit × Seed)) (ys : List (Nat × (Commit × Seed)))
    (hpx : xs.Pairwise (fun a b => a.1 < b.1))
    (hpy : ys.Pairwise (fun a b => a.1 < b.1))
    (hsub : ∀ t ∈ xs, t.1 < n ∧ (t.1, (t.2.1, t.2.2)) ∈ ys) :
    (xs.map fun t => t.2.1).Sublist
      ((ys.filterMap (leafWrittenEntry n)).map Prod.fst) := by
  induction hpy generalizing xs with
  | nil =>
    cases xs with
    | nil => exact List.Sublist.slnil
    | cons x _ => cases (hsub x (List.mem_cons_self ..)).2
  | @cons y ytl hyrel _ ihy =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons x xtl =>
      have hx_lt := (hsub x (List.mem_cons_self ..)).1
      have hx_in := (hsub x (List.mem_cons_self ..)).2
      simp only [List.mem_cons] at hx_in
      rcases hx_in with hxy | hx_tl
      · -- `y = (x.1, (x.2.1, x.2.2))`!
        rw [← hxy]
        simp only [List.filterMap_cons, List.map_cons, leafWrittenEntry, hx_lt, ↓reduceIte]
        apply List.Sublist.cons₂
        rcases List.pairwise_cons.mp hpx with ⟨hxrel, hpx_tl⟩
        apply ihy xtl hpx_tl
        intro t ht
        have ht_lt := (hsub t (List.mem_cons_of_mem _ ht)).1
        have ht_in := (hsub t (List.mem_cons_of_mem _ ht)).2
        simp only [List.mem_cons] at ht_in
        rcases ht_in with heq | htl_m
        · rw [← hxy] at heq; injection heq with hidx; have := hxrel t ht; omega
        · exact ⟨ht_lt, htl_m⟩
      · -- `x` is in `ytl`, so `y.1 < x.1` and every `t ∈ x :: xtl` is also in `ytl`!
        have hall_tl : ∀ t ∈ x :: xtl, t.1 < n ∧ (t.1, (t.2.1, t.2.2)) ∈ ytl := by
          intro t ht
          have ht_lt := (hsub t ht).1
          have ht_in := (hsub t ht).2
          simp only [List.mem_cons] at ht_in
          rcases ht_in with heq | htl_m
          · have hlt_x : y.1 < x.1 := hyrel _ hx_tl
            rcases List.mem_cons.mp ht with rfl | ht'
            · have := congrArg Prod.fst heq; dsimp at this; omega
            · have h1 := (List.pairwise_cons.mp hpx).1 t ht'; have := congrArg Prod.fst heq; dsimp at this; omega
          · exact ⟨ht_lt, htl_m⟩
        have ih_sub := ihy (x :: xtl) hpx hall_tl
        rw [List.filterMap_cons]
        by_cases hy1 : y.1 < n
        · simp only [leafWrittenEntry, hy1, ↓reduceIte, List.map_cons]
          exact List.Sublist.cons _ ih_sub
        · simp only [leafWrittenEntry, hy1, ↓reduceIte]; exact ih_sub

/-! ### Count-Hiding Helpers (`redaction_hides_count_shape`, `redaction_hides_count_opaque`) -/

/-- Counts in the bucket `(2^k / 2, 2^k]` all get tree height `k`. -/
theorem treeHeight_eq_of_bucket : ∀ (k n : Nat), n ≤ 2 ^ k → 2 ^ k < 2 * n → treeHeight n = k := by
  intro k
  induction k with
  | zero =>
    intro n h1 h2
    have : n = 1 := by simp at h1 h2; omega
    subst this
    unfold treeHeight; simp
  | succ k ih =>
    intro n h1 h2
    rw [Nat.pow_succ] at h1 h2
    have hk := Nat.two_pow_pos k
    have hn : ¬ n ≤ 1 := by omega
    unfold treeHeight
    simp only [hn, ↓reduceIte]
    rw [ih ((n + 1) / 2) (by omega) (by omega)]
    omega

/-- Leaf indices of a dyadic tree are exactly `p, p + 1, …, p + 2^h - 1`, in order. -/
theorem treeLeaves_map_fst {L : Type} {h p : Nat} (t : DyadicTree L h p) :
    (treeLeaves t).map Prod.fst = List.range' p (2 ^ h) := by
  induction t with
  | leaf p₀ v => simp [treeLeaves]
  | @node h' p' l r ihl ihr =>
    simp only [treeLeaves, List.map_append, ihl, ihr]
    rw [List.range'_append_1, Nat.pow_succ]
    congr 1
    omega

/-- In a leaf list indexed `k, k + 1, …`, the written entry extractor keeps exactly the leaves
    with index `< n`, so leaf `i < n` sits at batch position `i - k`. -/
theorem filterMap_leafWrittenEntry_getElem? {Commit Seed : Type} (n : Nat) :
    ∀ (L : List (Nat × (Commit × Seed))) (k m : Nat), L.map Prod.fst = List.range' k m →
      ∀ i v, (i, v) ∈ L → i < n → (L.filterMap (leafWrittenEntry n))[i - k]? = some v := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ hm; cases hm
  | cons x xs ih =>
    intro k m hL i v hm hi
    cases m with
    | zero => simp at hL
    | succ m =>
      simp only [List.map_cons, List.range'_succ, List.cons.injEq] at hL
      rcases hL with ⟨hx, hxs⟩
      rcases List.mem_cons.mp hm with heq | htl
      · subst heq
        dsimp at hx; subst hx
        simp [leafWrittenEntry, hi]
      · have hge : k + 1 ≤ i := by
          have : i ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(i, v), htl, rfl⟩
          rw [hxs, List.mem_range'_1] at this
          omega
        have hkn : x.1 < n := by omega
        have := ih (k + 1) m hxs i v htl hi
        rw [List.filterMap_cons]
        simp only [leafWrittenEntry, hkn, ↓reduceIte]
        rw [show i - k = (i - (k + 1)) + 1 by omega]
        simpa using this

/-- …and there are at most `n - k` written entries. -/
theorem filterMap_leafWrittenEntry_length {Commit Seed : Type} (n : Nat) :
    ∀ (L : List (Nat × (Commit × Seed))) (k m : Nat), L.map Prod.fst = List.range' k m →
      (L.filterMap (leafWrittenEntry n)).length ≤ n - k := by
  intro L
  induction L with
  | nil => intro _ _ _; simp
  | cons x xs ih =>
    intro k m hL
    cases m with
    | zero => simp at hL
    | succ m =>
      simp only [List.map_cons, List.range'_succ, List.cons.injEq] at hL
      rcases hL with ⟨hx, hxs⟩
      have := ih (k + 1) m hxs
      rw [List.filterMap_cons]
      by_cases hkn : x.1 < n
      · simp only [leafWrittenEntry, hkn, ↓reduceIte, List.length_cons]; omega
      · simp only [leafWrittenEntry, hkn, ↓reduceIte]; omega

/-- Looking up index `i` among unit blocks numbered from `pos`. -/
theorem find?_unitBlocks {Commit : Type} : ∀ (L : List Commit) (pos i : Nat),
    ((unitBlocks pos L).map (fun x => (x.1.p, x.2))).find? (fun q => q.1 == i) =
      if pos ≤ i then (L[i - pos]?).map (fun c => (i, c)) else none := by
  intro L
  induction L with
  | nil => intro pos i; simp [unitBlocks]
  | cons c cs ih =>
    intro pos i
    simp only [unitBlocks, List.map_cons, List.find?_cons]
    by_cases hpi : pos = i
    · subst hpi; simp
    · have hne : (pos == i) = false := beq_false_of_ne hpi
      simp only [hne, ih (pos + 1) i]
      by_cases hlt : pos + 1 ≤ i
      · have h1 : pos ≤ i := by omega
        simp only [hlt, h1, ↓reduceIte]
        rw [show i - pos = (i - (pos + 1)) + 1 by omega]
        simp
      · have h1 : ¬ pos ≤ i := by omega
        simp [hlt, h1]

/-- A compacted proof is the full-tree proof of the tracked commits. -/
theorem compactTracker_eq_single {Commit Hash Seed SeqId PubKey Sig : Type}
    (author : PubKey) (tr : TrackerState Commit Hash Seed SeqId Sig)
    (p : PeakProof PubKey SeqId Seed Hash Commit Sig)
    (h : compactTracker author tr = [p]) :
    ∃ sid seeds pad sig, p = mkFullTreeProof author sid tr.leaves.length seeds pad tr.leaves sig := by
  unfold compactTracker at h
  split at h
  · split at h
    · cases h
    · simp only [List.cons.injEq, and_true] at h
      exact ⟨_, _, _, _, h.symm⟩
  · cases h

/-- Commit-level redaction of a full-tree proof is index-level redaction with the commit mask. -/
theorem sliceByCommit_fullTree {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (author : PubKey) (sid : SeqId) (L : List Commit) (seeds : List Seed)
    (pad : Option Seed) (sig : Sig) (keep : Commit → Bool) :
    sliceByCommit ops (mkFullTreeProof author sid L.length seeds pad L sig) keep true =
      (sliceProof ops (mkFullTreeProof author sid L.length seeds pad L sig) id
        (fun i => (L.map keep).getD i false) true).map Prod.fst := by
  unfold sliceByCommit
  dsimp only
  congr 2
  funext i
  have hidx : extractIndexedEntries 0
      (expandRuns (mkFullTreeProof (Hash := Hash) author sid L.length seeds pad L sig).firstHidden
        (mkFullTreeProof (Hash := Hash) author sid L.length seeds pad L sig).runLengths)
      (mkFullTreeProof (Hash := Hash) author sid L.length seeds pad L sig).entries =
      (unitBlocks 0 L).map (fun x => (x.1.p, x.2)) := by
    simp [mkFullTreeProof, expandRuns, extractIndexedEntries]
  rw [hidx, find?_unitBlocks]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  cases hL : L[i]? with
  | none => simp [List.getD_eq_getElem?_getD, hL]
  | some c => simp [List.getD_eq_getElem?_getD, hL]

theorem getD_map_false_lt {α : Type} (L : List α) (f : α → Bool) (i : Nat)
    (h : (L.map f).getD i false = true) : i < L.length := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hL : L[i]? with
  | none => simp [hL] at h
  | some _ => exact (List.getElem?_eq_some_iff.mp hL).1


/-! ### 4.1 Authenticity and Correctness, for Any Seed Type

  Each law of `Spec.SatisfiesAuthSpec` is proved here as a separate theorem about
  `twinPeaksScheme ops`, for any `Seed`, taking exactly the hypotheses its proof uses:
  - `twinPeaks_unforgeable`: `CollisionResistant ops` and `EufCma ops signedTrees`;
  - `twinPeaks_sign_complete`, `twinPeaks_in_order_compacts`: `LawfulCrypto ops`;
  - every other law (`newWriter_empty` and `newTracker_empty` hold by `rfl`): none. -/

section General

variable {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
  [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig] [DecidableEq Seed]
  (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
/-- `unforgeable`, under `CollisionResistant` and `EufCma`. -/
theorem twinPeaks_unforgeable
    (signedTrees : List (SignedTree Domain Commit Hash Seed SeqId PubKey))
    (hcr : CollisionResistant ops) (heuf : EufCma ops signedTrees) :
    ∀ domain proof author commits,
      (twinPeaksScheme ops).Authenticates domain proof author commits →
      commits ≠ [] ∧
      ∃ batch ∈ signedTrees.map signedTreeToBatch,
        batch.domain = domain ∧
        batch.author = author ∧
        commits.Sublist batch.commits := by
  intro domain proof author commits hauth
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth
  cases hver : verifyProofDetail ops domain proof id with
  | none => simp [hver] at hauth
  | some pair =>
    rcases pair with ⟨root, rev⟩
    simp only [hver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth
    rcases hauth with ⟨rfl, hcomm_eq⟩
    subst hcomm_eq
    rcases verifyProof_sound ops hcr signedTrees heuf domain proof id root rev hver with
      ⟨st, hst_mem, hdom, hauth_st, _, _, _, hrev_in⟩
    -- Extract `rev ≠ []` and `rev.Pairwise (<)` from `verifyProofDetail`!
    have hrev_ne : rev ≠ [] := by
      unfold verifyProofDetail at hver
      cases hhdr : headerChecksOk ops proof with
      | false => simp [hhdr] at hver
      | true =>
        rcases headerChecksOk_unpack ops proof hhdr with ⟨_, _, _, _, _, _, he_ne⟩
        simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
        cases hwc : wideCoverForProof proof with
        | none => simp [hwc] at hver
        | some wcP =>
          simp only [hwc] at hver
          cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
          | none => simp [hpr] at hver
          | some parsed =>
            simp only [hpr] at hver
            by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
            · simp [hrem] at hver
            · have hremE : parsed.remEntries = [] := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
                exact Classical.byContradiction fun h => hrem (Or.inr h)
              have hme := parseRuns_revealed_entries ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths)
                wcP.2 proof.hashes proof.entries parsed hpr hremE
              have hrev_eq : parsed.revealed = rev := by
                simp only [hrem] at hver
                cases hstk : feedBlocks ops.hashNode []
                    ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                      fun bh => (bh.1.h, bh.2)) with
                | nil => rw [hstk] at hver; cases hver
                | cons hd tl =>
                  cases tl with
                  | cons _ _ => rw [hstk] at hver; cases hver
                  | nil =>
                    rw [hstk] at hver; dsimp only at hver
                    by_cases hc : (hd.1 == proof.height &&
                        ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                    · simp only [hc, ↓reduceIte] at hver; injection hver with hp; exact congrArg Prod.snd hp
                    · simp only [hc, ↓reduceIte] at hver; cases hver
              intro hnil; rw [hrev_eq, hnil] at hme; exact he_ne hme.symm
    have hrev_pw : rev.Pairwise (fun a b => a.1 < b.1) := by
      unfold verifyProofDetail at hver
      cases hhdr : headerChecksOk ops proof with
      | false => simp [hhdr] at hver
      | true =>
        simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
        cases hwc : wideCoverForProof proof with
        | none => simp [hwc] at hver
        | some wcP =>
          simp only [hwc] at hver
          cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
          | none => simp [hpr] at hver
          | some parsed =>
            simp only [hpr] at hver
            by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
            · simp [hrem] at hver
            · simp only [hrem] at hver
              cases hstk : feedBlocks ops.hashNode []
                  ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                    fun bh => (bh.1.h, bh.2)) with
              | nil => rw [hstk] at hver; cases hver
              | cons hd tl =>
                cases tl with
                | cons _ _ => rw [hstk] at hver; cases hver
                | nil =>
                  rw [hstk] at hver; dsimp only at hver
                  by_cases hc : (hd.1 == proof.height &&
                      ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                  · simp only [hc, ↓reduceIte] at hver; injection hver with hp
                    have hrev_eq : parsed.revealed = rev := congrArg Prod.snd hp
                    rw [← hrev_eq]
                    exact (parseRuns_revealed_spec ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths)
                      wcP.2 proof.hashes proof.entries parsed hpr).2.1
                  · simp only [hc, ↓reduceIte] at hver; cases hver
    refine ⟨by intro h; exact hrev_ne (List.map_eq_nil_iff.mp h),
      signedTreeToBatch st, List.mem_map.mpr ⟨st, hst_mem, rfl⟩, hdom, hauth_st, ?_⟩
    exact pairwise_mem_sublist st.n rev (treeLeaves st.tree) hrev_pw (treeLeaves_pairwise st.tree).1
      (fun t ht => hrev_in t.1 t.2.1 t.2.2 ht)

/-- `sign_complete`, under `LawfulCrypto`. -/
theorem twinPeaks_sign_complete (hlawful : LawfulCrypto ops) :
    ∀ domain sk writer c,
      ((twinPeaksScheme ops).writerCommits writer).length + 1 ≤ 2 ^ 63 →
      let (writer', proof) := (twinPeaksScheme ops).sign domain sk writer c
      (twinPeaksScheme ops).writerCommits writer' = (twinPeaksScheme ops).writerCommits writer ++ [c] ∧
      (twinPeaksScheme ops).Authenticates domain proof ((twinPeaksScheme ops).authorOfKey sk) [c] := by
  intro domain sk w c hmax
  have hmax' : (w.commits ++ [] ++ [c]).length ≤ 2 ^ 63 := by simp at hmax ⊢; exact hmax
  rcases writerSignStep_verifies ops hlawful domain sk w [] c hmax' with ⟨hcomm, hver⟩
  refine ⟨by simpa [twinPeaksScheme] using hcomm, ?_⟩
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme]
  rw [hver]
  simp [writerSignStep, mkLooseTreeProof]

/-- `in_order_compacts`, under `LawfulCrypto`. -/
theorem twinPeaks_in_order_compacts (hlawful : LawfulCrypto ops) :
    ∀ domain sk seed commits,
      commits.length ≤ 2 ^ 63 →
      ∃ tracker,
        (twinPeaksScheme ops).streamSession domain sk seed commits = some tracker ∧
        (twinPeaksScheme ops).trackedCommits tracker = commits := by
  intro domain sk seed commits hmax
  -- Prove a strengthened invariant over `streamSession.go`:
  -- At every step `w.commits = acc` (`acc ++ rest = commits`), `tr.state` tracks `acc` with exact
  -- `frontier` matching `peaks acc.length`, exact `buildTree` roots, and exact `deriveSubseed 64 0 seed`!
  let dflt : Commit → Commit := id
  have hgo : ∀ (acc rest : List Commit) (tr : ValidTracker ops domain (ops.pubOf sk)),
      acc.length + rest.length ≤ 2 ^ 63 →
      tr.state.leaves = acc →
      (acc = [] → tr.state.seqId = none ∧ tr.state.frontier = []) →
      (acc ≠ [] → tr.state.seqId = some (ops.hashSeq seed)) →
      tr.state.frontier.map (·.peak) = peaks acc.length →
      (∀ e ∈ tr.state.frontier,
        e.seed = deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed e.peak.h e.peak.p ∧
        ∀ (fb : Commit),
          e.root = treeHash (hashTreeLeaf ops (ops.hashSeq seed)) ops.hashNode
            (buildTree (seqLeafFn ops acc fb seed) e.peak.h e.peak.p)) →
      ∃ trEnd,
        Spec.Scheme.streamSession.go (twinPeaksScheme ops) domain sk ⟨acc, seed⟩ tr rest = some trEnd ∧
        trEnd.state.leaves = acc ++ rest := by
    intro acc rest
    induction rest generalizing acc with
    | nil =>
      intro tr _ hlv _ _ _ _
      exact ⟨tr, rfl, by rw [hlv, List.append_nil]⟩
    | cons c rest' ih =>
      intro tr hlen hlv hempty hne_sid hfpk hfe
      dsimp only [Spec.Scheme.streamSession.go]
      have hstep_max : (acc ++ [] ++ [c]).length ≤ 2 ^ 63 := by simp at hlen ⊢; omega
      rcases writerSignStep_verifies ops hlawful domain sk ⟨acc, seed⟩ [] c hstep_max with ⟨_, hver_step⟩
      let stepRes := writerSignStep ops domain sk ⟨acc, seed⟩ [] c
      let proof := stepRes.2.1
      let nextAcc := acc ++ [c]
      let k := acc.length
      let n := k + 1
      let h := treeHeight n
      let sb := stepBlock n
      let sStep := deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed sb.h sb.p
      let leafFn := seqLeafFn ops nextAcc c seed
      let pad := ops.hashPad seed n
      let root := padTreeHash ops (ops.hashSeq seed) pad n (buildSequenceTree leafFn h)
      have hnext_len : nextAcc.length = n := by simp [nextAcc, n, k]
      have hn1 : 1 ≤ n := by omega
      have hnle : n ≤ 2 ^ h := treeHeight_le_pow2 n hn1
      have hsb_al : sb.Aligned := stepBlock_aligned n hn1
      have hsb_end : sb.endExcl = n := stepBlock_endExcl n hn1
      have hsb_le64 : sb.h ≤ 64 := by
        have h2 : 2 ^ sb.h ≤ 2 ^ 64 := by
          have : 2 ^ 63 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
          dsimp [Peak.endExcl, Peak.size] at hsb_end; simp at hlen; omega
        exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2
      have hsb_sub64 : sb.SubsetOf ⟨64, 0⟩ := by
        have : 2 ^ 63 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
        dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hsb_end ⊢; simp at hlen; omega
      -- Show `tryAdvanceFrontier` succeeds with `nextFrontier` matching `peaks n`!
      rcases peaks_succ_decomp k with ⟨hkm_eq, hpeaks_n, hvt_merged, hmerged_sub⟩
      let keptF := tr.state.frontier.filter (fun e => decide (e.peak.endExcl ≤ sb.p))
      let mergedF := tr.state.frontier.filter (fun e => decide (sb.p ≤ e.peak.p))
      have hmap_filter : ∀ (p : Peak → Bool) (fs : List (FrontierEntry Hash Seed)),
          (fs.filter (fun e => p e.peak)).map (·.peak) = (fs.map (·.peak)).filter p := by
        intro p fs; induction fs with | nil => rfl | cons e es ihe =>
          simp only [List.filter_cons, List.map_cons]; cases p e.peak <;> simp [ihe]
      have hkept_pks : keptF.map (·.peak) = (peaks k).filter (fun b => decide (b.endExcl ≤ sb.p)) := by
        dsimp [keptF]; rw [hmap_filter (fun b => decide (b.endExcl ≤ sb.p)) tr.state.frontier, hfpk]
      have hmerged_pks : mergedF.map (·.peak) = (peaks k).filter (fun b => decide (sb.p ≤ b.p)) := by
        dsimp [mergedF]; rw [hmap_filter (fun b => decide (sb.p ≤ b.p)) tr.state.frontier, hfpk]
      -- Helper: `buildTree` for `acc` vs `nextAcc` agrees on any block `b` with `b.endExcl ≤ k`!
      have htree_prefix_eq : ∀ (b : Peak) (fb₁ fb₂ : Commit), b.endExcl ≤ k →
          buildTree (seqLeafFn ops acc fb₁ seed) b.h b.p =
          buildTree (seqLeafFn ops nextAcc fb₂ seed) b.h b.p := by
        intro b fb₁ fb₂ hbe
        apply buildTree_congr
        intro i _ hi
        have hlt_k : i < k := by dsimp [Peak.endExcl, Peak.size] at hbe; omega
        simp only [seqLeafFn, nextAcc,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_k,
          List.getElem?_eq_getElem (show i < (acc ++ [c]).length by simp; omega),
          Option.getD_some, List.getElem_append_left hlt_k]
      -- Seed consistency holds for every `e ∈ mergedF`!
      have hseeds_ok : mergedF.all (fun e =>
          decide (e.peak.h ≤ sb.h ∧ sb.p ≤ e.peak.p ∧ e.peak.endExcl ≤ sb.endExcl ∧
            e.seed = deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) sb.h sb.p sStep e.peak.h e.peak.p)) = true := by
        rw [List.all_eq_true]
        intro e he
        have he_in : e ∈ tr.state.frontier := (List.mem_filter.mp he).1
        have hpk_m : e.peak ∈ (peaks k).filter (fun b => decide (sb.p ≤ b.p)) := by
          rw [← hmerged_pks]; exact List.mem_map.mpr ⟨e, he, rfl⟩
        rcases hmerged_sub e.peak hpk_m with ⟨hle_h, hsub_e⟩
        have he_al := validTiling_mem_aligned hvt_merged hpk_m
        have he_seed := (hfe e he_in).1
        simp only [decide_eq_true_eq]
        refine ⟨hle_h, hsub_e.1, hsub_e.2, ?_⟩
        rw [he_seed]
        exact (deriveSubseed_trans ops.ggmLeft ops.ggmRight (ops.hashSeq seed) ⟨64, 0⟩ sb e.peak seed
          (Nat.dvd_zero _) hsb_al hle_h hsb_le64 hsub_e hsb_sub64).symm
      -- Fold `mergedF ++ [(0, leaf_k)]` to `sbRoot`!
      let saltK := deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) sb.h sb.p sStep 0 k
      have hsaltK_eq : saltK = deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed 0 k :=
        deriveSubseed_trans ops.ggmLeft ops.ggmRight (ops.hashSeq seed) ⟨64, 0⟩ sb ⟨0, k⟩ seed
          (Nat.dvd_zero _) hsb_al (Nat.zero_le _) hsb_le64 (by simpa [n, k] using stepBlock_contains_last n hn1) hsb_sub64
      let sbRoot := treeHash (hashTreeLeaf ops (ops.hashSeq seed)) ops.hashNode (buildTree leafFn sb.h sb.p)
      have hfold_sb : feedBlocks ops.hashNode [] (mergedF.map (fun e => (e.peak.h, e.root)) ++ [(0, ops.hashLeaf c saltK (ops.hashSeq seed))]) =
          [(sb.h, sbRoot)] := by
        let bs_sb : List (Peak × Hash) := mergedF.map (fun e => (e.peak, e.root)) ++ [(⟨0, k⟩, ops.hashLeaf c saltK (ops.hashSeq seed))]
        have ht_sb : ValidTiling sb.p (2 ^ sb.h) (bs_sb.map Prod.fst) := by
          have hm_map : (mergedF.map fun e => (e.peak, e.root)).map Prod.fst = (peaks k).filter (fun b => decide (sb.p ≤ b.p)) := by
            rw [List.map_map]; exact hmerged_pks
          have htL : ValidTiling sb.p (k - sb.p) ((mergedF.map fun e => (e.peak, e.root)).map Prod.fst) := by
            rw [hm_map]; exact hvt_merged
          have htK : ValidTiling (sb.p + (k - sb.p)) 1 ([Peak.mk 0 k]) := by
            have hpk_eq : sb.p + (k - sb.p) = k := by have := sb.size_pos; dsimp [Peak.endExcl] at hsb_end; omega
            rw [hpk_eq]
            have hcv := cover_validTiling k 1
            have hca := cover_aligned_block ⟨0, k⟩ (Nat.one_dvd _)
            dsimp [Peak.size] at hca
            rw [hca] at hcv
            exact hcv
          have h1 := ValidTiling.append htL htK
          have hsz : k - sb.p + 1 = 2 ^ sb.h := by
            have hse : sb.p + 2 ^ sb.h = k + 1 := hsb_end
            have := sb.size_pos; dsimp [Peak.size] at this; omega
          rw [hsz] at h1
          simpa [bs_sb, List.map_append] using h1
        have hsb_lt64 : sb.h < 64 := by
          have h2 : 2 ^ sb.h ≤ 2 ^ 63 := by
            dsimp [Peak.endExcl, Peak.size] at hsb_end; simp at hlen; omega
          have := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2
          omega
        rcases validTiling_exists_eval ops.hashNode sb.h sb.p hsb_lt64 hsb_al bs_sb ht_sb with ⟨r0, hev0, hfb0⟩
        have hmap_eq : bs_sb.map (fun bh => (bh.1.h, bh.2)) =
            mergedF.map (fun e => (e.peak.h, e.root)) ++ [(0, ops.hashLeaf c saltK (ops.hashSeq seed))] := by
          simp [bs_sb, List.map_append, List.map_map, Function.comp_def]
        rw [← hmap_eq, hfb0]
        have hm0 : ∀ b x, (b, x) ∈ bs_sb →
            x = treeHash (hashTreeLeaf ops (ops.hashSeq seed)) ops.hashNode (buildTree leafFn b.h b.p) := by
          intro b x hm
          dsimp only [bs_sb] at hm; rw [List.mem_append] at hm
          rcases hm with hml | hmr
          · rw [List.mem_map] at hml; rcases hml with ⟨e, he, heq⟩
            injection heq with h1 h2; subst h1; subst h2
            have he_in : e ∈ tr.state.frontier := (List.mem_filter.mp he).1
            have hbnd := ValidTiling.mem_bounds (cover_validTiling 0 k) (by
              change e.peak ∈ peaks acc.length; rw [← hfpk]; exact List.mem_map.mpr ⟨e, he_in, rfl⟩)
            rw [(hfe e he_in).2 c, htree_prefix_eq e.peak c c (by have := hbnd.2.2; dsimp [k]; omega)]
          · simp only [List.mem_singleton, Prod.mk.injEq] at hmr
            rcases hmr with ⟨rfl, rfl⟩
            have hklt : k < n := by omega
            have hget_c : nextAcc.getD k c = c := by
              dsimp [nextAcc]; rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by simp [k]), List.getElem_append_right (Nat.le_refl _)]; simp
            simp only [buildTree, treeHash, hashTreeLeaf, leafFn, seqLeafFn, hget_c, hsaltK_eq]
        rw [tilingEval_eq_buildTree (hashTreeLeaf ops (ops.hashSeq seed)) ops.hashNode _ hev0 hm0]
      -- Fold `nextFrontier ++ unwrittenBlocks` to `root`!
      let nextFrontier := keptF ++ [⟨sb, sbRoot, sStep⟩]
      have hnf_pks : nextFrontier.map (·.peak) = peaks n := by
        simp only [nextFrontier, List.map_append, List.map_singleton, hkept_pks]
        exact hpeaks_n
      have hnf_entries : ∀ e ∈ nextFrontier,
          e.seed = deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed e.peak.h e.peak.p ∧
          ∀ (fb : Commit),
            e.root = treeHash (hashTreeLeaf ops (ops.hashSeq seed)) ops.hashNode
              (buildTree (seqLeafFn ops nextAcc fb seed) e.peak.h e.peak.p) := by
        intro e he
        dsimp only [nextFrontier] at he; rw [List.mem_append] at he
        rcases he with hk_m | hsb_m
        · have he_in : e ∈ tr.state.frontier := (List.mem_filter.mp hk_m).1
          have hbnd := ValidTiling.mem_bounds (cover_validTiling 0 k) (by
            change e.peak ∈ peaks acc.length; rw [← hfpk]; exact List.mem_map.mpr ⟨e, he_in, rfl⟩)
          exact ⟨(hfe e he_in).1, fun fb => by rw [(hfe e he_in).2 fb, htree_prefix_eq e.peak fb fb (by have := hbnd.2.2; dsimp [k]; omega)]⟩
        · simp only [List.mem_singleton] at hsb_m; subst hsb_m
          refine ⟨rfl, fun fb => ?_⟩
          have htree_fb : buildTree leafFn sb.h sb.p = buildTree (seqLeafFn ops nextAcc fb seed) sb.h sb.p := by
            apply buildTree_congr
            intro i _ hi
            have hlt' : i < nextAcc.length := by
              rw [hnext_len]; dsimp [Peak.endExcl, Peak.size] at hsb_end; omega
            simp [leafFn, seqLeafFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt']
          dsimp [sbRoot]; rw [htree_fb]
      have hfold_root : feedBlocks ops.hashNode []
          (nextFrontier.map (fun e => (e.peak.h, e.root)) ++
            (unwrittenBlocks ops (some pad) n (2 ^ h - n)).map (fun bh => (bh.1.h, bh.2))) = [(h, root)] := by
        let W : List (Peak × Hash) := nextFrontier.map (fun e => (e.peak, e.root))
        have htL : ValidTiling 0 n (W.map Prod.fst) := by
          rw [List.map_map]; change ValidTiling 0 n (nextFrontier.map (·.peak)); rw [hnf_pks]; exact cover_validTiling 0 n
        have hmap_eq : (W ++ unwrittenBlocks ops (some pad) n (2 ^ h - n)).map (fun bh => (bh.1.h, bh.2)) =
            nextFrontier.map (fun e => (e.peak.h, e.root)) ++
              (unwrittenBlocks ops (some pad) n (2 ^ h - n)).map (fun bh => (bh.1.h, bh.2)) := by
          simp [W, List.map_append, List.map_map, Function.comp_def]
        rw [← hmap_eq]
        refine feedBlocks_honest_root ops (ops.hashSeq seed) pad leafFn n h hnle
          (treeHeight_lt_64 n hn1 (by simp at hlen; omega)) W htL ?_
        intro b x hm
        rw [List.mem_map] at hm; rcases hm with ⟨e, he, heq⟩
        injection heq with h1 h2; subst h1; subst h2
        exact (hnf_entries e he).2 c
      -- Also `fullTree_verifies` shows `verifyProof` on `mkFullTreeProof` returns `true`!
      have hfull_ver : verifyProof ops domain
          (mkFullTreeProof (ops.pubOf sk) (ops.hashSeq seed) nextAcc.length (nextFrontier.map (·.seed))
            proof.pad nextAcc proof.signature)
          id = true := by
        have hseeds_eq : nextFrontier.map (·.seed) =
            (peaks nextAcc.length).map (fun b => deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed b.h b.p) := by
          rw [hnext_len, ← hnf_pks, List.map_map]
          apply List.map_congr_left
          intro e he; exact (hnf_entries e he).1
        have hpad_eq : proof.pad =
            mkPad (2 ^ treeHeight nextAcc.length - nextAcc.length) (ops.hashPad seed nextAcc.length) := by
          simp [proof, stepRes, writerSignStep, mkLooseTreeProof, nextAcc]
        rw [hseeds_eq, hpad_eq]
        have hfv := fullTree_verifies ops hlawful domain sk seed nextAcc (by simp [nextAcc])
          (by rw [hnext_len]; simp at hlen; omega)
        have hroot_eq : padTreeHash ops (ops.hashSeq seed) (ops.hashPad seed nextAcc.length) nextAcc.length
              (buildSequenceTree (seqLeafFn ops nextAcc c seed) (treeHeight nextAcc.length)) =
            padTreeHash ops (ops.hashSeq seed) (ops.hashPad seed nextAcc.length) nextAcc.length
              (buildSequenceTree
                (fun i => (nextAcc.getD i (nextAcc.head (by simp [nextAcc])), deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed 0 i))
                (treeHeight nextAcc.length)) := by
          apply padTreeHash_buildTree_congr
          intro i hi
          simp [seqLeafFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        have hsig_eq : proof.signature = ops.sign sk (ops.hashSign domain
            (padTreeHash ops (ops.hashSeq seed) (ops.hashPad seed nextAcc.length) nextAcc.length (buildSequenceTree
              (fun i => (nextAcc.getD i (nextAcc.head (by simp [nextAcc])), deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed 0 i))
              (treeHeight nextAcc.length)))
            (ops.hashSeq seed) (treeHeight nextAcc.length)) := by
          dsimp only [proof, stepRes, writerSignStep, mkLooseTreeProof]
          have hnext_app : acc ++ [] ++ [c] = nextAcc := by simp [nextAcc]
          rw [hnext_app, ← hroot_eq]
        rw [hsig_eq]
        unfold verifyProof
        rw [hfv]; rfl
      -- Therefore `ingestProof` returns `Sum.inl nextTr`!
      have hing_eq : ingestProof ops domain (ops.pubOf sk) tr.state proof =
          Sum.inl ⟨some (ops.hashSeq seed), nextAcc, nextFrontier, some (h, 2 ^ h - n, proof.pad, root, proof.signature)⟩ := by
        unfold ingestProof
        have hauth_eq : proof.author = ops.pubOf sk := rfl
        have hmode_eq : proof.seedMode = .looseStep := rfl
        have hseq_ok : (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) = true := by
          cases hacc : acc with
          | nil => rw [(hempty hacc).1]
          | cons _ _ => rw [hne_sid (by rw [hacc]; simp)]; simp [proof, stepRes, writerSignStep, mkLooseTreeProof]
        have hver_p : verifyProofDetail ops domain proof id =
            some (root, [(k, c, deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq seed) 64 0 seed 0 k)]) := by
          have h1 := hver_step
          have hnext_eq_app : acc ++ [] ++ [c] = nextAcc := by simp [nextAcc]
          have hlen_app : (acc ++ [] ++ [c]).length = n := by rw [hnext_eq_app]; exact hnext_len
          have hk_s : n - 1 = k := rfl
          change verifyProofDetail ops domain stepRes.2.1 id = _
          rw [h1, hlen_app, hk_s]
          simp only [hnext_eq_app, root, leafFn, h, pad]
        have hta : tryAdvanceFrontier ops proof.seqId tr.state.frontier k c sStep proof.height proof.unwritten proof.pad root =
            some nextFrontier := by
          unfold tryAdvanceFrontier
          rw [show proof.seqId = ops.hashSeq seed from rfl]
          change (if !mergedF.all _ then none else _) = _
          rw [hseeds_ok]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (match feedBlocks ops.hashNode [] (mergedF.map (fun e => (e.peak.h, e.root)) ++ [(0, ops.hashLeaf c saltK (ops.hashSeq seed))]) with
            | _ => _) = _
          rw [hfold_sb]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          have hproof_h : proof.height = h := by simp [proof, stepRes, writerSignStep, mkLooseTreeProof, h, n, k]
          have hproof_uw : proof.unwritten = 2 ^ h - n := by simp [proof, stepRes, writerSignStep, mkLooseTreeProof, h, n, k]
          have hproof_pad : proof.pad = mkPad (2 ^ h - n) pad := by
            simp [proof, stepRes, writerSignStep, mkLooseTreeProof, h, n, k, pad]
          rw [hproof_h, hproof_uw, hproof_pad, unwrittenBlocks_mkPad]
          change (match feedBlocks ops.hashNode []
              (nextFrontier.map (fun e => (e.peak.h, e.root)) ++
                (unwrittenBlocks ops (some pad) n (2 ^ h - n)).map (fun bh => (bh.1.h, bh.2))) with | _ => _) = _
          rw [hfold_root]
          simp [sb, n, nextFrontier, keptF]
        simp only [hauth_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hver_p]
        change (if (proof.seedMode == .looseStep &&
            (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) &&
            k == tr.state.leaves.length) = true then _ else _) = _
        simp only [hmode_eq, beq_self_eq_true, hseq_ok, hlv,
          show (k == acc.length) = true from beq_self_eq_true _, Bool.and_true, ↓reduceIte]
        have hseeds_p : proof.seeds = [sStep] := by
          simp [proof, stepRes, writerSignStep, mkLooseTreeProof, sStep, sb, n, k]
        rw [hseeds_p]
        dsimp only
        rw [hta]
        dsimp only
        have hproof_seq : proof.seqId = ops.hashSeq seed := rfl
        have hproof_h : proof.height = h := by simp [proof, stepRes, writerSignStep, mkLooseTreeProof, h, n, k]
        have hproof_uw : proof.unwritten = 2 ^ h - n := by simp [proof, stepRes, writerSignStep, mkLooseTreeProof, h, n, k]
        have hfull_ver' : verifyProof ops domain
            (mkFullTreeProof (ops.pubOf sk) (ops.hashSeq seed) nextAcc.length
              (nextFrontier.map (·.seed)) proof.pad nextAcc proof.signature) id = true := hfull_ver
        have hite_t : ∀ {α : Type} (b : Bool) (x y : α), b = true → (if b = true then x else y) = x := by
          intro α b x y hb; simp [hb]
        refine (hite_t _ _ _ ?_).trans ?_
        · simpa only [hproof_seq, show acc ++ [c] = nextAcc from rfl] using hfull_ver'
        · simp only [hproof_seq, hproof_h, hproof_uw, show acc ++ [c] = nextAcc from rfl]
      -- Finish the step by induction!
      have hing_scheme : (twinPeaksScheme ops).ingest tr proof =
          .compacted ⟨⟨some (ops.hashSeq seed), nextAcc, nextFrontier, some (h, 2 ^ h - n, proof.pad, root, proof.signature)⟩,
            Or.inr ⟨ops.hashSeq seed, h, 2 ^ h - n, proof.pad, root, proof.signature, rfl, rfl, hfull_ver⟩⟩ := by
        dsimp only [twinPeaksScheme]
        split
        · next next' h' => rw [hing_eq] at h'; injection h' with heq; subst heq; rfl
        · next fb h' => rw [hing_eq] at h'; cases h'
      have hstep_w : (writerSignStep ops domain sk ⟨acc, seed⟩ [] c).1 = ⟨nextAcc, seed⟩ := by
        simp [writerSignStep, nextAcc]
      rcases ih nextAcc
          ⟨⟨some (ops.hashSeq seed), nextAcc, nextFrontier, some (h, 2 ^ h - n, proof.pad, root, proof.signature)⟩,
            Or.inr ⟨ops.hashSeq seed, h, 2 ^ h - n, proof.pad, root, proof.signature, rfl, rfl, hfull_ver⟩⟩
          (by rw [hnext_len]; simp at hlen; omega) rfl (by intro h'; simp [nextAcc] at h')
          (fun _ => rfl) (by simpa [hnext_len] using hnf_pks)
          (fun e he => ⟨(hnf_entries e he).1, fun fb => (hnf_entries e he).2 fb⟩) with
        ⟨trEnd, hgo_end, hlv_end⟩
      refine ⟨trEnd, ?_, by simpa [nextAcc, List.append_assoc] using hlv_end⟩
      rw [show ((twinPeaksScheme ops).sign domain sk ⟨acc, seed⟩ c).2 = proof from rfl]
      erw [hing_scheme]
      rw [show ((twinPeaksScheme ops).sign domain sk ⟨acc, seed⟩ c).1 = ⟨nextAcc, seed⟩ from hstep_w]
      exact hgo_end
  exact hgo [] commits ⟨⟨none, [], [], none⟩, Or.inl rfl⟩ (by simpa using hmax) rfl
    (fun _ => ⟨rfl, rfl⟩) (by intro h; exact absurd rfl h) (by simp [peaks, cover.eq_def])
    (by intro _ h; cases h)

/-- `ingest_nonblocking`, with no cryptographic assumption. -/
theorem twinPeaks_ingest_nonblocking :
    ∀ {domain author} (tracker : (twinPeaksScheme ops).Tracker domain author) proof c,
      (twinPeaksScheme ops).Authenticates domain proof author [c] →
      match (twinPeaksScheme ops).ingest tracker proof with
      | .compacted next =>
          (twinPeaksScheme ops).trackedCommits next = (twinPeaksScheme ops).trackedCommits tracker ++ [c]
      | .standalone fallback =>
          (twinPeaksScheme ops).isRedacted fallback = true ∧
          (twinPeaksScheme ops).Authenticates domain fallback author [c] := by
  intro domain author tr proof c hauth
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth
  cases hver : verifyProofDetail ops domain proof id with
  | none => simp [hver] at hauth
  | some pair =>
    rcases pair with ⟨root, rev⟩
    simp only [hver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth
    rcases hauth with ⟨rfl, hrev_c⟩
    have hrev_single : ∃ k s, rev = [(k, c, s)] := by
      cases rev with
      | nil => simp at hrev_c
      | cons x tl =>
        cases tl with
        | cons _ _ => simp at hrev_c
        | nil =>
          rcases x with ⟨k, d, s⟩
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrev_c
          subst hrev_c; exact ⟨k, s, rfl⟩
    rcases hrev_single with ⟨k, s, rfl⟩
    cases hing : ingestProof ops domain proof.author tr.state proof with
    | inl next =>
      have h_ing_res : ∃ t : ValidTracker ops domain proof.author,
          (twinPeaksScheme ops).ingest tr proof = .compacted t ∧ t.state = next := by
        dsimp only [twinPeaksScheme]
        split
        · next next' h' => rw [hing] at h'; injection h' with heq; subst heq; exact ⟨_, rfl, rfl⟩
        · next fb h' => rw [hing] at h'; cases h'
      rcases h_ing_res with ⟨t, hres_eq, ht_eq⟩
      rw [hres_eq]
      dsimp only [twinPeaksScheme]
      rw [ht_eq]
      unfold ingestProof at hing
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hver] at hing
      change (if (proof.seedMode == .looseStep &&
          (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) &&
          k == tr.state.leaves.length) = true then _ else _) = Sum.inl next at hing
      by_cases hcond : (proof.seedMode == .looseStep &&
          (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) &&
          k == tr.state.leaves.length) = true
      · simp only [hcond, ↓reduceIte] at hing
        cases hs : proof.seeds with
        | nil => rw [hs] at hing; cases hing
        | cons sStep rs =>
          cases rs with
          | cons _ _ => rw [hs] at hing; cases hing
          | nil =>
            rw [hs] at hing; dsimp only at hing
            cases hta : tryAdvanceFrontier ops proof.seqId tr.state.frontier k c sStep proof.height proof.unwritten proof.pad root with
            | none => rw [hta] at hing; cases hing
            | some nextF =>
              rw [hta] at hing; dsimp only at hing
              change (if verifyProof ops domain
                  (mkFullTreeProof proof.author proof.seqId (tr.state.leaves ++ [c]).length
                    (nextF.map (·.seed)) proof.pad (tr.state.leaves ++ [c]) proof.signature) id = true
                then _ else _) = Sum.inl next at hing
              by_cases hfull : verifyProof ops domain
                  (mkFullTreeProof proof.author proof.seqId (tr.state.leaves ++ [c]).length
                    (nextF.map (·.seed)) proof.pad (tr.state.leaves ++ [c]) proof.signature) id = true
              · simp only [hfull, ↓reduceIte, Sum.inl.injEq] at hing
                subst hing; rfl
              · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hing; cases hing
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hing; cases hing
    | inr fb =>
      have hres_eq : (twinPeaksScheme ops).ingest tr proof = .standalone fb := by
        dsimp only [twinPeaksScheme]
        split
        · next next' h' => rw [hing] at h'; cases h'
        · next fb' h' => rw [hing] at h'; injection h' with heq; subst heq; rfl
      rw [hres_eq]
      dsimp only [Spec.Scheme.Authenticates, twinPeaksScheme]
      have hfb_def : fb = match proof.seedMode with
          | .looseStep => convertLooseToFallback ops.ggmLeft ops.ggmRight proof
          | .revealed  => proof
          | .prefix    => match sliceProof ops proof id (fun _ => true) true with
                          | some (p, _) => p | none => { proof with seedMode := .revealed } := by
        unfold ingestProof at hing
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hver] at hing
        change (if (proof.seedMode == .looseStep &&
            (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) &&
            k == tr.state.leaves.length) = true then _ else _) = Sum.inr fb at hing
        by_cases hcond : (proof.seedMode == .looseStep &&
            (match tr.state.seqId with | none => true | some sid => sid == proof.seqId) &&
            k == tr.state.leaves.length) = true
        · simp only [hcond, ↓reduceIte] at hing
          cases hs : proof.seeds with
          | nil => rw [hs] at hing; injection hing with hf; cases hm0 : proof.seedMode <;> simp only [hm0] at hf ⊢ <;> first | exact hf.symm | (cases hsp0 : sliceProof ops proof id (fun _ => true) true <;> simp only [hsp0] at hf ⊢ <;> exact hf.symm)
          | cons sStep rs =>
            cases rs with
            | cons _ _ => rw [hs] at hing; injection hing with hf; cases hm0 : proof.seedMode <;> simp only [hm0] at hf ⊢ <;> first | exact hf.symm | (cases hsp0 : sliceProof ops proof id (fun _ => true) true <;> simp only [hsp0] at hf ⊢ <;> exact hf.symm)
            | nil =>
              rw [hs] at hing; dsimp only at hing
              cases hta : tryAdvanceFrontier ops proof.seqId tr.state.frontier k c sStep proof.height proof.unwritten proof.pad root with
              | none => rw [hta] at hing; injection hing with hf; cases hm0 : proof.seedMode <;> simp only [hm0] at hf ⊢ <;> first | exact hf.symm | (cases hsp0 : sliceProof ops proof id (fun _ => true) true <;> simp only [hsp0] at hf ⊢ <;> exact hf.symm)
              | some nextF =>
                rw [hta] at hing; dsimp only at hing
                change (if verifyProof ops domain
                    (mkFullTreeProof proof.author proof.seqId (tr.state.leaves ++ [c]).length
                      (nextF.map (·.seed)) proof.pad (tr.state.leaves ++ [c]) proof.signature) id = true
                  then _ else _) = Sum.inr fb at hing
                by_cases hfull : verifyProof ops domain
                    (mkFullTreeProof proof.author proof.seqId (tr.state.leaves ++ [c]).length
                      (nextF.map (·.seed)) proof.pad (tr.state.leaves ++ [c]) proof.signature) id = true
                · simp only [hfull, ↓reduceIte] at hing; cases hing
                · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at hing; injection hing with hf; cases hm0 : proof.seedMode <;> simp only [hm0] at hf ⊢ <;> first | exact hf.symm | (cases hsp0 : sliceProof ops proof id (fun _ => true) true <;> simp only [hsp0] at hf ⊢ <;> exact hf.symm)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hing; injection hing with hf; cases hm0 : proof.seedMode <;> simp only [hm0] at hf ⊢ <;> first | exact hf.symm | (cases hsp0 : sliceProof ops proof id (fun _ => true) true <;> simp only [hsp0] at hf ⊢ <;> exact hf.symm)
      rw [hfb_def]
      cases hm : proof.seedMode with
      | looseStep =>
        rcases convertLooseToFallback_verifies ops domain proof id root [(k, c, s)] hm hver with ⟨hred, hvfb⟩
        have hauth_fb : (convertLooseToFallback ops.ggmLeft ops.ggmRight proof).author = proof.author := by
          unfold convertLooseToFallback; cases proof.seeds with | nil => rfl | cons s tl => cases tl <;> rfl
        exact ⟨by simp [hred], by rw [hvfb, hauth_fb]; rfl⟩
      | revealed =>
        exact ⟨by simp [hm], by rw [hver]; rfl⟩
      | «prefix» =>
        rcases sliceProof_verifies ops domain proof id (fun _ => true) true root [(k, c, s)] hver
            (by simp) (Or.inl rfl) with ⟨sliced, hsp, hvs, hsec⟩
        rw [hsp]
        have hred := (hsec rfl).1
        have hauth_eq : sliced.author = proof.author :=
          (sliceProof_header_eq ops proof id (fun _ => true) true sliced _ hsp).1
        exact ⟨by simp [hred], by rw [hvs, hauth_eq]; simp⟩

/-- `compact_single` (**one proof for any non-empty session**), with no cryptographic
    assumption. -/
theorem twinPeaks_compact_single :
    ∀ {domain author} (tracker : (twinPeaksScheme ops).Tracker domain author),
      let commits := (twinPeaksScheme ops).trackedCommits tracker
      let proofs  := (twinPeaksScheme ops).compact tracker
      (twinPeaksScheme ops).AuthenticatesAll domain author proofs commits ∧
      (∀ p ∈ proofs, (twinPeaksScheme ops).isCompact p = true ∧
        (twinPeaksScheme ops).isRedacted p = false ∧ (twinPeaksScheme ops).isSplittable p = true) ∧
      (commits ≠ [] → proofs.length = 1) := by
  intro domain author tr
  dsimp [twinPeaksScheme]
  rcases tr.hinv with hnil | ⟨sid, h, uw, pad, root, sig, hsid, hlat, hvf⟩
  · have hcomp_nil : compactTracker author tr.state = [] := by
      unfold compactTracker; rw [hnil]; cases tr.state.seqId <;> cases tr.state.latest <;> rfl
    rw [hcomp_nil, hnil]
    exact ⟨Spec.Scheme.AuthenticatesAll.nil, (by intro _ hm; cases hm), (by intro hne; exact absurd rfl hne)⟩
  · by_cases hempty : tr.state.leaves = []
    · have hcomp_nil : compactTracker author tr.state = [] := by
        unfold compactTracker; rw [hsid, hlat, hempty]; rfl
      rw [hcomp_nil, hempty]
      exact ⟨Spec.Scheme.AuthenticatesAll.nil, (by intro _ hm; cases hm), (by intro hne; exact absurd rfl hne)⟩
    · let fp : PeakProof PubKey SeqId Seed Hash Commit Sig :=
        mkFullTreeProof author sid tr.state.leaves.length (tr.state.frontier.map (·.seed)) pad tr.state.leaves sig
      have hcomp_one : compactTracker author tr.state = [fp] := by
        unfold compactTracker; rw [hsid, hlat]
        have hne_b : tr.state.leaves.isEmpty = false := List.isEmpty_eq_false_iff.mpr hempty
        simp [hne_b, fp]
      rw [hcomp_one]
      have hauth_fp : (twinPeaksScheme ops).Authenticates domain fp author tr.state.leaves := by
        dsimp [Spec.Scheme.Authenticates, twinPeaksScheme]
        unfold verifyProof at hvf
        change (verifyProofDetail ops domain fp id).isSome = true at hvf
        cases hv : verifyProofDetail ops domain fp id with
        | none => rw [hv] at hvf; cases hvf
        | some pair =>
          rcases pair with ⟨r, rev⟩
          have hme : rev.map (fun t => t.2.1) = tr.state.leaves := by
            unfold verifyProofDetail at hv
            cases hhdr : headerChecksOk ops fp with
            | false => simp [hhdr] at hv
            | true =>
              simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
              cases hwc : wideCoverForProof fp with
              | none => simp [hwc] at hv
              | some wcP =>
                simp only [hwc] at hv
                cases hpr : parseRuns ops fp.seqId id wcP.1 0 (expandRuns fp.firstHidden fp.runLengths) wcP.2 fp.hashes fp.entries with
                | none => simp [hpr] at hv
                | some parsed =>
                  simp only [hpr] at hv
                  by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
                  · simp [hrem] at hv
                  · have hremE : parsed.remEntries = [] := by
                      simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
                      exact Classical.byContradiction fun h0 => hrem (Or.inr h0)
                    have h1 := parseRuns_revealed_entries ops fp.seqId id wcP.1 0 (expandRuns fp.firstHidden fp.runLengths)
                      wcP.2 fp.hashes fp.entries parsed hpr hremE
                    simp only [hrem] at hv
                    cases hstk : feedBlocks ops.hashNode []
                        ((parsed.blocks ++ unwrittenBlocks ops fp.pad (2 ^ fp.height - fp.unwritten) fp.unwritten).map
                          fun bh => (bh.1.h, bh.2)) with
                    | nil => rw [hstk] at hv; cases hv
                    | cons hd tl =>
                      cases tl with
                      | cons _ _ => rw [hstk] at hv; cases hv
                      | nil =>
                        rw [hstk] at hv; dsimp only at hv
                        by_cases hc : (hd.1 == fp.height &&
                            ops.verify fp.author (ops.hashSign domain hd.2 fp.seqId fp.height) fp.signature) = true
                        · simp only [hc, ↓reduceIte] at hv; injection hv with hp
                          have hrev_eq : parsed.revealed = rev := congrArg Prod.snd hp
                          rw [← hrev_eq]; exact h1
                        · simp only [hc, ↓reduceIte] at hv; cases hv
          simp [fp, mkFullTreeProof, hme]
      refine ⟨?_, ?_, fun _ => rfl⟩
      · have hcons := Spec.Scheme.AuthenticatesAll.cons hauth_fp Spec.Scheme.AuthenticatesAll.nil
        rw [List.append_nil] at hcons
        exact hcons
      · intro p hp
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨rfl, rfl, rfl⟩

/-- `slice_empty`, with no cryptographic assumption. -/
theorem twinPeaks_slice_empty :
    ∀ domain proof author commits keep redact,
      (twinPeaksScheme ops).Authenticates domain proof author commits →
      commits.filter keep = [] →
      (twinPeaksScheme ops).slice proof keep redact = none := by
  intro domain proof author commits keep redact hauth hempty
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth ⊢
  cases hver : verifyProofDetail ops domain proof id with
  | none => simp [hver] at hauth
  | some pair =>
    rcases pair with ⟨root, rev⟩
    simp only [hver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth
    rcases hauth with ⟨rfl, hcomm_eq⟩
    unfold sliceByCommit
    -- Show `keepIdx t.1 = keep t.2.1` on every `t ∈ rev`!
    have hidx_eq : extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries =
        rev.map (fun t => (t.1, t.2.1)) ∧ rev.Pairwise (fun a b => a.1 < b.1) := by
      unfold verifyProofDetail at hver
      cases hhdr : headerChecksOk ops proof with
      | false => simp [hhdr] at hver
      | true =>
        simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
        cases hwc : wideCoverForProof proof with
        | none => simp [hwc] at hver
        | some wcP =>
          simp only [hwc] at hver
          cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
          | none => simp [hpr] at hver
          | some parsed =>
            simp only [hpr] at hver
            by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
            · simp [hrem] at hver
            · simp only [hrem] at hver
              cases hstk : feedBlocks ops.hashNode []
                  ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                    fun bh => (bh.1.h, bh.2)) with
              | nil => rw [hstk] at hver; cases hver
              | cons hd tl =>
                cases tl with
                | cons _ _ => rw [hstk] at hver; cases hver
                | nil =>
                  rw [hstk] at hver; dsimp only at hver
                  by_cases hc : (hd.1 == proof.height &&
                      ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                  · simp only [hc, ↓reduceIte] at hver; injection hver with hp
                    have hrev_eq : parsed.revealed = rev := congrArg Prod.snd hp
                    rw [← hrev_eq]
                    exact ⟨extractIndexedEntries_eq_parseRuns ops proof.seqId wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr,
                           (parseRuns_revealed_spec ops proof.seqId id wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr).2.1⟩
                  · simp only [hc, ↓reduceIte] at hver; cases hver
    let keepIdx := fun idx => match (extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries).find? (fun p => p.1 == idx) with
      | some (_, c) => keep c | none => false
    have hfilt_eq : rev.filter (fun t => keepIdx t.1) = [] := by
      have hcongr : rev.filter (fun t => keepIdx t.1) = rev.filter (fun t => keep t.2.1) := by
        apply List.filter_congr
        intro t ht
        dsimp only [keepIdx]; rw [hidx_eq.1]
        have hpw2 : (rev.map fun x => (x.1, x.2.1)).Pairwise (fun a b => a.1 < b.1) :=
          List.pairwise_map.mpr hidx_eq.2
        rw [find?_pairwise_unique hpw2 (List.mem_map.mpr ⟨t, ht, rfl⟩)]
      rw [hcongr]
      have hm := congrArg (List.filter keep) hcomm_eq
      rw [hempty, List.filter_map] at hm
      exact List.map_eq_nil_iff.mp hm
    change (sliceProof ops proof id keepIdx redact).map Prod.fst = none
    rw [sliceProof_empty ops domain proof id keepIdx redact root rev hver hfilt_eq]; rfl

/-- `slice_complete`, with no cryptographic assumption. -/
theorem twinPeaks_slice_complete :
    ∀ domain proof author commits keep redact,
      (twinPeaksScheme ops).Authenticates domain proof author commits →
      commits.filter keep ≠ [] →
      (redact = true ∨ (twinPeaksScheme ops).isSplittable proof = true) →
      ∃ sliced,
        (twinPeaksScheme ops).slice proof keep redact = some sliced ∧
        (twinPeaksScheme ops).Authenticates domain sliced author (commits.filter keep) := by
  intro domain proof author commits keep redact hauth hne hsplit
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth hsplit ⊢
  cases hver : verifyProofDetail ops domain proof id with
  | none => simp [hver] at hauth
  | some pair =>
    rcases pair with ⟨root, rev⟩
    simp only [hver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth
    rcases hauth with ⟨rfl, hcomm_eq⟩
    unfold sliceByCommit
    have hidx_eq : extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries =
        rev.map (fun t => (t.1, t.2.1)) ∧ rev.Pairwise (fun a b => a.1 < b.1) := by
      unfold verifyProofDetail at hver
      cases hhdr : headerChecksOk ops proof with
      | false => simp [hhdr] at hver
      | true =>
        simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
        cases hwc : wideCoverForProof proof with
        | none => simp [hwc] at hver
        | some wcP =>
          simp only [hwc] at hver
          cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
          | none => simp [hpr] at hver
          | some parsed =>
            simp only [hpr] at hver
            by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
            · simp [hrem] at hver
            · simp only [hrem] at hver
              cases hstk : feedBlocks ops.hashNode []
                  ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                    fun bh => (bh.1.h, bh.2)) with
              | nil => rw [hstk] at hver; cases hver
              | cons hd tl =>
                cases tl with
                | cons _ _ => rw [hstk] at hver; cases hver
                | nil =>
                  rw [hstk] at hver; dsimp only at hver
                  by_cases hc : (hd.1 == proof.height &&
                      ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                  · simp only [hc, ↓reduceIte] at hver; injection hver with hp
                    have hrev_eq : parsed.revealed = rev := congrArg Prod.snd hp
                    rw [← hrev_eq]
                    exact ⟨extractIndexedEntries_eq_parseRuns ops proof.seqId wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr,
                           (parseRuns_revealed_spec ops proof.seqId id wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr).2.1⟩
                  · simp only [hc, ↓reduceIte] at hver; cases hver
    let keepIdx := fun idx => match (extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries).find? (fun p => p.1 == idx) with
      | some (_, c) => keep c | none => false
    have hcongr : rev.filter (fun t => keepIdx t.1) = rev.filter (fun t => keep t.2.1) := by
      apply List.filter_congr
      intro t ht
      dsimp only [keepIdx]; rw [hidx_eq.1]
      have hpw2 : (rev.map fun x => (x.1, x.2.1)).Pairwise (fun a b => a.1 < b.1) :=
        List.pairwise_map.mpr hidx_eq.2
      rw [find?_pairwise_unique hpw2 (List.mem_map.mpr ⟨t, ht, rfl⟩)]
    have hfilt_ne : rev.filter (fun t => keepIdx t.1) ≠ [] := by
      rw [hcongr]
      intro hnil
      have hm := congrArg (List.filter keep) hcomm_eq
      rw [List.filter_map] at hm
      have hnil2 : (rev.filter (keep ∘ fun t => t.2.1)).map (fun t => t.2.1) = [] := by
        change (rev.filter (fun t => keep t.2.1)).map (fun t => t.2.1) = []
        rw [hnil]; rfl
      rw [hnil2] at hm; exact hne hm.symm
    have hmode_ok : redact = true ∨ proof.seedMode = .prefix ∨
        (proof.seedMode = .looseStep ∧ 2 ^ proof.height - proof.unwritten = 1) := by
      rcases hsplit with hr | hs
      · exact Or.inl hr
      · right
        cases hsm : proof.seedMode <;> simp_all
    rcases sliceProof_verifies ops domain proof id keepIdx redact root rev hver hfilt_ne hmode_ok with
      ⟨sliced, hsp, hvs, _⟩
    have hauth_s : sliced.author = proof.author :=
      (sliceProof_header_eq ops proof id keepIdx redact sliced _ hsp).1
    refine ⟨sliced, ?_, ?_⟩
    · change (sliceProof ops proof id keepIdx redact).map Prod.fst = some sliced
      rw [hsp]; rfl
    · rw [hvs, hauth_s, hcongr]
      have hmap_f : (rev.filter (fun t => keep t.2.1)).map (fun t => t.2.1) = commits.filter keep := by
        rw [← hcomm_eq, List.filter_map]; rfl
      simp [hmap_f]

/-- `slice_redact_marks_redacted`, with no cryptographic assumption. -/
theorem twinPeaks_slice_redact_marks_redacted :
    ∀ proof keep out,
      (twinPeaksScheme ops).slice proof keep true = some out →
      (twinPeaksScheme ops).isRedacted out = true := by
  intro proof keep out h
  unfold twinPeaksScheme sliceByCommit at h
  dsimp only at h
  let keepIdx := fun idx => match (extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries).find? (fun p => p.1 == idx) with
    | some (_, c) => keep c | none => false
  change (sliceProof ops proof id keepIdx true).map Prod.fst = some out at h
  cases hs : sliceProof ops proof id keepIdx true with
  | none => rw [hs] at h; cases h
  | some pr =>
    rw [hs] at h; dsimp at h; injection h with h; subst h
    change (pr.1.seedMode == .revealed) = true
    simp [(sliceProof_redact_mode ops proof id keepIdx pr.1 pr.2 hs).1]

/-- `redaction_preserved`, with no cryptographic assumption. -/
theorem twinPeaks_redaction_preserved :
    ∀ proof keep redact out,
      (twinPeaksScheme ops).isRedacted proof = true →
      (twinPeaksScheme ops).slice proof keep redact = some out →
      (twinPeaksScheme ops).isRedacted out = true := by
  intro proof keep redact out hred h
  unfold twinPeaksScheme sliceByCommit at hred h ⊢
  dsimp only at hred h ⊢
  have hrm : proof.seedMode = .revealed := beq_iff_eq.mp hred
  let keepIdx := fun idx => match (extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries).find? (fun p => p.1 == idx) with
    | some (_, c) => keep c | none => false
  cases redact with
  | false =>
    -- A redacted (`revealed`) proof carries no prefix seeds, so `redact = false` fails (§8.1).
    have hnone : sliceProof ops proof id keepIdx false = none := by
      unfold sliceProof
      cases headerChecksOk ops proof <;> simp [hrm]
    change (sliceProof ops proof id keepIdx false).map Prod.fst = some out at h
    rw [hnone] at h; cases h
  | true =>
    change (sliceProof ops proof id keepIdx true).map Prod.fst = some out at h
    cases hs : sliceProof ops proof id keepIdx true with
    | none => rw [hs] at h; cases h
    | some pr =>
      rw [hs] at h; dsimp at h; injection h with h; subst h
      change (pr.1.seedMode == .revealed) = true
      simp [(sliceProof_redact_mode ops proof id keepIdx pr.1 pr.2 hs).1]

/-- `redacted_cannot_reunite`, with no cryptographic assumption. -/
theorem twinPeaks_redacted_cannot_reunite :
    ∀ p₁ p₂,
      (twinPeaksScheme ops).isRedacted p₁ = true ∨ (twinPeaksScheme ops).isRedacted p₂ = true →
      (twinPeaksScheme ops).reunite p₁ p₂ = none := by
  intro p₁ p₂ hred
  dsimp [twinPeaksScheme, reuniteSlices] at hred ⊢
  rcases hred with h1 | h2
  · have hm1 : p₁.seedMode = .revealed := beq_iff_eq.mp h1
    simp [hm1]
  · have hm2 : p₂.seedMode = .revealed := beq_iff_eq.mp h2
    simp [hm2]

/-- `boundary_split_reunites` (for any `n`), with no cryptographic assumption. -/
theorem twinPeaks_boundary_split_reunites :
    ∀ domain proof author commits inLeft leftProof rightProof,
      (twinPeaksScheme ops).Authenticates domain proof author commits →
      (twinPeaksScheme ops).isCompact proof = true →
      (twinPeaksScheme ops).isRedacted proof = false →
      (twinPeaksScheme ops).slice proof inLeft false = some leftProof →
      (twinPeaksScheme ops).slice proof (fun c => !inLeft c) false = some rightProof →
      ∃ reunited,
        (twinPeaksScheme ops).reunite leftProof rightProof = some reunited ∧
        (twinPeaksScheme ops).isCompact reunited = true ∧
        (twinPeaksScheme ops).isRedacted reunited = false ∧
        (twinPeaksScheme ops).Authenticates domain reunited author commits := by
  intro domain proof author commits inLeft leftProof rightProof hauth hcomp hnotred hleft hright
  -- Because `proof` is compact (`hashes = []`), not redacted (`seedMode != .revealed`), and splits
  -- non-emptily into BOTH `leftProof` and `rightProof`, `commits.length ≥ 2`, so `proof.seedMode = .prefix`!
  -- Both `leftProof` and `rightProof` preserve `seedMode = .prefix` and the exact same
  -- `(author, seqId, height, unwritten, seeds, signature)` while partitioning `[0, n)`!
  -- Thus `reuniteSlices ops leftProof rightProof = some proof`!
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth hcomp hnotred hleft hright ⊢
  cases hver : verifyProofDetail ops domain proof id with
  | none => simp [hver] at hauth
  | some pair =>
    rcases pair with ⟨root, rev⟩
    simp only [hver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth
    rcases hauth with ⟨rfl, hcomm_eq⟩
    have hhashes_nil : proof.hashes = [] := List.isEmpty_iff.mp hcomp
    have hnot_rev_mode : proof.seedMode ≠ .revealed := by
      intro h; rw [h] at hnotred; simp at hnotred
    -- Extract `proof.seedMode = .prefix` (cannot be `.looseStep` with `hashes = []` AND 2+ entries,
    -- because `.looseStep` has `entries.length = 1` so `inLeft` and `!inLeft` cannot both be non-empty!):
    have hmode_pfx : proof.seedMode = .prefix := by
      cases hm : proof.seedMode with
      | revealed => exact absurd hm hnot_rev_mode
      | «prefix» => rfl
      | looseStep =>
        -- On `.looseStep`, `proof.entries.length = 1` => `rev.length = 1` => `commits.length = 1`,
        -- impossible since BOTH `sliceByCommit inLeft` and `sliceByCommit (!inLeft)` returned `some`!
        exfalso
        have hlen1 : rev.length = 1 := by
          unfold verifyProofDetail at hver
          cases hhdr : headerChecksOk ops proof with
          | false => simp [hhdr] at hver
          | true =>
            simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
            cases hwc : wideCoverForProof proof with
            | none => simp [hwc] at hver
            | some wcP =>
              have he1 : proof.entries.length = 1 := by
                unfold wideCoverForProof at hwc; rw [hm] at hwc
                cases hss : proof.seeds with
                | nil => simp [hss] at hwc
                | cons s0 rs =>
                  cases rs with
                  | cons _ _ => simp [hss] at hwc
                  | nil =>
                    by_cases h1 : proof.entries.length = 1
                    · exact h1
                    · simp [hss, h1] at hwc
              rw [hwc] at hver; dsimp only at hver
              cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
              | none => rw [hpr] at hver; cases hver
              | some parsed =>
                rw [hpr] at hver; dsimp only at hver
                by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
                · simp [hrem] at hver
                · have hremE : parsed.remEntries = [] := by
                    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
                    exact Classical.byContradiction fun h => hrem (Or.inr h)
                  have hme := parseRuns_revealed_entries ops proof.seqId id wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr hremE
                  simp only [hrem] at hver
                  cases hstk : feedBlocks ops.hashNode []
                      ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                        fun bh => (bh.1.h, bh.2)) with
                  | nil => rw [hstk] at hver; cases hver
                  | cons hd tl =>
                    cases tl with
                    | cons _ _ => rw [hstk] at hver; cases hver
                    | nil =>
                      rw [hstk] at hver; dsimp only at hver
                      by_cases hc : (hd.1 == proof.height &&
                          ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                      · simp only [hc, ↓reduceIte] at hver; injection hver with hp
                        have hrev_eq : parsed.revealed = rev := congrArg Prod.snd hp
                        rw [← hrev_eq]
                        have := congrArg List.length hme; rw [List.length_map, he1] at this; exact this
                      · simp only [hc, ↓reduceIte] at hver; cases hver
        cases hrev_case : rev with
        | nil => rw [hrev_case] at hlen1; simp at hlen1
        | cons t tl =>
          cases tl with
          | cons _ _ => rw [hrev_case] at hlen1; simp at hlen1
          | nil =>
            rw [hrev_case] at hver hcomm_eq
            cases hc : inLeft t.2.1 with
            | true =>
              have hnone : sliceByCommit ops proof (fun c => !inLeft c) false = none := by
                unfold sliceByCommit
                have hidx1 : extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries = [(t.1, t.2.1)] := by
                  unfold verifyProofDetail at hver
                  cases hhdr : headerChecksOk ops proof with
                  | false => simp [hhdr] at hver
                  | true =>
                    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
                    cases hwc : wideCoverForProof proof with
                    | none => simp [hwc] at hver
                    | some wcP =>
                      rw [hwc] at hver; dsimp only at hver
                      cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
                      | none => rw [hpr] at hver; cases hver
                      | some parsed =>
                        rw [hpr] at hver; dsimp only at hver
                        by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
                        · simp [hrem] at hver
                        · simp only [hrem] at hver
                          cases hstk : feedBlocks ops.hashNode []
                              ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                                fun bh => (bh.1.h, bh.2)) with
                          | nil => rw [hstk] at hver; cases hver
                          | cons hd tl =>
                            cases tl with
                            | cons _ _ => rw [hstk] at hver; cases hver
                            | nil =>
                              rw [hstk] at hver; dsimp only at hver
                              by_cases hcd : (hd.1 == proof.height &&
                                  ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                              · simp only [hcd, ↓reduceIte] at hver; injection hver with hp
                                have hrev_eq : parsed.revealed = [t] := congrArg Prod.snd hp
                                have h1 := extractIndexedEntries_eq_parseRuns ops proof.seqId wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr
                                rw [hrev_eq] at h1; exact h1
                              · simp only [hcd, ↓reduceIte] at hver; cases hver
                let keepIdx := fun idx => match (extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries).find? (fun p => p.1 == idx) with
                  | some (_, c) => !inLeft c | none => false
                have hki_nil : [t].filter (fun x => keepIdx x.1) = [] := by
                  simp [keepIdx, hidx1, List.find?, hc]
                change (sliceProof ops proof id keepIdx false).map Prod.fst = none
                rw [sliceProof_empty ops domain proof id keepIdx _ root [t] hver hki_nil]; rfl
              rw [hnone] at hright; cases hright
            | false =>
              have hnone : sliceByCommit ops proof inLeft false = none := by
                unfold sliceByCommit
                have hidx1 : extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries = [(t.1, t.2.1)] := by
                  unfold verifyProofDetail at hver
                  cases hhdr : headerChecksOk ops proof with
                  | false => simp [hhdr] at hver
                  | true =>
                    simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
                    cases hwc : wideCoverForProof proof with
                    | none => simp [hwc] at hver
                    | some wcP =>
                      rw [hwc] at hver; dsimp only at hver
                      cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
                      | none => rw [hpr] at hver; cases hver
                      | some parsed =>
                        rw [hpr] at hver; dsimp only at hver
                        by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
                        · simp [hrem] at hver
                        · simp only [hrem] at hver
                          cases hstk : feedBlocks ops.hashNode []
                              ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                                fun bh => (bh.1.h, bh.2)) with
                          | nil => rw [hstk] at hver; cases hver
                          | cons hd tl =>
                            cases tl with
                            | cons _ _ => rw [hstk] at hver; cases hver
                            | nil =>
                              rw [hstk] at hver; dsimp only at hver
                              by_cases hcd : (hd.1 == proof.height &&
                                  ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                              · simp only [hcd, ↓reduceIte] at hver; injection hver with hp
                                have hrev_eq : parsed.revealed = [t] := congrArg Prod.snd hp
                                have h1 := extractIndexedEntries_eq_parseRuns ops proof.seqId wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr
                                rw [hrev_eq] at h1; exact h1
                              · simp only [hcd, ↓reduceIte] at hver; cases hver
                let keepIdx := fun idx => match (extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries).find? (fun p => p.1 == idx) with
                  | some (_, c) => inLeft c | none => false
                have hki_nil : [t].filter (fun x => keepIdx x.1) = [] := by
                  simp [keepIdx, hidx1, List.find?, hc]
                change (sliceProof ops proof id keepIdx false).map Prod.fst = none
                rw [sliceProof_empty ops domain proof id keepIdx _ root [t] hver hki_nil]; rfl
              rw [hnone] at hleft; cases hleft
    -- Now `proof.seedMode = .prefix` AND `proof.hashes = []`!
    let n := 2 ^ proof.height - proof.unwritten
    have hproof_full :
        proof.height < 64 ∧ proof.unwritten < 2 ^ proof.height ∧
        proof.firstHidden = false ∧ proof.runLengths = [n] ∧
        proof.entries = commits ∧
        ∃ hlen_c : commits.length = n,
          (∀ i (hi : i < n), ∃ s, (i, commits[i]'(by omega), s) ∈ rev) ∧
          rev.Pairwise (fun a b => a.1 < b.1) ∧
          extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries =
            rev.map (fun t => (t.1, t.2.1)) := by
      unfold verifyProofDetail at hver
      cases hhdr : headerChecksOk ops proof with
      | false => simp [hhdr] at hver
      | true =>
        rcases headerChecksOk_unpack ops proof hhdr with ⟨_, hh64, huw, hrl_ne, hrl_pos, hsum_rl, _⟩
        simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
        cases hwc : wideCoverForProof proof with
        | none => simp [hwc] at hver
        | some wcP =>
          rw [hwc] at hver; dsimp only at hver
          cases hpr : parseRuns ops proof.seqId id wcP.1 0 (expandRuns proof.firstHidden proof.runLengths) wcP.2 proof.hashes proof.entries with
          | none => rw [hpr] at hver; cases hver
          | some parsed =>
            rw [hpr] at hver; dsimp only at hver
            by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
            · simp [hrem] at hver
            · have hremE : parsed.remEntries = [] := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
                exact Classical.byContradiction fun h => hrem (Or.inr h)
              have hrev_eq : parsed.revealed = rev := by
                simp only [hrem] at hver
                cases hstk : feedBlocks ops.hashNode []
                    ((parsed.blocks ++ unwrittenBlocks ops proof.pad n proof.unwritten).map fun bh => (bh.1.h, bh.2)) with
                | nil => rw [hstk] at hver; cases hver
                | cons hd tl =>
                  cases tl with
                  | cons _ _ => rw [hstk] at hver; cases hver
                  | nil =>
                    rw [hstk] at hver; dsimp only at hver
                    by_cases hcd : (hd.1 == proof.height &&
                        ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                    · simp only [hcd, ↓reduceIte] at hver; injection hver with hp; exact congrArg Prod.snd hp
                    · simp only [hcd, ↓reduceIte] at hver; cases hver
              have hme := parseRuns_revealed_entries ops proof.seqId id wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr hremE
              rw [hrev_eq, hcomm_eq] at hme
              have hpw := (parseRuns_revealed_spec ops proof.seqId id wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr).2.1
              rw [hrev_eq] at hpw
              have hidx := extractIndexedEntries_eq_parseRuns ops proof.seqId wcP.1 0 _ wcP.2 proof.hashes proof.entries parsed hpr
              rw [hrev_eq] at hidx
              have hno_hid : proof.firstHidden = false ∧ proof.runLengths = [n] := by
                cases hrl : proof.runLengths with
                | nil => exact absurd hrl hrl_ne
                | cons c₀ tl₀ =>
                  have hc₀ : 1 ≤ c₀ := hrl_pos c₀ (by rw [hrl]; exact List.mem_cons_self ..)
                  cases hfh : proof.firstHidden with
                  | true =>
                    rw [hrl, hfh, expandRuns_true, hhashes_nil] at hpr
                    dsimp only [parseRuns] at hpr
                    have hcov_pos : 0 < (cover 0 c₀).length := by
                      rw [cover.eq_def]; split
                      · next h0 => omega
                      · simp
                    simp [hcov_pos] at hpr
                  | false =>
                    cases tl₀ with
                    | nil =>
                      rw [hrl] at hsum_rl; dsimp [sumLengths] at hsum_rl
                      exact ⟨rfl, by rw [show c₀ = n by dsimp [n]; omega]⟩
                    | cons c₁ tl₁ =>
                      have hc₁ : 1 ≤ c₁ := hrl_pos c₁ (by rw [hrl]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
                      rw [hrl, hfh, expandRuns_false, hhashes_nil] at hpr
                      dsimp only [parseRuns] at hpr
                      cases ho : obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId wcP.1 (cover 0 c₀) wcP.2 with
                      | none => rw [ho] at hpr; cases hpr
                      | some bp =>
                        rw [ho] at hpr; dsimp only at hpr
                        split at hpr; · cases hpr
                        · rw [expandRuns_true] at hpr; dsimp only [parseRuns] at hpr
                          have hcov_pos : 0 < (cover c₀ c₁).length := by
                            rw [cover.eq_def]; split
                            · next h0 => omega
                            · simp
                          simp [hcov_pos] at hpr
              have hlen_c : commits.length = n := by
                rw [hno_hid.1, hno_hid.2, expandRuns_false, ← hme] at hpr
                dsimp only [parseRuns] at hpr
                cases ho : obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId wcP.1 (cover 0 n) wcP.2 with
                | none => rw [ho] at hpr; cases hpr
                | some bp =>
                  rw [ho] at hpr; dsimp only at hpr
                  split at hpr; · cases hpr
                  · next hge =>
                    dsimp only [expandRuns, parseRuns] at hpr
                    injection hpr with hp'; subst hp'
                    dsimp at hremE
                    have hle : commits.length ≤ n := List.drop_eq_nil_iff.mp hremE
                    omega
              refine ⟨hh64, huw, hno_hid.1, hno_hid.2, hme.symm, hlen_c, ?_, hpw, hidx⟩
              intro i hi
              rw [hno_hid.1, hno_hid.2, expandRuns_false, ← hme] at hpr
              dsimp only [parseRuns] at hpr
              cases ho : obtainBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId wcP.1 (cover 0 n) wcP.2 with
              | none => rw [ho] at hpr; cases hpr
              | some bp =>
                rw [ho] at hpr; dsimp only at hpr
                split at hpr; · cases hpr
                · dsimp only [expandRuns, parseRuns] at hpr
                  injection hpr with hp'; subst hp'
                  dsimp only [List.append_nil] at hrev_eq
                  have hbLen := obtainBlockSeeds_length ops.ggmLeft ops.ggmRight proof.seqId wcP.1 (cover 0 n) wcP.2 bp.1 bp.2 ho
                  have hsaltsLen := expandBlockSeeds_length ops.ggmLeft ops.ggmRight proof.seqId 0 n (cover 0 n) bp.1
                    (cover_validTiling 0 n) hbLen
                  let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight proof.seqId ((cover 0 n).zip bp.1)
                  refine ⟨salts[i]'(by dsimp [salts]; omega), ?_⟩
                  rw [← hrev_eq, List.append_nil, List.mem_map]
                  refine ⟨(⟨0, i⟩, (commits[i]'(by omega), salts[i]'(by dsimp [salts]; omega))), ?_, rfl⟩
                  rw [unitBlocks_mem_iff]
                  have htake_c : commits.take n = commits := by rw [← hlen_c, List.take_length]
                  rw [htake_c]
                  refine ⟨i, (by rw [List.length_zip, hlen_c, hsaltsLen, Nat.min_self]; exact hi), (by simp), ?_⟩
                  rw [List.getElem_zip]
    rcases hproof_full with ⟨hh64, huw, hfh0, hrl0, hent0, hlen_c, hmem_rev, hpw_rev, hidx_rev⟩
    -- Helper: extract metadata and `parseRuns` revealed list from `sliceByCommit ... false = some sp`!
    have hslice_info : ∀ (pred : Commit → Bool) (sp : PeakProof PubKey SeqId Seed Hash Commit Sig),
        sliceByCommit ops proof pred false = some sp →
        sp.author = proof.author ∧ sp.seqId = proof.seqId ∧
        sp.height = proof.height ∧ sp.unwritten = proof.unwritten ∧
        sp.seedMode = .prefix ∧ sp.seeds = proof.seeds ∧ sp.signature = proof.signature ∧
        sp.pad = proof.pad ∧
        ∃ rSp, parseRuns ops proof.seqId id (some ((peaks n).zip proof.seeds)) 0
            (expandRuns sp.firstHidden sp.runLengths) [] sp.hashes sp.entries = some rSp ∧
          rSp.revealed = rev.filter (fun t => pred t.2.1) := by
      intro pred sp hsp_eq
      unfold sliceByCommit at hsp_eq
      let keepIdx := fun idx => match (extractIndexedEntries 0 (expandRuns proof.firstHidden proof.runLengths) proof.entries).find? (fun p => p.1 == idx) with
        | some (_, c) => pred c | none => false
      have hcongr : rev.filter (fun t => keepIdx t.1) = rev.filter (fun t => pred t.2.1) := by
        apply List.filter_congr; intro t ht
        dsimp only [keepIdx]; rw [hidx_rev]
        have hpw2 : (rev.map fun x => (x.1, x.2.1)).Pairwise (fun a b => a.1 < b.1) := List.pairwise_map.mpr hpw_rev
        rw [find?_pairwise_unique hpw2 (List.mem_map.mpr ⟨t, ht, rfl⟩)]
      change (sliceProof ops proof id keepIdx false).map Prod.fst = some sp at hsp_eq
      cases hsp : sliceProof ops proof id keepIdx false with
      | none => rw [hsp] at hsp_eq; cases hsp_eq
      | some pr =>
        rcases pr with ⟨sl', r'⟩
        rw [hsp] at hsp_eq; dsimp at hsp_eq; injection hsp_eq with hsp_eq; subst hsp_eq
        have hne_f : rev.filter (fun t => keepIdx t.1) ≠ [] := by
          intro hnil
          rw [sliceProof_empty ops domain proof id keepIdx false root rev hver hnil] at hsp; cases hsp
        rcases sliceProof_verifies ops domain proof id keepIdx false root rev hver hne_f
            (Or.inr (Or.inl hmode_pfx)) with ⟨sl, hsl_eq, hvs, _⟩
        rw [hsp] at hsl_eq; injection hsl_eq with hp_eq
        have hsl_pr : sl' = sl := congrArg Prod.fst hp_eq
        subst sl
        rcases sliceProof_header_eq ops proof id keepIdx false sl' r' hsp with
          ⟨hfa, hfs, hfh, hfsig, hf_red⟩
        rcases hf_red rfl with ⟨hfm, hfu, hfsd, hfpad⟩
        refine ⟨hfa, hfs, hfh, hfu, hfm, hfsd, hfsig, hfpad, ?_⟩
        unfold verifyProofDetail at hvs
        rw [hfs] at hvs
        cases hhdr : headerChecksOk ops sl' with
        | false => simp [hhdr] at hvs
        | true =>
          simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hvs
          cases hwc : wideCoverForProof sl' with
          | none => simp [hwc] at hvs
          | some wcP =>
            have hwc_eq : wcP = (some ((peaks n).zip proof.seeds), []) := by
              unfold wideCoverForProof at hwc
              rw [hfm, hfh, hfu, hfsd] at hwc
              by_cases hlp : (proof.seeds.length == (peaks n).length) = true
              · simp only [n, hlp, ↓reduceIte, Option.some.injEq] at hwc; exact hwc.symm
              · simp only [n, hlp, ↓reduceIte] at hwc; cases hwc
            rw [hwc, hwc_eq] at hvs; dsimp only at hvs
            cases hpr : parseRuns ops proof.seqId id (some ((peaks n).zip proof.seeds)) 0
                (expandRuns sl'.firstHidden sl'.runLengths) [] sl'.hashes sl'.entries with
            | none => rw [hpr] at hvs; cases hvs
            | some parsed =>
              rw [hpr] at hvs; dsimp only at hvs
              by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
              · simp [hrem] at hvs
              · simp only [hrem] at hvs
                cases hstk : feedBlocks ops.hashNode []
                    ((parsed.blocks ++ unwrittenBlocks ops sl'.pad (2 ^ sl'.height - sl'.unwritten) sl'.unwritten).map
                      fun bh => (bh.1.h, bh.2)) with
                | nil => rw [hstk] at hvs; cases hvs
                | cons hd tl =>
                  cases tl with
                  | cons _ _ => rw [hstk] at hvs; cases hvs
                  | nil =>
                    rw [hstk] at hvs; dsimp only at hvs
                    by_cases hcd : (hd.1 == sl'.height &&
                        ops.verify sl'.author (ops.hashSign domain hd.2 proof.seqId sl'.height) sl'.signature) = true
                    · simp only [hcd, ↓reduceIte] at hvs; injection hvs with hp
                      exact ⟨parsed, rfl, (congrArg Prod.snd hp).trans hcongr⟩
                    · simp only [hcd, ↓reduceIte] at hvs; cases hvs
    rcases hslice_info inLeft leftProof hleft with ⟨hLa, hLs, hLh, hLu, hLm, hLsd, hLsig, hLpad, rL, hprL, hrevL⟩
    rcases hslice_info (fun c => !inLeft c) rightProof hright with ⟨hRa, hRs, hRh, hRu, hRm, hRsd, hRsig, hRpad, rR, hprR, hrevR⟩
    have hreun : reuniteSlices ops leftProof rightProof = some proof := by
      unfold reuniteSlices
      rw [hLm, hRm, hLa, hRa, hLs, hRs, hLh, hRh, hLu, hRu, hLsd, hRsd, hLsig, hRsig, hLpad, hRpad]
      have hn_ne0 : (n == 0) = false := beq_false_of_ne (by dsimp [n]; omega)
      have hnot64 : ¬ (proof.height ≥ 64) := by omega
      have hnotuw : ¬ (proof.unwritten ≥ 2 ^ proof.height) := by omega
      simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        show (2 ^ proof.height - proof.unwritten == 0) = false from hn_ne0,
        decide_eq_false hnot64, decide_eq_false hnotuw]
      change (match parseRuns ops proof.seqId id (some ((peaks n).zip proof.seeds)) 0 (expandRuns leftProof.firstHidden leftProof.runLengths) [] leftProof.hashes leftProof.entries,
          parseRuns ops proof.seqId id (some ((peaks n).zip proof.seeds)) 0 (expandRuns rightProof.firstHidden rightProof.runLengths) [] rightProof.hashes rightProof.entries with | _, _ => _) = _
      rw [hprL, hprR]
      dsimp only
      let combined := rL.revealed ++ rR.revealed
      have hlookup : ∀ i (hi : i < n),
          (combined.find? (fun t => t.1 == i)).map (fun t => t.2.1) = some (commits[i]'(by omega)) := by
        intro i hi
        rcases hmem_rev i hi with ⟨s, hms⟩
        have hin_comb : (i, commits[i]'(by omega), s) ∈ combined := by
          dsimp only [combined]; rw [hrevL, hrevR, List.mem_append, List.mem_filter, List.mem_filter]
          cases hc : inLeft (commits[i]'(by omega)) with
          | true => exact Or.inl ⟨hms, by simpa using hc⟩
          | false => exact Or.inr ⟨hms, by simp [hc]⟩
        have hsub_rev : ∀ t ∈ combined, t ∈ rev := by
          intro t ht; dsimp only [combined] at ht; rw [hrevL, hrevR, List.mem_append] at ht
          rcases ht with h1 | h2
          · exact (List.mem_filter.mp h1).1
          · exact (List.mem_filter.mp h2).1
        cases hfd : combined.find? (fun t => t.1 == i) with
        | none =>
          exact absurd (List.find?_eq_none.mp hfd _ hin_comb) (by simp)
        | some t =>
          have htm := hsub_rev t (List.mem_of_find?_eq_some hfd)
          have hti : t.1 = i := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × Commit × Seed => x.1 == i) hfd)
          rcases t with ⟨ti, td, ts⟩
          dsimp at hti; subst hti
          have huniq := pairwise_unique_idx hpw_rev htm hms
          simp [huniq.1]
      have hmap_range : ∀ k (hk : k ≤ n),
          mapOption (fun i => (combined.find? (fun t => t.1 == i)).map (fun t => t.2.1)) (List.range k) =
          some (commits.take k) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k' ihk =>
          intro hk
          rw [List.range_succ]
          have hmap_app : ∀ (f : Nat → Option Commit) (xs ys : List Nat) (rx ry : List Commit),
              mapOption f xs = some rx → mapOption f ys = some ry → mapOption f (xs ++ ys) = some (rx ++ ry) := by
            intro f xs
            induction xs with
            | nil => intro _ _ _ hx hy; dsimp [mapOption] at hx; injection hx with hx; subst hx; exact hy
            | cons a as iha =>
              intro ys rx ry hx hy
              dsimp [mapOption] at hx ⊢
              cases hfa : f a with
              | none => simp [hfa] at hx
              | some v =>
                cases hrest : mapOption f as with
                | none => simp [hfa, hrest] at hx
                | some vs =>
                  simp only [hfa, hrest, Option.some.injEq] at hx; subst hx
                  rw [iha ys vs ry hrest hy]; rfl
          have hlk' : mapOption (fun i => (combined.find? (fun t => t.1 == i)).map (fun t => t.2.1)) [k'] =
              some [commits[k']'(by omega)] := by
            dsimp [mapOption]; rw [hlookup k' (by omega)]
          rw [hmap_app _ _ _ _ _ (ihk (by omega)) hlk']
          congr 1
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
      have hfull_eq := hmap_range n (Nat.le_refl _)
      rw [show commits.take n = commits by rw [← hlen_c, List.take_length]] at hfull_eq
      rw [hfull_eq]
      dsimp only
      congr 1
      have hproof_rec : ∀ (p : PeakProof PubKey SeqId Seed Hash Commit Sig),
          p.firstHidden = false → p.runLengths = [2 ^ p.height - p.unwritten] →
          p.seedMode = .prefix → p.hashes = [] → p.entries = commits →
          { author := p.author, seqId := p.seqId, height := p.height, unwritten := p.unwritten,
            pad := p.pad, firstHidden := false, runLengths := [2 ^ p.height - p.unwritten],
            seedMode := .prefix, seeds := p.seeds, hashes := [], entries := commits,
            signature := p.signature } = p := by
        intro p h1 h2 h3 h4 h5; cases p; dsimp at h1 h2 h3 h4 h5; subst h1; subst h2; subst h3; subst h4; subst h5; rfl
      exact hproof_rec proof hfh0 hrl0 hmode_pfx hhashes_nil hent0
    refine ⟨proof, hreun, hcomp, hnotred, ?_⟩
    change (verifyProofDetail ops domain proof id).map (fun (_, r) => (proof.author, r.map fun t => t.2.1)) = some (proof.author, commits)
    rw [hver]
    simp [hcomm_eq]

/-- `redaction_hides_count_shape`, with no cryptographic assumption: both compacted proofs are
    full-tree proofs of the same height, so redacting them to the same mask gives the same shape. -/
theorem twinPeaks_redaction_hides_count_shape :
    ∀ {domain₁ domain₂ : Domain} {author₁ author₂ : PubKey}
        (tracker₁ : (twinPeaksScheme ops).Tracker domain₁ author₁)
        (tracker₂ : (twinPeaksScheme ops).Tracker domain₂ author₂)
        (keep₁ keep₂ : Commit → Bool) (k : Nat) (p₁ p₂ r₁ r₂ : (twinPeaksScheme ops).Proof),
      let commits₁ := (twinPeaksScheme ops).trackedCommits tracker₁
      let commits₂ := (twinPeaksScheme ops).trackedCommits tracker₂
      commits₁.length ≤ 2 ^ k → 2 ^ k < 2 * commits₁.length →
      commits₂.length ≤ 2 ^ k → 2 ^ k < 2 * commits₂.length →
      (∀ i, (commits₁.map keep₁).getD i false = (commits₂.map keep₂).getD i false) →
      (twinPeaksScheme ops).compact tracker₁ = [p₁] → (twinPeaksScheme ops).compact tracker₂ = [p₂] →
      (twinPeaksScheme ops).slice p₁ keep₁ true = some r₁ →
      (twinPeaksScheme ops).slice p₂ keep₂ true = some r₂ →
      (twinPeaksScheme ops).shape r₁ = (twinPeaksScheme ops).shape r₂ := by
  intro domain₁ domain₂ author₁ author₂ tr₁ tr₂ keep₁ keep₂ k p₁ p₂ r₁ r₂
  dsimp only
  intro hb₁ hb₁' hb₂ hb₂' hmask hc₁ hc₂ hs₁ hs₂
  dsimp [twinPeaksScheme] at hb₁ hb₁' hb₂ hb₂' hmask hc₁ hc₂ hs₁ hs₂ ⊢
  rcases compactTracker_eq_single author₁ tr₁.state p₁ hc₁ with ⟨sid₁, seeds₁, pad₁, sig₁, rfl⟩
  rcases compactTracker_eq_single author₂ tr₂.state p₂ hc₂ with ⟨sid₂, seeds₂, pad₂, sig₂, rfl⟩
  rw [sliceByCommit_fullTree] at hs₁ hs₂
  rcases Option.map_eq_some_iff.mp hs₁ with ⟨⟨r₁', rev₁⟩, hsl₁, hr₁⟩
  rcases Option.map_eq_some_iff.mp hs₂ with ⟨⟨r₂', rev₂⟩, hsl₂, hr₂⟩
  dsimp only at hr₁ hr₂
  subst hr₁; subst hr₂
  have hH₁ := treeHeight_eq_of_bucket k _ hb₁ hb₁'
  have hH₂ := treeHeight_eq_of_bucket k _ hb₂ hb₂'
  have hmask_lt : ∀ (L : List Commit) (f : Commit → Bool) (i : Nat),
      (decide (i < L.length) && (L.map f).getD i false) = (L.map f).getD i false := by
    intro L f i
    cases h : (L.map f).getD i false with
    | false => simp
    | true => simp [getD_map_false_lt L f i h]
  exact (sliceProof_redact_fullTree_shape_eq ops _ _ id id _ _
    tr₁.state.leaves.length tr₂.state.leaves.length rfl rfl rfl rfl rfl rfl
    (by simp only [mkFullTreeProof, hH₁, hH₂])
    (fun i => by rw [hmask_lt, hmask_lt]; exact hmask i)
    _ _ _ _ hsl₁ hsl₂).1

end General

/-- **Authenticity and correctness, for any seed type:** plain-Merkle-tree Twin Peaks satisfies
    every law of `Spec.SatisfiesAuthSpec` for any `Seed`, including `compact_single` (one proof
    for any non-empty session), `boundary_split_reunites` (for any `n`), and the shape half of
    count hiding. `SoundCrypto` (collision resistance and EUF-CMA) is used only by `unforgeable`,
    and `LawfulCrypto` only by `sign_complete` and `in_order_compacts` (§4.1). -/
theorem twinPeaks_satisfies_auth {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig] [DecidableEq Seed]
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (signedTrees : List (SignedTree Domain Commit Hash Seed SeqId PubKey))
    (hsound : SoundCrypto ops signedTrees) :
    Spec.SatisfiesAuthSpec (twinPeaksScheme ops) (signedTrees.map signedTreeToBatch) where
  unforgeable                 := twinPeaks_unforgeable ops signedTrees hsound.cr hsound.euf
  newWriter_empty             := fun _ => rfl
  sign_complete               := twinPeaks_sign_complete ops hlawful
  newTracker_empty            := fun _ _ => rfl
  in_order_compacts           := twinPeaks_in_order_compacts ops hlawful
  ingest_nonblocking          := by
    -- The two `match`es are separately compiled; case on the discriminant to identify them.
    intro _ _ tracker proof c hauth
    have h := twinPeaks_ingest_nonblocking ops tracker proof c hauth
    revert h
    cases (twinPeaksScheme ops).ingest tracker proof <;> exact id
  compact_single              := @fun _ _ => twinPeaks_compact_single ops
  slice_empty                 := twinPeaks_slice_empty ops
  slice_complete              := twinPeaks_slice_complete ops
  slice_redact_marks_redacted := twinPeaks_slice_redact_marks_redacted ops
  redaction_preserved         := twinPeaks_redaction_preserved ops
  redacted_cannot_reunite     := twinPeaks_redacted_cannot_reunite ops
  boundary_split_reunites     := twinPeaks_boundary_split_reunites ops
  redaction_hides_count_shape := @fun _ _ _ _ => twinPeaks_redaction_hides_count_shape ops

/-! ### 4.2 Secrecy, for Symbolic Seeds

  The secrecy laws of `Spec.SatisfiesSecrecySpec` say what cannot be derived, so they are only
  as meaningful as the derivation relation. They are proved for symbolic seeds: seeds are terms
  (`SymSeed SeqId`), the GGM functions are its constructors (`ops.ggmLeft = SymSeed.left`,
  `ops.ggmRight = SymSeed.right`), and `GgmDerivable ops` is then `DerivableFrom`. Besides
  `SoundCrypto` they use `SymbolicSeeds` (how honest writers derive salts and the pad). -/

/-- For symbolic seeds, derivability by the scheme's GGM functions is `DerivableFrom`. -/
theorem ggmDerivable_iff_derivableFrom {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left) (hggmR : ops.ggmRight = SymSeed.right)
    (known : List (SymSeed SeqId)) (t : SymSeed SeqId) :
    GgmDerivable ops known t ↔ DerivableFrom known t := by
  constructor
  · intro h
    induction h with
    | base hm => exact .base hm
    | left sid h p _ ih => rw [hggmL]; exact .left sid h p ih
    | right sid h p _ ih => rw [hggmR]; exact .right sid h p ih
  · intro h
    induction h with
    | base hm => exact .base hm
    | left sid h p _ ih =>
      have := GgmDerivable.left (ops := ops) sid h p ih; rwa [hggmL] at this
    | right sid h p _ ih =>
      have := GgmDerivable.right (ops := ops) sid h p ih; rwa [hggmR] at this
/-- **Redacted Proof Opacity (§9.2, count hiding):** for any verified redacted proof, the
    padding pad of its honest signed tree is not derivable from the proof's seeds, and every hidden
    block `b` (with hash `x`) is blinded:
    - `x` is the honest `padTreeHash` of the signed subtree at `b`, and one of that hash's secret
      inputs (`padTreeInputs`) is not derivable from the proof's seeds;
    - concretely, if `b` starts at a written position its leaf salt is not derivable, and if it
      starts in the padding region the pad is not derivable. -/
theorem redacted_hidden_blocks_blinded {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (hsound : SoundCrypto ops signedTrees)
    (hsym : SymbolicSeeds ops signedTrees)
    (domain : Domain) (proof : PeakProof PubKey SeqId (SymSeed SeqId) Hash Commit Sig)
    (root : Hash) (rev : List (Nat × Commit × (SymSeed SeqId)))
    (hver : verifyProofDetail ops domain proof id = some (root, rev))
    (hred : proof.seedMode = .revealed) :
    ∃ st ∈ signedTrees,
      st.domain = domain ∧ st.author = proof.author ∧ st.height = proof.height ∧
      (∀ idx r salt, (idx, r, salt) ∈ rev → idx < st.n ∧ (idx, (r, salt)) ∈ treeLeaves st.tree) ∧
      ¬ DerivableFrom proof.seeds st.pad ∧
      (∀ b ∈ proof.hiddenBlocks, b.endExcl ≤ 2 ^ st.height ∧
        ∀ v, (b.p, v) ∈ treeLeaves st.tree → b.p < st.n → ¬ DerivableFrom proof.seeds v.2) ∧
      ∀ b x, (b, x) ∈ proof.hiddenBlocks.zip proof.hashes →
        ∃ t' : DyadicTree (Commit × (SymSeed SeqId)) b.h b.p,
          (∀ e ∈ treeLeaves t', e ∈ treeLeaves st.tree) ∧
          x = padTreeHash ops st.seqId st.pad st.n t' ∧
          ∃ s ∈ padTreeInputs st.pad st.n t', ¬ DerivableFrom proof.seeds s := by
  rcases verifyProof_sound_blocks ops hsound.cr signedTrees hsound.euf domain proof id root rev hver with
    ⟨st, hst_mem, hdom, hauth_st, hst_seq, hst_heq, _, hrev_in, hblocks⟩
  rcases hsym.honestSeed st hst_mem with ⟨rootSeed, hpad_eq, hhonest⟩
  rw [hst_seq] at hhonest
  -- Unpack verification of a `SeedMode.revealed` proof.
  have hver' := hver
  unfold verifyProofDetail at hver'
  cases hhdr : headerChecksOk ops proof with
  | false => simp [hhdr] at hver'
  | true =>
  rcases headerChecksOk_unpack ops proof hhdr with ⟨_, hh64, huw, _, _, hsum, _⟩
  simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver'
  have hwc_rev : wideCoverForProof proof = some (none, proof.seeds) := by
    unfold wideCoverForProof; rw [hred]
  rw [hwc_rev] at hver'; dsimp only at hver'
  cases hpr : parseRuns ops proof.seqId id none 0 (expandRuns proof.firstHidden proof.runLengths) proof.seeds proof.hashes proof.entries with
  | none => rw [hpr] at hver'; cases hver'
  | some parsed =>
  rw [hpr] at hver'; dsimp only at hver'
  by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
  · simp [hrem] at hver'
  have hremS : parsed.remSeeds = [] := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
    exact Classical.byContradiction fun h => hrem (Or.inl (Or.inl h))
  have hrev_eq : parsed.revealed = rev := by
    simp only [hrem] at hver'
    cases hstk : feedBlocks ops.hashNode []
        ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
          fun bh => (bh.1.h, bh.2)) with
    | nil => rw [hstk] at hver'; cases hver'
    | cons hd tl =>
      cases tl with
      | cons _ _ => rw [hstk] at hver'; cases hver'
      | nil =>
        rw [hstk] at hver'; dsimp only at hver'
        by_cases hc : (hd.1 == proof.height &&
            ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
        · simp only [hc, ↓reduceIte] at hver'; injection hver' with hp; exact congrArg Prod.snd hp
        · simp only [hc] at hver'; cases hver'
  -- Every consumed seed sits in `parsed.revealedCover`.
  have hcons_in_cov : ∀ pos0 runs0 s0 h0 e0 res0,
      parseRuns ops proof.seqId id none pos0 runs0 s0 h0 e0 = some res0 →
      res0.remSeeds = [] →
      ∀ s ∈ s0, ∃ b, (b, s) ∈ res0.revealedCover := by
    intro pos0 runs0
    induction runs0 generalizing pos0 with
    | nil =>
      intro s0 _ _ _ hp' hrem' s hs
      dsimp [parseRuns] at hp'; injection hp' with hp'; subst hp'; dsimp at hrem'; rw [hrem'] at hs; cases hs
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
            exact ihr (pos0 + c0) s0 _ e0 t0 h1 hrem' s hs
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
            · cases h1 : parseRuns ops proof.seqId id none (pos0 + c0) tl (s0.drop (cover pos0 c0).length) h0 (e0.drop c0) with
              | none => rw [h1] at hp'; cases hp'
              | some t0 =>
                rw [h1] at hp'; injection hp' with hp'; subst hp'
                have hsplit_s : s0 = s0.take (cover pos0 c0).length ++ s0.drop (cover pos0 c0).length :=
                  (List.take_append_drop _ _).symm
                rw [hsplit_s, List.mem_append] at hs
                rcases hs with hcur_s | htl_s
                · rcases List.mem_iff_getElem.mp hcur_s with ⟨i, hi, hg⟩
                  have hlt : i < (cover pos0 c0).length := by rw [List.length_take] at hi; omega
                  refine ⟨(cover pos0 c0)[i], List.mem_append_left _ ?_⟩
                  rw [List.mem_iff_getElem]
                  exact ⟨i, by rw [List.length_zip, List.length_take]; omega, by rw [List.getElem_zip, hg]⟩
                · rcases ihr (pos0 + c0) _ h0 _ t0 h1 hrem' s htl_s with ⟨b, hb⟩
                  exact ⟨b, List.mem_append_right _ hb⟩
  -- Every seed-cover block is canonical: its seed is `GGM(K_root)` at that block, below height 64.
  have hcov_sp := (parseRuns_revealed_spec ops proof.seqId id none 0 (expandRuns proof.firstHidden proof.runLengths)
    proof.seeds proof.hashes proof.entries parsed hpr).2.2
  have hrunTot : segTotal (expandRuns proof.firstHidden proof.runLengths) ≤ 2 ^ proof.height := by
    rw [segTotal_expandRuns, hsum]; omega
  have hcanon : ∀ b s, (b, s) ∈ parsed.revealedCover →
      b.h < 64 ∧ b.Aligned ∧ b.endExcl ≤ 2 ^ 64 ∧
      s = deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed b.h b.p := by
    intro b s hb_cov
    have hb_end := (parseRuns_revealedCover_bounds ops proof.seqId id none 0 _ proof.seeds proof.hashes proof.entries
      parsed hpr b s hb_cov).2
    rcases hcov_sp b s hb_cov with ⟨hbal, hb_idx⟩
    have hpowH : 2 ^ proof.height < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hh64
    have hbe64 : b.endExcl ≤ 2 ^ 64 := by omega
    have hbh : b.h < 64 := by
      have h1 : 2 ^ b.h < 2 ^ 64 := by dsimp [Peak.endExcl, Peak.size] at hb_end; omega
      exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
    have hbh64 : b.h ≤ 64 := by omega
    have hbp_c : b.ContainsIndex b.p := ⟨Nat.le_refl _, by have := b.size_pos; dsimp [Peak.endExcl]; omega⟩
    rcases hb_idx b.p hbp_c with ⟨r₀, hr₀⟩
    rw [hrev_eq] at hr₀
    have hsalt_bp := hhonest b.p r₀ _ (hrev_in b.p r₀ _ hr₀).1 (hrev_in b.p r₀ _ hr₀).2
    have hs_eq_target : deriveSubseed SymSeed.left SymSeed.right proof.seqId b.h b.p s 0 b.p =
        deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed 0 b.p := by
      rw [← hggmL, ← hggmR]; exact hsalt_bp
    have hb_sub64 : b.SubsetOf ⟨64, 0⟩ := by
      dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega
    have hleaf_sub_b : (Peak.mk 0 b.p).SubsetOf b := by
      dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]; have hsz := b.size_pos; dsimp [Peak.size] at hsz; omega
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
    exact ⟨hbh, hbal, hbe64, hder_inj b.h b.p s _ (hs_eq_target.trans htrans_bp.symm)⟩
  -- The pad is not derivable (`padSeparated`).
  have hpad_nd : ¬ DerivableFrom proof.seeds st.pad := by
    intro hderiv
    rw [derivableFrom_iff_descendant] at hderiv
    rcases hderiv with ⟨s, hs_mem, hdesc⟩
    rcases hcons_in_cov 0 _ proof.seeds proof.hashes proof.entries parsed hpr hremS s hs_mem with ⟨b, hb_cov⟩
    rcases hcanon b s hb_cov with ⟨hbh, _, _, rfl⟩
    have := hsym.padSeparated rootSeed proof.seqId st.n b.h b.p hbh
    rw [hggmL, hggmR, ← hpad_eq] at this
    exact this hdesc
  -- The salt at the first position of a hidden block is not derivable.
  have hsalt_nd : ∀ b ∈ proof.hiddenBlocks, ∀ v, (b.p, v) ∈ treeLeaves st.tree → b.p < st.n →
      ¬ DerivableFrom proof.seeds v.2 := by
    intro b hb v hv hlt hderiv
    have hsalt : v.2 = deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed 0 b.p := by
      rw [← hggmL, ← hggmR]; exact hhonest b.p v.1 v.2 hlt hv
    have hbb := hiddenRunBlocks_bounds 0 _ b hb
    have hpowH : 2 ^ proof.height < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hh64
    have hj64 : b.p < 2 ^ 64 := by have := b.size_pos; dsimp [Peak.endExcl] at hbb; omega
    rw [hsalt] at hderiv
    rw [derivableFrom_iff_descendant] at hderiv
    rcases hderiv with ⟨s, hs_mem, hdesc⟩
    rcases hcons_in_cov 0 _ proof.seeds proof.hashes proof.entries parsed hpr hremS s hs_mem with ⟨b', hb_cov⟩
    have hnot := parseRuns_hidden_not_in_cover ops proof.seqId id none 0 _ proof.seeds proof.hashes proof.entries
      parsed hpr b hb b' s hb_cov
    rcases hcanon b' s hb_cov with ⟨_, hbal, hbe64, rfl⟩
    exact redacted_salt_not_derivable proof.seqId ⟨64, 0⟩ (Nat.dvd_zero _) rootSeed [b']
      (fun b'' hb'' => by
        rw [List.mem_singleton.mp hb'']
        exact ⟨hbal, by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega⟩)
      b.p ⟨Nat.zero_le _, by dsimp [Peak.endExcl, Peak.size]; exact hj64⟩
      (fun b'' hb'' => by rw [List.mem_singleton.mp hb'']; exact hnot)
      (by rw [derivableFrom_iff_descendant]; exact ⟨_, List.mem_cons_self .., hdesc⟩)
  refine ⟨st, hst_mem, hdom, hauth_st, hst_heq, hrev_in, hpad_nd, ?_, ?_⟩
  · intro b hb
    refine ⟨?_, hsalt_nd b hb⟩
    have := (hiddenRunBlocks_bounds 0 _ b hb).2.2
    rw [hst_heq]; omega
  · intro b x hbx
    have hb : b ∈ proof.hiddenBlocks := (List.of_mem_zip hbx).1
    rcases hblocks none proof.seeds parsed hwc_rev hpr b x
        (parseRuns_hidden_mem_blocks ops proof.seqId id none 0 _ proof.seeds proof.hashes proof.entries parsed hpr
          (b, x) hbx) with ⟨t', hx, hsub⟩
    refine ⟨t', hsub, hx, ?_⟩
    rcases padTreeInputs_first st.pad st.n t' with ⟨hge, hlt⟩
    by_cases hbn : st.n ≤ b.p
    · exact ⟨st.pad, hge hbn, hpad_nd⟩
    · rcases hlt (by omega) with ⟨v, hv, hin⟩
      exact ⟨v.2, hin, hsalt_nd b hb v (hsub _ hv) (by omega)⟩

/-- `redaction_confidential`, for symbolic seeds, under `SoundCrypto` and `SymbolicSeeds`. -/
theorem twinPeaks_redaction_confidential {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig]
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (hsound : SoundCrypto ops signedTrees)
    (hsym : SymbolicSeeds ops signedTrees) :
    ∀ domain proof author revealed,
      (twinPeaksScheme ops).Authenticates domain proof author revealed →
      (twinPeaksScheme ops).isRedacted proof = true →
      ∃ batch ∈ signedTrees.map signedTreeToBatch,
        batch.domain = domain ∧
        batch.author = author ∧
        ∀ c secret, (c, secret) ∈ batch.entries → c ∉ revealed →
          ¬ (twinPeaksScheme ops).CanDerive ((twinPeaksScheme ops).exposedSecrets proof) secret := by
  intro domain proof author revealed hauth hred
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth hred ⊢
  simp only [ggmDerivable_iff_derivableFrom ops hggmL hggmR]
  have hrm : proof.seedMode = .revealed := beq_iff_eq.mp hred
  cases hver : verifyProofDetail ops domain proof id with
  | none => simp [hver] at hauth
  | some pair =>
    rcases pair with ⟨root, rev⟩
    simp only [hver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth
    rcases hauth with ⟨rfl, rfl⟩
    rcases verifyProof_sound ops hsound.cr signedTrees hsound.euf domain proof id root rev hver with
      ⟨st, hst_mem, hdom, hauth_st, hst_seq, hst_heq, _, hrev_in⟩
    rcases hsym.honestSeed st hst_mem with ⟨rootSeed, _, hhonest⟩
    rw [hst_seq] at hhonest
    refine ⟨signedTreeToBatch st, List.mem_map.mpr ⟨st, hst_mem, rfl⟩, hdom, hauth_st, ?_⟩
    intro c secret hmem_b hnot_rev
    -- Find leaf index `j` of `(c, secret)` in `treeLeaves st.tree`:
    change (c, secret) ∈ (treeLeaves st.tree).filterMap _ at hmem_b
    rw [List.mem_filterMap] at hmem_b
    rcases hmem_b with ⟨⟨j, ⟨d₀, s₀⟩⟩, hjl, hlv_eq⟩
    by_cases hjn : j < st.n
    · simp only [leafWrittenEntry, hjn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv_eq
      rcases hlv_eq with ⟨hd0, hs0⟩
      subst d₀; subst s₀
      have hsec_eq : secret = deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed 0 j := by
        rw [← hggmL, ← hggmR]; exact hhonest j c secret hjn hjl
      have hj_bounds := (treeLeaves_pairwise st.tree).2 (j, (c, secret)) hjl
      have hst_h_le64 : st.height < 64 := by
        rw [hst_heq]
        unfold verifyProofDetail at hver
        cases hhdr : headerChecksOk ops proof with
        | false => simp [hhdr] at hver
        | true => exact (headerChecksOk_unpack ops proof hhdr).2.1
      -- Show every seed `s ∈ proof.seeds` equals `deriveSubseed 64 0 rootSeed b.h b.p` for some
      -- aligned block `b` NOT containing `j`!
      have hseeds_disj : ∀ s ∈ proof.seeds,
          ∃ b : Peak, b.h ≤ 64 ∧ b.Aligned ∧ b.endExcl ≤ 2 ^ 64 ∧ ¬ b.ContainsIndex j ∧
            s = deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed b.h b.p := by
        -- Unpack `parseRuns` with `wideCover = none` (`proof.seedMode = .revealed`):
        -- every consumed seed `s ∈ proof.seeds` appears in `parsed.revealedCover` paired with `b`!
        have hcons_in_cov : ∀ pos0 runs0 s0 h0 e0 res0,
            parseRuns ops proof.seqId id none pos0 runs0 s0 h0 e0 = some res0 →
            res0.remSeeds = [] →
            ∀ s ∈ s0, ∃ b, (b, s) ∈ res0.revealedCover ∧ b.endExcl ≤ pos0 + runs0.foldr (fun rc acc => rc.2 + acc) 0 := by
          intro pos0 runs0
          induction runs0 generalizing pos0 with
          | nil => intro s0 _ _ _ hp' hrem' s hs; dsimp [parseRuns] at hp'; injection hp' with hp'; subst hp'; dsimp at hrem'; rw [hrem'] at hs; cases hs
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
                · next hlenS =>
                  injection ho with hbp; injection hbp with hbS hrS; subst hbS; subst hrS
                  split at hp'; · cases hp'
                  · cases h1 : parseRuns ops proof.seqId id none (pos0 + c0) tl (s0.drop (cover pos0 c0).length) h0 (e0.drop c0) with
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
                        refine ⟨i, by rw [List.length_zip, List.length_take]; omega, by rw [List.getElem_zip, hg]⟩
                      · rcases ihr (pos0 + c0) _ h0 _ t0 h1 hrem' s htl_s with ⟨b, hb, hbe⟩
                        exact ⟨b, List.mem_append_right _ hb, by dsimp; omega⟩
        -- Now relate every `(b, s) ∈ parsed.revealedCover` to `deriveSubseed 64 0 rootSeed b.h b.p`!
        unfold verifyProofDetail at hver
        cases hhdr : headerChecksOk ops proof with
        | false => simp [hhdr] at hver
        | true =>
          rcases headerChecksOk_unpack ops proof hhdr with ⟨_, hh64, huw, _, _, hsum, _⟩
          simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hver
          have hwc_rev : wideCoverForProof proof = some (none, proof.seeds) := by unfold wideCoverForProof; rw [hrm]
          rw [hwc_rev] at hver; dsimp only at hver
          cases hpr : parseRuns ops proof.seqId id none 0 (expandRuns proof.firstHidden proof.runLengths) proof.seeds proof.hashes proof.entries with
          | none => rw [hpr] at hver; cases hver
          | some parsed =>
            rw [hpr] at hver; dsimp only at hver
            by_cases hrem : (!parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty) = true
            · simp [hrem] at hver
            · have hremS : parsed.remSeeds = [] := by
                simp only [Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hrem
                exact Classical.byContradiction fun h => hrem (Or.inl (Or.inl h))
              have hrev_eq : parsed.revealed = rev := by
                simp only [hrem] at hver
                cases hstk : feedBlocks ops.hashNode []
                    ((parsed.blocks ++ unwrittenBlocks ops proof.pad (2 ^ proof.height - proof.unwritten) proof.unwritten).map
                      fun bh => (bh.1.h, bh.2)) with
                | nil => rw [hstk] at hver; cases hver
                | cons hd tl =>
                  cases tl with
                  | cons _ _ => rw [hstk] at hver; cases hver
                  | nil =>
                    rw [hstk] at hver; dsimp only at hver
                    by_cases hc : (hd.1 == proof.height &&
                        ops.verify proof.author (ops.hashSign domain hd.2 proof.seqId proof.height) proof.signature) = true
                    · simp only [hc, ↓reduceIte] at hver; injection hver with hp; exact congrArg Prod.snd hp
                    · simp only [hc, ↓reduceIte] at hver; cases hver
              have hcov_sp := (parseRuns_revealed_spec ops proof.seqId id none 0 (expandRuns proof.firstHidden proof.runLengths)
                proof.seeds proof.hashes proof.entries parsed hpr).2.2
              intro s hs
              rcases hcons_in_cov 0 (expandRuns proof.firstHidden proof.runLengths) proof.seeds proof.hashes proof.entries
                  parsed hpr hremS s hs with ⟨b, hb_cov, hb_end⟩
              rw [sumLengths_expandRuns, hsum] at hb_end
              rcases hcov_sp b s hb_cov with ⟨hbal, hb_idx⟩
              have hpow64 : 2 ^ proof.height ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
              have hbe64 : b.endExcl ≤ 2 ^ 64 := by omega
              have hbh64 : b.h ≤ 64 := by
                have : 2 ^ b.h ≤ 2 ^ 64 := by dsimp [Peak.endExcl, Peak.size] at hbe64; omega
                exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp this
              have hnot_j : ¬ b.ContainsIndex j := by
                intro hcj
                rcases hb_idx j hcj with ⟨r', hr'⟩
                rw [hrev_eq] at hr'
                have hin_t := (hrev_in j r' _ hr').2
                have heq_l := treeLeaves_unique_idx st.tree hin_t hjl
                injection heq_l with hc_eq _
                subst hc_eq
                exact hnot_rev (List.mem_map.mpr ⟨(j, r', _), hr', rfl⟩)
              -- Now show `s = deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed b.h b.p`!
              have hbp_c : b.ContainsIndex b.p := ⟨Nat.le_refl _, by have := b.size_pos; dsimp [Peak.endExcl]; omega⟩
              rcases hb_idx b.p hbp_c with ⟨r₀, hr₀⟩
              rw [hrev_eq] at hr₀
              have hleaf_bp := (hrev_in b.p r₀ _ hr₀).2
              have hsalt_bp := hhonest b.p r₀ _ (hrev_in b.p r₀ _ hr₀).1 hleaf_bp
              -- Both `s` and `deriveSubseed 64 0 rootSeed b.h b.p` derive `deriveSubseed 64 0 rootSeed 0 b.p` in `b.h` steps!
              have hs_eq_target : deriveSubseed SymSeed.left SymSeed.right proof.seqId b.h b.p s 0 b.p =
                  deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed 0 b.p := by
                rw [← hggmL, ← hggmR]; exact hsalt_bp
              have hb_sub64 : b.SubsetOf ⟨64, 0⟩ := by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega
              have hleaf_sub_b : (Peak.mk 0 b.p).SubsetOf b := by
                dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size]; have hsz := b.size_pos; dsimp [Peak.size] at hsz; omega
              have htrans_bp : deriveSubseed SymSeed.left SymSeed.right proof.seqId b.h b.p
                  (deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed b.h b.p) 0 b.p =
                  deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed 0 b.p :=
                deriveSubseed_trans SymSeed.left SymSeed.right proof.seqId ⟨64, 0⟩ b ⟨0, b.p⟩ rootSeed
                  (Nat.dvd_zero _) hbal (Nat.zero_le _) hbh64 hleaf_sub_b hb_sub64
              -- `deriveSubseed SymSeed.left SymSeed.right proof.seqId h p x 0 p` applies `SymSeed.left` `h` times, which is injective in `x`!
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
                  simp only [Nat.not_succ_le_zero, ↓reduceIte, Nat.add_sub_cancel, hlt] at h0
                  have hleft_eq := ihd p₀ _ _ h0
                  injection hleft_eq
              have hs_canon := hder_inj b.h b.p s (deriveSubseed SymSeed.left SymSeed.right proof.seqId 64 0 rootSeed b.h b.p)
                (hs_eq_target.trans htrans_bp.symm)
              exact ⟨b, hbh64, hbal, hbe64, hnot_j, hs_canon⟩
      rw [hsec_eq]
      -- Apply `redacted_salt_not_derivable` from `GGM.lean`!
      have hj64 : j < 2 ^ 64 := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_of_lt hst_h_le64)
        omega
      intro hderiv
      rw [derivableFrom_iff_descendant] at hderiv
      rcases hderiv with ⟨s, hs_mem, hdesc⟩
      rcases hseeds_disj s hs_mem with ⟨b, hbh64, hbal, hbe64, hnot_j, rfl⟩
      exact redacted_salt_not_derivable proof.seqId ⟨64, 0⟩ (Nat.dvd_zero _) rootSeed [b]
        (fun b' hb' => by
          rw [List.mem_singleton.mp hb']
          exact ⟨hbal, by dsimp [Peak.SubsetOf, Peak.endExcl, Peak.size] at hbe64 ⊢; omega⟩)
        j ⟨Nat.zero_le _, by dsimp [Peak.endExcl, Peak.size]; exact hj64⟩
        (fun b' hb' => by rw [List.mem_singleton.mp hb']; exact hnot_j)
        (by rw [derivableFrom_iff_descendant]; exact ⟨_, List.mem_cons_self .., hdesc⟩)
    · simp [leafWrittenEntry, hjn] at hlv_eq

/-- `redaction_hides_count_opaque`, for symbolic seeds, under `SoundCrypto` and `SymbolicSeeds`:
    every hidden block starts at an excised leaf or in the padding region. -/
theorem twinPeaks_redaction_hides_count_opaque {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig]
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (hsound : SoundCrypto ops signedTrees)
    (hsym : SymbolicSeeds ops signedTrees) :
    ∀ domain proof author revealed,
      (twinPeaksScheme ops).Authenticates domain proof author revealed →
      (twinPeaksScheme ops).isRedacted proof = true →
      ∃ batch ∈ signedTrees.map signedTreeToBatch,
        batch.domain = domain ∧
        batch.author = author ∧
        ∀ span ∈ (twinPeaksScheme ops).hiddenSpans proof, ∃ i, span.1 ≤ i ∧ i < span.1 + span.2 ∧
          ((∃ c secret, batch.entries[i]? = some (c, secret) ∧
              ¬ (twinPeaksScheme ops).CanDerive ((twinPeaksScheme ops).exposedSecrets proof) secret) ∨
           (batch.entries.length ≤ i ∧
              ∃ pad, batch.padding = some pad ∧
                ¬ (twinPeaksScheme ops).CanDerive ((twinPeaksScheme ops).exposedSecrets proof) pad)) := by
  intro domain proof author revealed hauth hred
  dsimp [Spec.Scheme.Authenticates, twinPeaksScheme] at hauth hred ⊢
  simp only [ggmDerivable_iff_derivableFrom ops hggmL hggmR]
  have hrm : proof.seedMode = .revealed := beq_iff_eq.mp hred
  cases hver : verifyProofDetail ops domain proof id with
  | none => simp [hver] at hauth
  | some pair =>
    rcases pair with ⟨root, rev⟩
    simp only [hver, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hauth
    rcases hauth with ⟨rfl, rfl⟩
    rcases redacted_hidden_blocks_blinded ops hggmL hggmR signedTrees hsound hsym domain proof root rev
        hver hrm with ⟨st, hst_mem, hdom, hauth_st, _, _, hpad_nd, hhid, _⟩
    refine ⟨signedTreeToBatch st, List.mem_map.mpr ⟨st, hst_mem, rfl⟩, hdom, hauth_st, ?_⟩
    intro span hspan
    rcases List.mem_map.mp hspan with ⟨b, hb, rfl⟩
    rcases hhid b hb with ⟨hbend, hsalt⟩
    have hbsz := b.size_pos
    refine ⟨b.p, Nat.le_refl _, by omega, ?_⟩
    have hfst := treeLeaves_map_fst st.tree
    by_cases hbn : b.p < st.n
    · left
      have hmem : b.p ∈ (treeLeaves st.tree).map Prod.fst := by
        rw [hfst, List.mem_range'_1]
        dsimp [Peak.endExcl] at hbend
        omega
      rcases List.mem_map.mp hmem with ⟨⟨j, v⟩, hv, hj⟩
      dsimp only at hj
      subst hj
      refine ⟨v.1, v.2, ?_, hsalt v hv hbn⟩
      have := filterMap_leafWrittenEntry_getElem? st.n (treeLeaves st.tree) 0 _ hfst b.p v hv hbn
      simp only [Nat.sub_zero] at this
      exact this
    · right
      refine ⟨?_, st.pad, rfl, hpad_nd⟩
      have := filterMap_leafWrittenEntry_length st.n (treeLeaves st.tree) 0 _ hfst
      dsimp [signedTreeToBatch]
      omega

/-- **Secrecy, for symbolic seeds:** plain-Merkle-tree Twin Peaks satisfies every law of
    `Spec.SatisfiesSecrecySpec` when seeds are symbolic, under `SoundCrypto` and
    `SymbolicSeeds`. (`canDerive_mem` holds for any seed type.) -/
theorem twinPeaks_satisfies_secrecy {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig]
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (hsound : SoundCrypto ops signedTrees)
    (hsym : SymbolicSeeds ops signedTrees) :
    Spec.SatisfiesSecrecySpec (twinPeaksScheme ops) (signedTrees.map signedTreeToBatch) where
  canDerive_mem := fun _ _ hm => GgmDerivable.base hm
  redaction_confidential :=
    twinPeaks_redaction_confidential ops hggmL hggmR signedTrees hsound hsym
  redaction_hides_count_opaque :=
    twinPeaks_redaction_hides_count_opaque ops hggmL hggmR signedTrees hsound hsym

/-! ### 4.3 The Full Specification -/

/-- **Main Refinement Theorem:** for symbolic seeds, plain-Merkle-tree Twin Peaks satisfies
    **every** law of `Spec.SatisfiesSpec`: `twinPeaks_satisfies_auth` (which holds for any seed
    type) together with `twinPeaks_satisfies_secrecy`. -/
theorem twinPeaks_satisfies_spec {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig]
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (hsound : SoundCrypto ops signedTrees)
    (hsym : SymbolicSeeds ops signedTrees) :
    Spec.SatisfiesSpec (twinPeaksScheme ops) (signedTrees.map signedTreeToBatch) :=
  { toSatisfiesAuthSpec := twinPeaks_satisfies_auth ops hlawful signedTrees hsound
    toSatisfiesSecrecySpec := twinPeaks_satisfies_secrecy ops hggmL hggmR signedTrees hsound hsym }

/-- Count hiding as one law: the two count-hiding fields of `Spec.SatisfiesSpec`,
    `redaction_hides_count_shape` and `redaction_hides_count_opaque`, give the conjunction below
    (the single law `redaction_hides_count` they were split from). Lean accepts each field as the
    corresponding conjunct, so the field types are definitionally equal to the two conjuncts; the
    converse is `And.left` / `And.right`. -/
theorem _root_.TwinPeaks.Spec.SatisfiesSpec.redaction_hides_count
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    {signedLog : List (Spec.SignedBatch Domain Author Commit S.Secret)}
    (h : Spec.SatisfiesSpec S signedLog) :
    (∀ {domain₁ domain₂ : Domain} {author₁ author₂ : Author}
        (tracker₁ : S.Tracker domain₁ author₁) (tracker₂ : S.Tracker domain₂ author₂)
        (keep₁ keep₂ : Commit → Bool) (k : Nat) (p₁ p₂ r₁ r₂ : S.Proof),
      let commits₁ := S.trackedCommits tracker₁
      let commits₂ := S.trackedCommits tracker₂
      commits₁.length ≤ 2 ^ k → 2 ^ k < 2 * commits₁.length →
      commits₂.length ≤ 2 ^ k → 2 ^ k < 2 * commits₂.length →
      (∀ i, (commits₁.map keep₁).getD i false = (commits₂.map keep₂).getD i false) →
      S.compact tracker₁ = [p₁] → S.compact tracker₂ = [p₂] →
      S.slice p₁ keep₁ true = some r₁ → S.slice p₂ keep₂ true = some r₂ →
      S.shape r₁ = S.shape r₂) ∧
    (∀ domain proof author revealed,
      S.Authenticates domain proof author revealed →
      S.isRedacted proof = true →
      ∃ batch ∈ signedLog,
        batch.domain = domain ∧
        batch.author = author ∧
        ∀ span ∈ S.hiddenSpans proof, ∃ i, span.1 ≤ i ∧ i < span.1 + span.2 ∧
          ((∃ c secret, batch.entries[i]? = some (c, secret) ∧
              ¬ S.CanDerive (S.exposedSecrets proof) secret) ∨
           (batch.entries.length ≤ i ∧
              ∃ pad, batch.padding = some pad ∧
                ¬ S.CanDerive (S.exposedSecrets proof) pad))) :=
  ⟨h.redaction_hides_count_shape, h.redaction_hides_count_opaque⟩

/-! ## 5. Commit-Graph Forks -/

/-- The four laws of `Spec.SatisfiesAuthSpec` that forking uses: `slice_empty`, `slice_complete`,
    `slice_redact_marks_redacted` and `redacted_cannot_reunite` (stated as there). -/
structure ForkLaws {Domain Author SigningKey Commit : Type}
    (S : Spec.Scheme Domain Author SigningKey Commit) : Prop where
  slice_empty :
    ∀ domain proof author commits keep redact,
      S.Authenticates domain proof author commits →
      commits.filter keep = [] →
      S.slice proof keep redact = none
  slice_complete :
    ∀ domain proof author commits keep redact,
      S.Authenticates domain proof author commits →
      commits.filter keep ≠ [] →
      (redact = true ∨ S.isSplittable proof = true) →
      ∃ sliced,
        S.slice proof keep redact = some sliced ∧
        S.Authenticates domain sliced author (commits.filter keep)
  slice_redact_marks_redacted :
    ∀ proof keep out,
      S.slice proof keep true = some out → S.isRedacted out = true
  redacted_cannot_reunite :
    ∀ p₁ p₂,
      S.isRedacted p₁ = true ∨ S.isRedacted p₂ = true → S.reunite p₁ p₂ = none

theorem _root_.TwinPeaks.Spec.SatisfiesAuthSpec.toForkLaws
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    {signedLog : List (Spec.SignedBatch Domain Author Commit S.Secret)}
    (hspec : Spec.SatisfiesAuthSpec S signedLog) : ForkLaws S :=
  ⟨hspec.slice_empty, hspec.slice_complete, hspec.slice_redact_marks_redacted,
    hspec.redacted_cannot_reunite⟩

/-- Every proof that `forkProofs` keeps is a redacting slice of a proof of the graph, and
    authenticates the kept commits of that proof. -/
theorem mem_forkProofs
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    (hlaws : ForkLaws S)
    {G : Spec.CommitGraph Author Commit} {domain : Domain}
    {proofs : List S.Proof} {history : List Commit} {inFork : Commit → Bool}
    (hgraph : Spec.AuthenticatesGraph S G domain proofs history) :
    ∀ p' ∈ S.forkProofs proofs inFork,
      ∃ p ∈ proofs, ∃ a cs,
        S.slice p inFork true = some p' ∧
        S.Authenticates domain p a cs ∧
        S.Authenticates domain p' a (cs.filter inFork) := by
  intro p' hp'
  dsimp [Spec.Scheme.forkProofs] at hp'
  rw [List.mem_filterMap] at hp'
  rcases hp' with ⟨p, hp_in, hslice_p⟩
  rcases hgraph.all_valid p hp_in with ⟨a, cs, hauth_p⟩
  by_cases hnil : cs.filter inFork = []
  · rw [hlaws.slice_empty domain p a cs inFork true hauth_p hnil] at hslice_p
    cases hslice_p
  · rcases hlaws.slice_complete domain p a cs inFork true hauth_p hnil (Or.inl rfl) with
      ⟨sliced, hs_eq, hauth_s⟩
    rw [hslice_p] at hs_eq
    injection hs_eq with heq
    subst heq
    exact ⟨p, hp_in, a, cs, hslice_p, hauth_p, hauth_s⟩

/-- Any scheme satisfying the four fork laws satisfies `Spec.ForkAuthenticated`. -/
theorem forkAuthenticated_of_forkLaws
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    (hlaws : ForkLaws S) :
    Spec.ForkAuthenticated S := by
  intro G domain proofs history inFork _ hgraph
  dsimp only
  let forked := S.forkProofs proofs inFork
  have hmem_forked := mem_forkProofs hlaws (inFork := inFork) hgraph
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p' hp'
    rcases hmem_forked p' hp' with ⟨_, _, a, cs, _, _, hauth_p'⟩
    exact ⟨a, cs.filter inFork, hauth_p'⟩
  · intro c hc_filt
    rw [List.mem_filter] at hc_filt
    rcases hc_filt with ⟨hc_hist, hc_fork⟩
    rcases hgraph.covers_all c hc_hist with ⟨p, hp_in, cs, hauth_p, hc_cs⟩
    have hne : cs.filter inFork ≠ [] := by
      intro hnil
      have hm : c ∈ cs.filter inFork := List.mem_filter.mpr ⟨hc_cs, hc_fork⟩
      rw [hnil] at hm; cases hm
    rcases hlaws.slice_complete domain p (G.authorOf c) cs inFork true hauth_p hne (Or.inl rfl) with
      ⟨p', hs_p', hauth_p'⟩
    have hp'_in : p' ∈ forked := by
      dsimp [forked, Spec.Scheme.forkProofs]
      exact List.mem_filterMap.mpr ⟨p, hp_in, hs_p'⟩
    exact ⟨p', hp'_in, cs.filter inFork, hauth_p', List.mem_filter.mpr ⟨hc_cs, hc_fork⟩⟩
  · intro p' hp' a' cs' hauth_p' c hc_cs'
    rcases hmem_forked p' hp' with ⟨p, hp_in, a, cs, _, hauth_p, hauth_f⟩
    dsimp [Spec.Scheme.Authenticates] at hauth_p' hauth_f
    rw [hauth_f] at hauth_p'
    injection hauth_p' with hpair
    have hcs_eq := (Prod.mk.inj hpair).2.symm
    subst hcs_eq
    rw [List.mem_filter] at hc_cs'
    exact List.mem_filter.mpr ⟨hgraph.within_hist p hp_in a cs hauth_p c hc_cs'.1, hc_cs'.2⟩
  · intro p' hp'
    rcases hmem_forked p' hp' with ⟨p, _, _, _, hslice_p, _, _⟩
    exact hlaws.slice_redact_marks_redacted p inFork p' hslice_p
  · intro p₁ hp₁ p₂
    rcases hmem_forked p₁ hp₁ with ⟨p, _, _, _, hslice_p, _, _⟩
    exact hlaws.redacted_cannot_reunite p₁ p₂
      (Or.inl (hlaws.slice_redact_marks_redacted p inFork p₁ hslice_p))

/-- **Generic Commit-Graph Fork Theorem (authenticity):**
    *Any* scheme `S` satisfying `Spec.SatisfiesAuthSpec S signedLog` satisfies
    `Spec.ForkAuthenticated S`. -/
theorem satisfiesAuthSpec_implies_forkAuthenticated
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    {signedLog : List (Spec.SignedBatch Domain Author Commit S.Secret)}
    (hspec : Spec.SatisfiesAuthSpec S signedLog) :
    Spec.ForkAuthenticated S :=
  forkAuthenticated_of_forkLaws hspec.toForkLaws

/-- **Generic Commit-Graph Fork Theorem:**
    *Any* scheme `S` satisfying `Spec.SatisfiesSpec S signedLog` satisfies
    `Spec.ForkRedactionSafe S signedLog`. -/
theorem satisfiesSpec_implies_forkRedactionSafe
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    {signedLog : List (Spec.SignedBatch Domain Author Commit S.Secret)}
    (hspec : Spec.SatisfiesSpec S signedLog) :
    Spec.ForkRedactionSafe S signedLog := by
  refine ⟨satisfiesAuthSpec_implies_forkAuthenticated hspec.toSatisfiesAuthSpec, ?_⟩
  intro G domain proofs history inFork _ hgraph p' hp'
  rcases mem_forkProofs hspec.toSatisfiesAuthSpec.toForkLaws hgraph p' hp' with
    ⟨_, _, a, cs, hslice_p, _, hauth_p'⟩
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

/-- `Spec.ForkRedactionSafe` (`ForkAuthenticated` plus the secrecy conjunct) is equivalent to the
    single statement below, which has all four conjuncts under one quantifier. -/
theorem forkRedactionSafe_iff
    {Domain Author SigningKey Commit : Type}
    (S : Spec.Scheme Domain Author SigningKey Commit)
    (signedLog : List (Spec.SignedBatch Domain Author Commit S.Secret)) :
    Spec.ForkRedactionSafe S signedLog ↔
    ∀ (G : Spec.CommitGraph Author Commit) (domain : Domain)
      (proofs : List S.Proof) (history : List Commit) (inFork : Commit → Bool),
      G.IsFork inFork →
      Spec.AuthenticatesGraph S G domain proofs history →
      let forked := S.forkProofs proofs inFork
      Spec.AuthenticatesGraph S G domain forked (history.filter inFork) ∧
      (∀ p ∈ forked, S.isRedacted p = true) ∧
      (∀ p₁ ∈ forked, ∀ p₂, S.reunite p₁ p₂ = none) ∧
      (∀ p ∈ forked, ∃ batch ∈ signedLog,
        batch.domain = domain ∧
        ∀ c secret, (c, secret) ∈ batch.entries → inFork c = false →
          ¬ S.CanDerive (S.exposedSecrets p) secret) := by
  constructor
  · rintro ⟨hauth, hsec⟩ G domain proofs history inFork hfork hgraph
    rcases hauth G domain proofs history inFork hfork hgraph with ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3, hsec G domain proofs history inFork hfork hgraph⟩
  · intro h
    refine ⟨fun G domain proofs history inFork hfork hgraph => ?_,
      fun G domain proofs history inFork hfork hgraph => (h G domain proofs history inFork hfork hgraph).2.2.2⟩
    rcases h G domain proofs history inFork hfork hgraph with ⟨h1, h2, h3, _⟩
    exact ⟨h1, h2, h3⟩

/-- **Twin Peaks Commit-Graph Fork Theorem (authenticity), for any seed type:**
    plain-Merkle-tree Twin Peaks satisfies `Spec.ForkAuthenticated`. No cryptographic assumption
    is needed: the four fork laws hold unconditionally (§4.1). -/
theorem twinPeaks_forkAuthenticated {Domain Commit Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig] [DecidableEq Seed]
    (ops : CryptoOps Domain Commit Hash Seed SeqId PubKey PrivKey Sig) :
    Spec.ForkAuthenticated (twinPeaksScheme ops) :=
  forkAuthenticated_of_forkLaws
    ⟨twinPeaks_slice_empty ops, twinPeaks_slice_complete ops,
      twinPeaks_slice_redact_marks_redacted ops, twinPeaks_redacted_cannot_reunite ops⟩

/-- **Twin Peaks Commit-Graph Fork & Redaction Theorem, for symbolic seeds:**
    plain-Merkle-tree Twin Peaks satisfies `Spec.ForkRedactionSafe`. -/
theorem twinPeaks_forkRedactionSafe {Domain Commit Hash SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Hash] [DecidableEq Sig]
    (ops : CryptoOps Domain Commit Hash (SymSeed SeqId) SeqId PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (hggmL : ops.ggmLeft = SymSeed.left)
    (hggmR : ops.ggmRight = SymSeed.right)
    (signedTrees : List (SignedTree Domain Commit Hash (SymSeed SeqId) SeqId PubKey))
    (hsound : SoundCrypto ops signedTrees)
    (hsym : SymbolicSeeds ops signedTrees) :
    Spec.ForkRedactionSafe (twinPeaksScheme ops) (signedTrees.map signedTreeToBatch) :=
  satisfiesSpec_implies_forkRedactionSafe
    (twinPeaks_satisfies_spec ops hlawful hggmL hggmR signedTrees hsound hsym)

end TwinPeaks.Impl
