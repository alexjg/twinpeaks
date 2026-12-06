/-
  Writer sequences, Adoption invariants (`S1`–`S3`, §3.1, §6.2), causal fork prefix &
  fragment convexity theorems (§3.1, §8.3), plain-Merkle-tree single-signature `Writer` (§6),
  single-signature `TrackerState` with non-blocking §7.2 fallback and exact single-proof
  compaction (§7), and keyless arbitrary-split reunification (§8.2).
-/
import TwinPeaks.Impl.Slicing

namespace TwinPeaks

/-- Strict, transitive, irreflexive causal ancestor relation (§1). -/
structure CausalOrder {Digest : Type} (anc : Digest → Digest → Prop) : Prop where
  irrefl : ∀ d, ¬ anc d d
  trans  : ∀ a b c, anc a b → anc b c → anc a c

/-- Downward-closed (ancestor-closed) commit set (§3.1, §8.3). -/
def AncestorClosed {Digest : Type} (anc : Digest → Digest → Prop) (D : Digest → Prop) : Prop :=
  ∀ x y, D y → anc x y → D x

/-- Pairwise distinct list elements (`Nodup`). -/
inductive DistinctList {α : Type} : List α → Prop where
  | nil  : DistinctList []
  | cons : {x : α} → {xs : List α} → x ∉ xs → DistinctList xs → DistinctList (x :: xs)

theorem DistinctList.append {α : Type} {xs ys : List α}
    (hx : DistinctList xs) (hy : DistinctList ys)
    (hdisj : ∀ a ∈ xs, a ∉ ys) : DistinctList (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | @cons x rest hnot _ ih =>
    simp only [List.cons_append]
    refine DistinctList.cons ?_ (ih fun a ha => hdisj a (List.mem_cons_of_mem _ ha))
    intro hmem
    rw [List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact hnot h1
    · exact hdisj x (List.mem_cons_self ..) h2

/-- One leaf in a writer's signing sequence (`isOwn = true` for own commits,
    `isOwn = false` for adopted earlier same-author commits, §3.1). -/
structure LeafEntry (Digest : Type) where
  isOwn  : Bool
  digest : Digest
  deriving DecidableEq, Repr

/-- Sequence invariants `S1`–`S3` maintained by every honest writer (§3.1). -/
structure ValidSequence {Digest PubKey : Type}
    (authorOf : Digest → PubKey)
    (anc : Digest → Digest → Prop)
    (author : PubKey)
    (seq : List (LeafEntry Digest)) : Prop where
  s1_auth   : ∀ e ∈ seq, authorOf e.digest = author
  s2_causal : ∀ (i j : Nat) (hi : i < seq.length) (hj : j < seq.length),
    i < j → (seq[j]).isOwn = true → anc (seq[i]).digest (seq[j]).digest
  s3_nodup  : DistinctList (seq.map LeafEntry.digest)

/-- Appending adopted same-author commits followed by one new own commit `c` (§6.2). -/
def appendWriterStep {Digest : Type}
    (seq : List (LeafEntry Digest)) (adopted : List Digest) (c : Digest) :
    List (LeafEntry Digest) :=
  seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c]

/-! ### Causal Slicing & Fragment Convexity Theorems (§3.1, §8.3) -/

theorem s2_anc_closed_prefix {Digest PubKey : Type}
    {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
    {author : PubKey} {seq : List (LeafEntry Digest)}
    (hv : ValidSequence authorOf anc author seq)
    {D : Digest → Prop} (hD : AncestorClosed anc D)
    (i j : Nat) (hi : i < seq.length) (hj : j < seq.length)
    (hle : i ≤ j) (hown_j : (seq[j]).isOwn = true) (hDj : D (seq[j]).digest) :
    D (seq[i]).digest := by
  by_cases heq : i = j
  · subst heq; exact hDj
  · have hlt : i < j := by omega
    exact hD (seq[i]).digest (seq[j]).digest hDj (hv.s2_causal i j hi hj hlt hown_j)

theorem s2_fragment_own_leaves_convex {Digest PubKey : Type}
    {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
    {author : PubKey} {seq : List (LeafEntry Digest)}
    (hv : ValidSequence authorOf anc author seq)
    {D₁ D₂ : Digest → Prop}
    (hD₁ : AncestorClosed anc D₁) (hD₂ : AncestorClosed anc D₂)
    (i k j : Nat)
    (hi : i < seq.length) (hk : k < seq.length) (hj : j < seq.length)
    (hik : i < k) (hkj : k < j)
    (_hown_i : (seq[i]).isOwn = true)
    (hown_k : (seq[k]).isOwn = true)
    (hown_j : (seq[j]).isOwn = true)
    (hFi : D₂ (seq[i]).digest ∧ ¬ D₁ (seq[i]).digest)
    (hFj : D₂ (seq[j]).digest ∧ ¬ D₁ (seq[j]).digest) :
    D₂ (seq[k]).digest ∧ ¬ D₁ (seq[k]).digest := by
  refine ⟨?_, ?_⟩
  · exact hD₂ (seq[k]).digest (seq[j]).digest hFj.1 (hv.s2_causal k j hk hj hkj hown_j)
  · intro hD1_k
    exact hFi.2 (hD₁ (seq[i]).digest (seq[k]).digest hD1_k (hv.s2_causal i k hi hk hik hown_k))

theorem appendWriterStep_preserves_valid {Digest PubKey : Type}
    {authorOf : Digest → PubKey} {anc : Digest → Digest → Prop}
    (hcausal : CausalOrder anc)
    {author : PubKey} {seq : List (LeafEntry Digest)}
    (hv : ValidSequence authorOf anc author seq)
    (adopted : List Digest) (c : Digest)
    (hc_auth : authorOf c = author)
    (hprev_anc : ∀ e ∈ seq, anc e.digest c)
    (had_auth : ∀ x ∈ adopted, authorOf x = author)
    (had_anc : ∀ x ∈ adopted, anc x c)
    (had_fresh : ∀ x ∈ adopted, x ∉ seq.map LeafEntry.digest)
    (had_nodup : DistinctList adopted) :
    ValidSequence authorOf anc author (appendWriterStep seq adopted c) := by
  have hc_not_seq : c ∉ seq.map LeafEntry.digest := by
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e, he, heq⟩
    have hanc := hprev_anc e he
    rw [heq] at hanc
    exact hcausal.irrefl c hanc
  have hc_not_ad : c ∉ adopted := fun hmem => hcausal.irrefl c (had_anc c hmem)
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    dsimp [appendWriterStep] at he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with (he_seq | ⟨x, hx, rfl⟩) | rfl
    · exact hv.s1_auth e he_seq
    · exact had_auth x hx
    · exact hc_auth
  · intro i j hi hj hij hown_j
    dsimp [appendWriterStep] at hi hj hown_j ⊢
    let n := seq.length
    let m := adopted.length
    have hlen : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c]).length =
        n + m + 1 := by simp [n, m, Nat.add_assoc]
    by_cases hj_last : j = n + m
    · have hej : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[j] =
          LeafEntry.mk true c := by
        subst hj_last
        rw [List.getElem_append_right (by simp only [List.length_append, List.length_map]; exact Nat.le_refl _)]
        simp
      rw [hej]
      by_cases hi_seq : i < n
      · have hei : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[i] =
            seq[i] := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left hi_seq]
        rw [hei]
        exact hprev_anc seq[i] (List.getElem_mem hi_seq)
      · have hi_ad : i - n < m := by omega
        have hei : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[i] =
            LeafEntry.mk false (adopted[i - n]'hi_ad) := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by omega)]
          simp [n]
        rw [hei]
        exact had_anc (adopted[i - n]'hi_ad) (List.getElem_mem hi_ad)
    · by_cases hj_seq : j < n
      · have hi_seq : i < n := by omega
        have hej : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[j] =
            seq[j] := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left hj_seq]
        have hei : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[i] =
            seq[i] := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_left hi_seq]
        rw [hej] at hown_j ⊢
        rw [hei]
        exact hv.s2_causal i j hi_seq hj_seq hij hown_j
      · have hj_ad : j - n < m := by omega
        have hej : (seq ++ adopted.map (LeafEntry.mk false) ++ [LeafEntry.mk true c])[j] =
            LeafEntry.mk false (adopted[j - n]'hj_ad) := by
          rw [List.getElem_append_left (by simp; omega)]
          rw [List.getElem_append_right (by omega)]
          simp [n]
        rw [hej] at hown_j; cases hown_j
  · dsimp [appendWriterStep]
    simp only [List.map_append, List.map_map, List.map_singleton]
    have hmap_ad : adopted.map (LeafEntry.digest ∘ LeafEntry.mk false) = adopted := by
      induction adopted with
      | nil => rfl
      | cons hd tl ih => simp [List.map_cons, Function.comp_def, ih]
    rw [hmap_ad]
    refine DistinctList.append (DistinctList.append hv.s3_nodup had_nodup ?_)
        (DistinctList.cons (by simp) DistinctList.nil) ?_
    · intro a ha hmem; exact had_fresh a hmem ha
    · intro a ha hmem
      simp only [List.mem_singleton] at hmem; subst hmem
      rw [List.mem_append] at ha
      rcases ha with h1 | h2
      · exact hc_not_seq h1
      · exact hc_not_ad h2

/-! ### Plain Merkle Tree Single-Signature `Writer` (§6) -/

/-- Ephemeral in-memory writer state for one author sequence (§6.1). -/
structure WriterState (Digest Seed : Type) where
  commits  : List Digest
  rootSeed : Seed
  deriving Repr

/-- Leaf generator for a writer sequence with commits `cs` and `rootSeed`. -/
def seqLeafFn {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (cs : List Digest) (fallback : Digest) (rootSeed : Seed) : Nat → Digest × Seed :=
  fun i => (cs.getD i fallback, deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq rootSeed) 64 0 rootSeed 0 i)

/-- Single-signature writer step: append `adopted` (optional) followed by own commit `c`,
    sign `M(domain, root, seqId, H)` **once**, and emit a canonical loose `PeakProof` (§6.2). -/
def writerSignStep {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (sk : PrivKey)
    (w : WriterState Digest Seed) (adopted : List Digest) (c : Digest) :
    WriterState Digest Seed × PeakProof PubKey SeqId Seed Hash Digest Sig × List Seed :=
  let nextCommits := w.commits ++ adopted ++ [c]
  let n := nextCommits.length
  let k := n - 1
  let h := treeHeight n
  let seqId := ops.hashSeq w.rootSeed
  let leafFn := seqLeafFn ops nextCommits c w.rootSeed
  -- Per-signature padding pad, derived from the root seed (never from the GGM tree) (§3.3).
  let pad := ops.hashPad w.rootSeed n
  let root := padTreeHash ops seqId pad n (buildSequenceTree leafFn h)
  let sig := ops.sign sk (ops.hashSign domain root seqId h)
  let leftHashes := (peaks k).map (fun b =>
    treeHash (hashTreeLeaf ops seqId) ops.hashNode (buildTree leafFn b.h b.p))
  let sb := stepBlock n
  let stepSeed := deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 w.rootSeed sb.h sb.p
  let newBlocks := (peaks n).filter (fun b => decide (w.commits.length < b.endExcl))
  let extraSeeds := (newBlocks.dropLast).map (fun b =>
    deriveSubseed ops.ggmLeft ops.ggmRight seqId 64 0 w.rootSeed b.h b.p)
  let proof := mkLooseTreeProof (ops.pubOf sk) seqId k stepSeed pad leftHashes c sig
  (⟨nextCommits, w.rootSeed⟩, proof, extraSeeds)

/-- **§6.2 Writer Step Completeness:**
    Every proof emitted by `writerSignStep` (for `n ≤ 2^63`) passes `verifyProofDetail`! -/
theorem writerSignStep_verifies
    {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (hlaw : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey)
    (w : WriterState Digest Seed) (adopted : List Digest) (c : Digest)
    (hmax : (w.commits ++ adopted ++ [c]).length ≤ 2 ^ 63) :
    let res := writerSignStep ops domain sk w adopted c
    let nextCommits := w.commits ++ adopted ++ [c]
    let n := nextCommits.length
    let h := treeHeight n
    let leafFn := seqLeafFn ops nextCommits c w.rootSeed
    let root := padTreeHash ops (ops.hashSeq w.rootSeed) (ops.hashPad w.rootSeed n) n (buildSequenceTree leafFn h)
    res.1.commits = nextCommits ∧
    verifyProofDetail ops domain res.2.1 id =
      some (root, [(n - 1, c, deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq w.rootSeed) 64 0 w.rootSeed 0 (n - 1))]) := by
  intro res nextCommits n h leafFn root
  refine ⟨rfl, ?_⟩
  have hn_eq : n = (w.commits ++ adopted).length + 1 := by simp [n, nextCommits]
  have hn1 : 1 ≤ n := by omega
  have hk_eq : n - 1 = (w.commits ++ adopted).length := by omega
  have hmax_k : (n - 1) + 1 ≤ 2 ^ 63 := by dsimp [n, nextCommits] at hmax ⊢; omega
  have hleaf_k : leafFn (n - 1) = (c, deriveSubseed ops.ggmLeft ops.ggmRight (ops.hashSeq w.rootSeed) 64 0 w.rootSeed 0 (n - 1)) := by
    dsimp [leafFn, seqLeafFn, nextCommits]
    have hget : (w.commits ++ adopted ++ [c]).getD (n - 1) c = c := by
      rw [List.getD_eq_getElem?_getD, hk_eq]
      have hidx : (w.commits ++ adopted).length < (w.commits ++ adopted ++ [c]).length := by simp
      rw [List.getElem?_eq_getElem hidx, List.getElem_append_right (Nat.le_refl _)]
      simp
    rw [hget]
  have hv := looseTree_verifies ops hlaw domain sk w.rootSeed leafFn (n - 1) hmax_k (by rw [hleaf_k])
  have hn_back : n - 1 + 1 = n := by omega
  dsimp only [res, writerSignStep]
  rw [hleaf_k] at hv
  dsimp only at hv
  revert hv
  rw [hn_back]
  intro hv
  exact hv

/-! ### Single-Signature `TrackerState` & Keyless Reunification (§7, §8.2) -/

/-- One frontier block `(peak, root, seed)` in `TrackerState` (no per-block signature!). -/
structure FrontierEntry (Hash Seed : Type) where
  peak : Peak
  root : Hash
  seed : Seed
  deriving DecidableEq, Repr

/-- Active receiver tracker state for `(domain, author)` (§7). -/
structure TrackerState (Digest Hash Seed SeqId Sig : Type) where
  seqId    : Option SeqId
  leaves   : List Digest
  frontier : List (FrontierEntry Hash Seed)
  latest   : Option (Nat × Nat × Option Seed × Hash × Sig)
  deriving Repr

/-- Update `frontier` by merging stored entries inside `mBlk` (checking GGM seed consistency!)
    and folding the new leaf `(k, d)` into `mBlk`, then checking the folded tree root (with the
    unwritten tail blinded by `pad`) equals `ownRoot`. -/
def tryAdvanceFrontier {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq Hash] [DecidableEq Seed]
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (frontier : List (FrontierEntry Hash Seed))
    (k : Nat) (d : Digest) (sStep : Seed)
    (height unwritten : Nat) (pad : Option Seed) (ownRoot : Hash) :
    Option (List (FrontierEntry Hash Seed)) :=
  let n := k + 1
  let sb := stepBlock n
  let kept := frontier.filter (fun e => decide (e.peak.endExcl ≤ sb.p))
  let merged := frontier.filter (fun e => decide (sb.p ≤ e.peak.p))
  -- Check seed consistency on every merged frontier entry!
  let seedsOk := merged.all (fun e =>
    decide (e.peak.h ≤ sb.h ∧ sb.p ≤ e.peak.p ∧ e.peak.endExcl ≤ sb.endExcl ∧
      e.seed = deriveSubseed ops.ggmLeft ops.ggmRight sid sb.h sb.p sStep e.peak.h e.peak.p))
  if !seedsOk then none
  else
    let saltK := deriveSubseed ops.ggmLeft ops.ggmRight sid sb.h sb.p sStep 0 k
    let mergedBlocks := merged.map (fun e => (e.peak.h, e.root)) ++ [(0, ops.hashLeaf d saltK sid)]
    match feedBlocks ops.hashNode [] mergedBlocks with
    | [(topH, sbRoot)] =>
      if topH != sb.h then none
      else
        let nextFrontier := kept ++ [⟨sb, sbRoot, sStep⟩]
        let treeBlocks := nextFrontier.map (fun e => (e.peak.h, e.root)) ++
          (unwrittenBlocks ops pad n unwritten).map (fun bh => (bh.1.h, bh.2))
        match feedBlocks ops.hashNode [] treeBlocks with
        | [(rH, rRoot)] =>
          if rH == height && rRoot == ownRoot then some nextFrontier else none
        | _ => none
    | _ => none

/-- Non-blocking §7.1 / §7.2 single-commit ingestion into `TrackerState`. -/
def ingestProof {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq Hash] [DecidableEq Seed] [DecidableEq SeqId] [DecidableEq PubKey]
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey)
    (tr : TrackerState Digest Hash Seed SeqId Sig)
    (proof : PeakProof PubKey SeqId Seed Hash Digest Sig) :
    Sum (TrackerState Digest Hash Seed SeqId Sig) (PeakProof PubKey SeqId Seed Hash Digest Sig) :=
  let fallback : PeakProof PubKey SeqId Seed Hash Digest Sig :=
    match proof.seedMode with
    | .looseStep => convertLooseToFallback ops.ggmLeft ops.ggmRight proof
    | .revealed  => proof
    | .prefix    =>
      match sliceProof ops proof id (fun _ => true) true with
      | some (p, _) => p
      | none        => { proof with seedMode := .revealed }
  if proof.author != author then Sum.inr fallback
  else
    match verifyProofDetail ops domain proof id with
    | some (root, [(k, d, _)]) =>
      let seqOk := match tr.seqId with | none => true | some sid => sid == proof.seqId
      if proof.seedMode == .looseStep && seqOk && k == tr.leaves.length then
        match proof.seeds with
        | [sStep] =>
          match tryAdvanceFrontier ops proof.seqId tr.frontier k d sStep proof.height proof.unwritten proof.pad root with
          | some nextFrontier =>
            let nextLeaves := tr.leaves ++ [d]
            let fullP := mkFullTreeProof author proof.seqId nextLeaves.length
              (nextFrontier.map (·.seed)) proof.pad nextLeaves proof.signature
            if verifyProof ops domain fullP id then
              Sum.inl {
                seqId    := some proof.seqId
                leaves   := nextLeaves
                frontier := nextFrontier
                latest   := some (proof.height, proof.unwritten, proof.pad, root, proof.signature)
              }
            else Sum.inr fallback
          | none => Sum.inr fallback
        | _ => Sum.inr fallback
      else Sum.inr fallback
    | _ => Sum.inr fallback

/-- Emit a **single** zero-hash `SeedMode.prefix` proof covering all `tr.leaves` (or `[]` if empty) (§8.2). -/
def compactTracker {Digest Hash Seed SeqId PubKey Sig : Type}
    (author : PubKey) (tr : TrackerState Digest Hash Seed SeqId Sig) :
    List (PeakProof PubKey SeqId Seed Hash Digest Sig) :=
  match tr.seqId, tr.latest with
  | some sid, some (_, _, pad, _, sig) =>
    if tr.leaves.isEmpty then []
    else
      [mkFullTreeProof author sid tr.leaves.length (tr.frontier.map (·.seed)) pad tr.leaves sig]
  | _, _ => []

/-- Keyless §8.2 reunification of two `SeedMode.prefix` boundary slices of the same signed tree
    `(author, seqId, height, unwritten, pad, seeds, signature)` back into a single 0-hash proof! -/
def reuniteSlices {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    [DecidableEq PubKey] [DecidableEq SeqId] [DecidableEq Seed] [DecidableEq Sig]
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (p₁ p₂ : PeakProof PubKey SeqId Seed Hash Digest Sig) :
    Option (PeakProof PubKey SeqId Seed Hash Digest Sig) :=
  if p₁.seedMode != .prefix || p₂.seedMode != .prefix then none
  else if p₁.author != p₂.author || p₁.seqId != p₂.seqId ||
          p₁.height != p₂.height || p₁.unwritten != p₂.unwritten || p₁.pad != p₂.pad ||
          p₁.seeds != p₂.seeds || p₁.signature != p₂.signature then none
  else
    let n := 2 ^ p₁.height - p₁.unwritten
    if n == 0 || p₁.height >= 64 || p₁.unwritten >= 2 ^ p₁.height then none
    else
      -- Extract `(idx, digest)` pairs from both slices via `parseRuns` (no signing key needed!).
      let wc := some ((peaks n).zip p₁.seeds)
      match parseRuns ops p₁.seqId id wc 0 (expandRuns p₁.firstHidden p₁.runLengths) [] p₁.hashes p₁.entries,
            parseRuns ops p₂.seqId id wc 0 (expandRuns p₂.firstHidden p₂.runLengths) [] p₂.hashes p₂.entries with
      | some r₁, some r₂ =>
        let combined := r₁.revealed ++ r₂.revealed
        let lookup (i : Nat) : Option Digest :=
          (combined.find? (fun t => t.1 == i)).map (fun t => t.2.1)
        match mapOption lookup (List.range n) with
        | some fullEntries =>
          some {
            author      := p₁.author
            seqId       := p₁.seqId
            height      := p₁.height
            unwritten   := p₁.unwritten
            pad         := p₁.pad
            firstHidden := false
            runLengths  := [n]
            seedMode    := .prefix
            seeds       := p₁.seeds
            hashes      := []
            entries     := fullEntries
            signature   := p₁.signature
          }
        | none => none
      | _, _ => none

end TwinPeaks
