/-
  =============================================================================
  Twin Peaks — Refinement Proof (`Impl` satisfies `Spec`)
  =============================================================================

  This module connects the single-root construction (`TwinPeaks/Impl/*`) to the
  proof-free specification (`TwinPeaks/Spec.lean`):

    1. **Commit-Graph Geometry** (`forkCutsChainCleanly_holds`).
    2. **Writer and Tracker**: one log per author and domain. A writer session
       salts the positions it signs from a fresh GGM root (`leafSalt`); a
       tracker holds the log and the latest signature, with the invariant that
       its compact proof verifies. A session resumes from any tracker.
    3. **Main Refinement Theorems**:
       • `twinPeaksScheme : Spec.Scheme Domain PubKey PrivKey Commit`
       • `twinPeaks_satisfies_spec : Spec.SatisfiesSpec (twinPeaksScheme ops) ...`
       • `satisfiesSpec_implies_forkRedactionSafe` & `twinPeaks_forkRedactionSafe`
-/
import TwinPeaks.Spec
import TwinPeaks.Impl.Confidential
import TwinPeaks.Impl.Reunite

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



/-! ## 2. Writer and Tracker -/

instance : Inhabited SymSeed := ⟨.root 0⟩

/-- Leaf `i` of a log held as a list of `(commit, salt)` pairs. -/
def leafOf {Commit : Type} [Inhabited Commit] (leaves : List (Commit × SymSeed)) (i : Nat) :
    Commit × SymSeed :=
  leaves.getD i default

/-- The compact proof of a whole log: every peak opened leaf by leaf, every
    leaf revealed, no hashes. -/
def compactProof {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig)
    (author : PubKey) (leaves : List (Commit × SymSeed)) (sig : Sig) :
    LogProof PubKey SymSeed Hash Commit Sig :=
  unitLogProof ops author (leafOf leaves) leaves.length (fun _ => true) false sig

/-- A writer session: the log it extends and its session id, which roots the
    GGM tree salting every position the session signs. -/
structure LogWriter (Commit : Type) where
  leaves  : List (Commit × SymSeed)
  session : Nat

/-- Sign one commit: salt it from the session root at the next position, sign
    the new log, and prove the commit alone. -/
def writerSign {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig)
    (domain : Domain) (sk : PrivKey) (w : LogWriter Commit) (c : Commit) :
    LogWriter Commit × LogProof PubKey SymSeed Hash Commit Sig :=
  let n := w.leaves.length
  let leaves' := w.leaves ++ [(c, leafSalt w.session n)]
  let root := (logRoot ops (leafOf leaves') (n + 1)).getD (ops.hashLeaf c (leafSalt w.session n))
  let sig := ops.sign sk (ops.hashSign domain root (n + 1))
  (⟨leaves', w.session⟩,
    unitLogProof ops (ops.pubOf sk) (leafOf leaves') (n + 1) (fun i => i == n) false sig)

/-- A receiver's view of one author's log: its leaves and latest signature,
    with the invariant that the compact proof verifies. -/
structure LogTracker {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig)
    (domain : Domain) (author : PubKey) where
  leaves : List (Commit × SymSeed)
  sig    : Option Sig
  valid  : match sig with
    | none => leaves = []
    | some s => (verifyLogDetail ops domain (compactProof ops author leaves s) id).isSome = true

/-- Fold in a verified single-commit proof when the extended log's compact
    proof verifies under its signature; otherwise return it, marked redacted. -/
def trackerIngest {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig)
    {domain : Domain} {author : PubKey} (t : LogTracker ops domain author)
    (p : LogProof PubKey SymSeed Hash Commit Sig) :
    Spec.IngestResult (LogTracker ops domain author) (LogProof PubKey SymSeed Hash Commit Sig) :=
  match verifyLogDetail ops domain p id with
  | some (_, [(_, c, salt)]) =>
    if hok : (verifyLogDetail ops domain
        (compactProof ops author (t.leaves ++ [(c, salt)]) p.signature) id).isSome = true then
      .compacted ⟨t.leaves ++ [(c, salt)], some p.signature, hok⟩
    else .standalone { p with redacted := true }
  | _ => .standalone { p with redacted := true }

/-- An honest signature, as the batch of commits it covers. -/
def signedLogToBatch {Domain Commit PubKey : Type} (sl : SignedLog Domain Commit SymSeed PubKey) :
    Spec.SignedBatch Domain PubKey Commit SymSeed :=
  ⟨sl.domain, sl.author, (span 0 sl.n).map sl.leaf⟩

/-! ## 3. The Scheme -/

def twinPeaksScheme {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig) :
    Spec.Scheme Domain PubKey PrivKey Commit where
  authorOfKey    := ops.pubOf
  Proof          := LogProof PubKey SymSeed Hash Commit Sig
  verify domain p := (verifyLogDetail ops domain p id).map (fun r => (p.author, r.2.map (fun t => t.2.1)))
  isCompact p    := p.left.isNone && p.openings.all (fun o => o.hashes.isEmpty)
  isRedacted p   := p.redacted
  Tracker        := LogTracker ops
  newTracker _ _ := ⟨[], none, rfl⟩
  trackedCommits t := t.leaves.map Prod.fst
  ingest         := trackerIngest ops
  compact        := fun {_} {author} t => match t.sig with
    | none => []
    | some s => [compactProof ops author t.leaves s]
  SessionSeed    := Nat
  Writer         := LogWriter Commit
  resume t sid   := ⟨t.leaves, sid⟩
  writerCommits w := w.leaves.map Prod.fst
  sign           := writerSign ops
  slice p keep redact := sliceLog ops id keep redact p
  reunite        := reuniteLog ops
  Secret         := SymSeed
  exposedSecrets p := p.openings.flatMap (fun o => o.seeds)
  CanDerive      := DerivableFrom

/-! ## 4. Supporting Lemmas -/

theorem leafOf_append_length {Commit : Type} [Inhabited Commit]
    (l : List (Commit × SymSeed)) (x : Commit × SymSeed) : leafOf (l ++ [x]) l.length = x := by
  simp [leafOf]

theorem span_map_leafOf {Commit : Type} [Inhabited Commit] (l : List (Commit × SymSeed)) :
    (span 0 l.length).map (fun i => (leafOf l i).1) = l.map Prod.fst := by
  apply List.ext_getElem
  · simp [span_length]
  · intro i h₁ h₂
    have hi : i < l.length := by simpa using h₂
    simp [span, leafOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem span_filter_last (n : Nat) : (span 0 (n + 1)).filter (fun i => i == n) = [n] := by
  rw [span_add, List.filter_append]
  have hpre : (span 0 n).filter (fun i => i == n) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    simp only [span, List.mem_map, List.mem_range] at hi
    rcases hi with ⟨j, hj, rfl⟩
    simp; omega
  rw [hpre]
  simp [span]

theorem logRoot_some {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (f : Nat → Digest × Seed) (n : Nat) (hn : 0 < n) : ∃ r, logRoot ops f n = some r := by
  have hne : peaks n ≠ [] := by
    unfold peaks cover
    simp only [Nat.ne_of_gt hn, ↓reduceIte]
    exact List.cons_ne_nil _ _
  unfold logRoot
  cases h : peaks n with
  | nil => exact absurd h hne
  | cons pk pks => exact ⟨_, rfl⟩

/-- What a leaf-by-leaf log proof reveals is fixed by its construction. -/
theorem unitLogProof_revealed {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig) (domain : Domain)
    (author : PubKey) (f : Nat → Digest × Seed) (n : Nat) (reveal : Nat → Bool)
    (red : Bool) (sig : Sig) (root : Hash) (rev : List (Nat × Digest × Seed))
    (hv : verifyLogDetail ops domain (unitLogProof ops author f n reveal red sig) id =
      some (root, rev)) :
    rev = ((span 0 n).filter reveal).map (fun i => (i, (f i).1, (f i).2)) := by
  rcases verifyLogDetail_unpack ops domain _ id root rev hv with
    ⟨_, _, _, _, roots, hops, _, _, _⟩
  simp only [unitLogProof, List.length_map, Nat.sub_self, List.drop_zero] at hops
  have hall := verifyOpenings_unit ops f reveal (peaks n)
  rw [flatMap_filter_map, show peaks n = cover 0 n from rfl,
    validTiling_span (cover_validTiling 0 n)] at hall
  rw [show cover 0 n = peaks n from rfl, hops] at hall
  simp only [Option.some.injEq, Prod.mk.injEq] at hall
  exact hall.2

theorem sublist_span_of_sorted (l : List Nat) (q k : Nat)
    (hpw : l.Pairwise (· < ·)) (hb : ∀ x ∈ l, q ≤ x ∧ x < q + k) : l.Sublist (span q k) := by
  induction k generalizing q l with
  | zero =>
    cases l with
    | nil => exact List.Sublist.slnil
    | cons x _ => have := hb x (List.mem_cons_self ..); omega
  | succ k ih =>
    rw [span_succ]
    cases l with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      rcases List.pairwise_cons.mp hpw with ⟨hx, hxs⟩
      have hxq := hb x (List.mem_cons_self ..)
      by_cases hq : x = q
      · subst hq
        refine List.Sublist.cons_cons _ (ih xs (x + 1) hxs fun y hy => ?_)
        have := hx y hy
        have := hb y (List.mem_cons_of_mem _ hy)
        omega
      · refine List.Sublist.cons _ (ih (x :: xs) (q + 1) hpw fun y hy => ?_)
        rcases List.mem_cons.mp hy with rfl | hy
        · omega
        · have := hx y hy; have := hb y (List.mem_cons_of_mem _ hy); omega

theorem authenticates_iff {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig) (domain : Domain)
    (p : LogProof PubKey SymSeed Hash Commit Sig) (author : PubKey) (commits : List Commit) :
    Spec.Scheme.Authenticates (twinPeaksScheme ops) domain p author commits ↔
      ∃ root rev, verifyLogDetail ops domain p id = some (root, rev) ∧ p.author = author ∧
        rev.map (fun t => t.2.1) = commits := by
  unfold Spec.Scheme.Authenticates
  change (verifyLogDetail ops domain p id).map
    (fun r => (p.author, r.2.map (fun t => t.2.1))) = some (author, commits) ↔ _
  cases verifyLogDetail ops domain p id with
  | none => simp
  | some r =>
    rcases r with ⟨root, rev⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨h₁, h₂⟩; exact ⟨root, rev, ⟨rfl, rfl⟩, h₁, h₂⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, h₁, h₂⟩
      exact ⟨h₁, h₂⟩

theorem verifyLogDetail_redacted {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig) (domain : Domain)
    (p : LogProof PubKey Seed Hash DigestRef Sig) (resolve : DigestRef → Digest) (b : Bool) :
    verifyLogDetail ops domain { p with redacted := b } resolve =
      verifyLogDetail ops domain p resolve := rfl

/-- What one signing step produces: the extended log, an honest signature over
    its root, and a proof that verifies and reveals exactly the new commit. -/
theorem writerSign_spec {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig) (hlawful : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey) (w : LogWriter Commit) (c : Commit)
    (hn : w.leaves.length + 1 < 2 ^ 64) :
    (writerSign ops domain sk w c).1.leaves = w.leaves ++ [(c, leafSalt w.session w.leaves.length)] ∧
      (writerSign ops domain sk w c).2.author = ops.pubOf sk ∧
      ∃ root, logRoot ops (leafOf (w.leaves ++ [(c, leafSalt w.session w.leaves.length)]))
          (w.leaves.length + 1) = some root ∧
        ops.verify (ops.pubOf sk) (ops.hashSign domain root (w.leaves.length + 1))
          (writerSign ops domain sk w c).2.signature = true ∧
        verifyLogDetail ops domain (writerSign ops domain sk w c).2 id =
          some (root, [(w.leaves.length, c, leafSalt w.session w.leaves.length)]) := by
  rcases logRoot_some ops (leafOf (w.leaves ++ [(c, leafSalt w.session w.leaves.length)]))
    (w.leaves.length + 1) (by omega) with ⟨root, hroot⟩
  have hsig : ops.verify (ops.pubOf sk) (ops.hashSign domain root (w.leaves.length + 1))
      (writerSign ops domain sk w c).2.signature = true := by
    simp only [writerSign, unitLogProof, hroot, Option.getD_some]
    exact hlawful.verify_sign sk _
  refine ⟨rfl, rfl, root, hroot, hsig, ?_⟩
  have hv := verifyLog_unit ops domain (ops.pubOf sk) (hlawful.valid_pubOf sk)
    (leafOf (w.leaves ++ [(c, leafSalt w.session w.leaves.length)])) (w.leaves.length + 1) hn
    (fun i => i == w.leaves.length) ⟨w.leaves.length, by omega, by simp⟩ false
    (writerSign ops domain sk w c).2.signature root hroot hsig
  rw [span_filter_last] at hv
  have heq : (writerSign ops domain sk w c).2 = unitLogProof ops (ops.pubOf sk)
      (leafOf (w.leaves ++ [(c, leafSalt w.session w.leaves.length)])) (w.leaves.length + 1)
      (fun i => i == w.leaves.length) false (writerSign ops domain sk w c).2.signature := rfl
  rw [heq]
  simpa [leafOf_append_length] using hv

/-- The compact proof of a non-empty log verifies when its signature is valid
    over the log's honest root, and reveals every leaf in order. -/
theorem compactProof_verifies {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig) (domain : Domain)
    (author : PubKey) (hpub : ops.validPub author = true)
    (leaves : List (Commit × SymSeed)) (hne : 0 < leaves.length) (hn : leaves.length < 2 ^ 64)
    (sig : Sig) (root : Hash) (hroot : logRoot ops (leafOf leaves) leaves.length = some root)
    (hsig : ops.verify author (ops.hashSign domain root leaves.length) sig = true) :
    (verifyLogDetail ops domain (compactProof ops author leaves sig) id).isSome = true := by
  have hv := verifyLog_unit ops domain author hpub (leafOf leaves) leaves.length hn
    (fun _ => true) ⟨0, hne, rfl⟩ false sig root hroot hsig
  simp [compactProof, hv]

/-- Signing then ingesting in order keeps a writer and a tracker on the same log. -/
theorem streamFrom_go_synced {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig) (hlawful : LawfulCrypto ops)
    (domain : Domain) (sk : PrivKey) :
    ∀ (commits : List Commit) (w : (twinPeaksScheme ops).Writer)
      (t : (twinPeaksScheme ops).Tracker domain ((twinPeaksScheme ops).authorOfKey sk)),
      LogWriter.leaves (Commit := Commit) w = LogTracker.leaves t →
      (LogTracker.leaves t).length + commits.length < 2 ^ 64 →
      ∃ t', Spec.Scheme.streamFrom.go (twinPeaksScheme ops) domain sk w t commits = some t' ∧
        (twinPeaksScheme ops).trackedCommits t' =
          (twinPeaksScheme ops).trackedCommits t ++ commits := by
  intro commits
  induction commits with
  | nil => intro w t _ _; exact ⟨t, rfl, by simp⟩
  | cons c cs ih =>
    intro w t hsync hlen
    have hlen' : (LogWriter.leaves (Commit := Commit) w).length + 1 < 2 ^ 64 := by
      rw [hsync]; simp only [List.length_cons] at hlen; omega
    rcases writerSign_spec ops hlawful domain sk w c hlen' with
      ⟨hleaves, hauth, root, hroot, hsig, hv⟩
    have hok : (verifyLogDetail ops domain (compactProof ops (ops.pubOf sk)
        (LogTracker.leaves t ++ [(c, leafSalt (LogWriter.session w)
          (LogWriter.leaves (Commit := Commit) w).length)])
        (writerSign ops domain sk w c).2.signature) id).isSome = true := by
      rw [← hsync]
      refine compactProof_verifies ops domain (ops.pubOf sk) (hlawful.valid_pubOf sk) _
        (by simp) (by simpa using hlen') _ root (by simpa using hroot) (by simpa using hsig)
    let t₁ : (twinPeaksScheme ops).Tracker domain ((twinPeaksScheme ops).authorOfKey sk) :=
      ⟨LogTracker.leaves t ++ [(c, leafSalt (LogWriter.session w)
          (LogWriter.leaves (Commit := Commit) w).length)],
        some (writerSign ops domain sk w c).2.signature, hok⟩
    have hing : (twinPeaksScheme ops).ingest t (writerSign ops domain sk w c).2 =
        .compacted t₁ := by
      change trackerIngest ops t (writerSign ops domain sk w c).2 = _
      unfold trackerIngest
      simp only [hv]
      split
      · rfl
      · next hno => exact absurd hok hno
    rcases ih (writerSign ops domain sk w c).1 t₁
      (by
        show LogWriter.leaves (writerSign ops domain sk w c).1 = LogTracker.leaves t ++ _
        rw [hleaves, hsync])
      (by
        show (LogTracker.leaves t ++ _).length + cs.length < 2 ^ 64
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega) with
      ⟨t', hgo, ht'⟩
    refine ⟨t', ?_, ?_⟩
    · have hsign : (twinPeaksScheme ops).sign domain sk w c = writerSign ops domain sk w c := rfl
      simp only [Spec.Scheme.streamFrom.go, hsign, hing]
      exact hgo
    · rw [ht']
      show List.map Prod.fst (LogTracker.leaves t ++ _) ++ cs =
        List.map Prod.fst (LogTracker.leaves t) ++ c :: cs
      simp

/-! ## 5. Refinement -/

theorem twinPeaks_satisfies_spec {Domain Commit Hash PubKey PrivKey Sig : Type} [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (hggmL : ops.ggmLeft = SymSeed.left) (hggmR : ops.ggmRight = SymSeed.right)
    (pool : List (SignedLog Domain Commit SymSeed PubKey))
    (hsound : SoundCrypto ops pool) (hhonest : HonestSalts pool) :
    Spec.SatisfiesSpec (twinPeaksScheme ops) (pool.map (@signedLogToBatch Domain Commit PubKey)) where
  unforgeable := by
    intro domain p author commits h
    rcases (authenticates_iff ops domain p author commits).mp h with ⟨root, rev, hv, rfl, rfl⟩
    rcases verifyLogDetail_unpack ops domain p id root rev hv with
      ⟨_, _, _, _, _, _, _, _, hne⟩
    rcases verifyLog_sound ops pool hsound domain p id root rev hv with
      ⟨sl, hsl, hdom, hauth, hn, hrev⟩
    rcases verifyLog_ordered ops domain p id root rev hv with ⟨hpw, hbd⟩
    refine ⟨fun h0 => hne (List.map_eq_nil_iff.mp h0), signedLogToBatch sl,
      List.mem_map_of_mem hsl, hdom, hauth, ?_⟩
    have hcommits : rev.map (fun t => t.2.1) =
        (rev.map (fun t => t.1)).map (fun i => (sl.leaf i).1) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t ht
      rcases t with ⟨i, ref, salt⟩
      have := (hrev i ref salt ht).1
      simp only [id] at this
      simp [← this]
    rw [hcommits]
    show List.Sublist _ (((span 0 sl.n).map sl.leaf).map Prod.fst)
    have hrhs : ((span 0 sl.n).map sl.leaf).map Prod.fst =
        (span 0 sl.n).map (fun i => (sl.leaf i).1) := by
      rw [List.map_map]; rfl
    rw [hrhs]
    refine List.Sublist.map _ (sublist_span_of_sorted _ 0 sl.n ?_ ?_)
    · exact List.pairwise_map.mpr hpw
    · intro x hx
      rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      have := hbd t ht
      omega
  resume_commits := fun _ _ => rfl
  sign_complete := by
    intro domain sk writer c hlen
    change (writer.leaves.map Prod.fst).length + 1 < 2 ^ 64 at hlen
    rw [List.length_map] at hlen
    rcases writerSign_spec ops hlawful domain sk writer c hlen with
      ⟨hleaves, hauth, root, _, _, hv⟩
    show ((writerSign ops domain sk writer c).1.leaves.map Prod.fst =
        writer.leaves.map Prod.fst ++ [c]) ∧
      Spec.Scheme.Authenticates (twinPeaksScheme ops) domain (writerSign ops domain sk writer c).2
        (ops.pubOf sk) [c]
    refine ⟨by rw [hleaves]; simp, (authenticates_iff ops domain _ _ _).mpr
      ⟨root, _, hv, hauth, rfl⟩⟩
  newTracker_empty := fun _ _ => rfl
  in_order_compacts := by
    intro domain sk tracker seed commits hlen
    change (tracker.leaves.map Prod.fst).length + commits.length < 2 ^ 64 at hlen
    rw [List.length_map] at hlen
    exact streamFrom_go_synced ops hlawful domain sk commits
      ((twinPeaksScheme ops).resume tracker seed) tracker rfl hlen
  ingest_nonblocking := by
    intro domain author tracker proof c h
    rcases (authenticates_iff ops domain proof author [c]).mp h with ⟨root, rev, hv, hauth, hcs⟩
    obtain ⟨i, salt, rfl⟩ : ∃ i salt, rev = [(i, c, salt)] := by
      cases rev with
      | nil => simp at hcs
      | cons t rest =>
        cases rest with
        | nil =>
          rcases t with ⟨i, c', salt⟩
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
          exact ⟨i, salt, by rw [hcs]⟩
        | cons _ _ => simp at hcs
    have hing : (twinPeaksScheme ops).ingest tracker proof = trackerIngest ops tracker proof := rfl
    rw [hing]
    by_cases hok : (verifyLogDetail ops domain
        (compactProof ops author (tracker.leaves ++ [(c, salt)]) proof.signature) id).isSome = true
    · have hres : trackerIngest ops tracker proof =
          .compacted ⟨tracker.leaves ++ [(c, salt)], some proof.signature, hok⟩ := by
        unfold trackerIngest
        simp only [hv, hok, ↓reduceDIte]
      rw [hres]
      change List.map Prod.fst (tracker.leaves ++ [(c, salt)]) = tracker.leaves.map Prod.fst ++ [c]
      simp
    · have hres : trackerIngest ops tracker proof = .standalone { proof with redacted := true } := by
        unfold trackerIngest
        simp only [hv, hok, ↓reduceDIte, Bool.false_eq_true]
      rw [hres]
      exact ⟨rfl, (authenticates_iff ops domain _ _ _).mpr
        ⟨root, [(i, c, salt)], (verifyLogDetail_redacted ops domain proof id true).trans hv,
          hauth, rfl⟩⟩
  compact_single := by
    intro domain author tracker
    dsimp only
    have htr : (twinPeaksScheme ops).trackedCommits tracker = tracker.leaves.map Prod.fst := rfl
    rw [htr]
    have hvalid := tracker.valid
    cases hsig : tracker.sig with
    | none =>
      rw [hsig] at hvalid
      have hcomp : (twinPeaksScheme ops).compact tracker = [] := by
        dsimp only [twinPeaksScheme]; rw [hsig]
      rw [hcomp, hvalid]
      exact ⟨.nil, by simp, fun _ => rfl, fun h => absurd rfl h⟩
    | some s =>
      rw [hsig] at hvalid
      have hcomp : (twinPeaksScheme ops).compact tracker =
          [compactProof ops author tracker.leaves s] := by
        dsimp only [twinPeaksScheme]; rw [hsig]
      rw [hcomp]
      obtain ⟨⟨root, rev⟩, hv⟩ := Option.isSome_iff_exists.mp hvalid
      have hrev := unitLogProof_revealed ops domain author (leafOf tracker.leaves)
        tracker.leaves.length (fun _ => true) false s root rev hv
      have hcommits : rev.map (fun t => t.2.1) = tracker.leaves.map Prod.fst := by
        rw [hrev, List.filter_eq_self.mpr (fun _ _ => rfl), List.map_map]
        exact span_map_leafOf tracker.leaves
      have hne := (verifyLogDetail_unpack ops domain _ id root rev hv).2.2.2.2
      rcases hne with ⟨_, _, _, _, hne⟩
      refine ⟨?_, fun p hp => ?_, fun h => ?_, fun _ => rfl⟩
      · have h₁ := (authenticates_iff ops domain (compactProof ops author tracker.leaves s) author
          _).mpr ⟨root, rev, hv, rfl, hcommits⟩
        have h₂ := Spec.Scheme.AuthenticatesAll.cons h₁
          (Spec.Scheme.AuthenticatesAll.nil (S := twinPeaksScheme ops) (domain := domain)
            (author := author))
        rw [List.append_nil] at h₂
        exact h₂
      · cases hp with
        | tail _ h => cases h
        | head =>
        refine ⟨?_, rfl⟩
        change ((compactProof ops author tracker.leaves s).left.isNone &&
          (compactProof ops author tracker.leaves s).openings.all (fun o => o.hashes.isEmpty)) = true
        simp only [compactProof, unitLogProof, Option.isNone_none, Bool.true_and,
          List.all_eq_true, List.mem_map]
        rintro o ⟨pk, _, rfl⟩
        dsimp only [unitOpening]
        simp
      · exfalso
        rw [← hcommits] at h
        exact hne (List.map_eq_nil_iff.mp h)
  slice_empty := by
    intro domain proof author commits keep redact h hnil
    rcases (authenticates_iff ops domain proof author commits).mp h with
      ⟨root, rev, hv, rfl, rfl⟩
    have hany : rev.any (fun t => keep t.2.1) = false := by
      rw [List.any_eq_false]
      intro t ht hk
      have := List.filter_eq_nil_iff.mp hnil t.2.1 (List.mem_map_of_mem ht)
      exact this hk
    exact sliceLog_none ops domain id keep redact proof root rev hv hany
  slice_complete := by
    intro domain proof author commits keep redact h hne
    rcases (authenticates_iff ops domain proof author commits).mp h with
      ⟨root, rev, hv, rfl, rfl⟩
    have hany : rev.any (fun t => keep t.2.1) = true := by
      rcases List.exists_mem_of_ne_nil _ hne with ⟨c, hc⟩
      rcases List.mem_filter.mp hc with ⟨hc, hk⟩
      rcases List.mem_map.mp hc with ⟨t, ht, rfl⟩
      exact List.any_eq_true.mpr ⟨t, ht, hk⟩
    rcases sliceLog_verifies ops domain id keep redact proof root rev hv hany with
      ⟨out, hs, _, hv'⟩
    rcases sliceLog_some ops domain id keep redact proof out root rev hv hs with
      ⟨_, hauth, _, _, _⟩
    refine ⟨out, hs, (authenticates_iff ops domain out _ _).mpr
      ⟨root, _, hv', hauth, ?_⟩⟩
    rw [List.filter_map]
    rfl
  slice_redact_marks_redacted := by
    intro proof keep out h
    change out.redacted = true
    rw [sliceLog_redacted ops id keep true proof out h, Bool.or_true]
  redaction_preserved := by
    intro proof keep redact out hred h
    change proof.redacted = true at hred
    change out.redacted = true
    rw [sliceLog_redacted ops id keep redact proof out h, hred, Bool.true_or]
  redacted_cannot_reunite := by
    intro p₁ p₂ h
    change p₁.redacted = true ∨ p₂.redacted = true at h
    change reuniteLog ops p₁ p₂ = none
    unfold reuniteLog
    rcases h with h | h <;> simp [h]
  canDerive_mem := fun _ _ h => DerivableFrom.base h
  canDerive_mono := by
    intro known known' s hsub h
    induction h with
    | base hm => exact .base (hsub _ hm)
    | left h p _ ih => exact .left h p ih
    | right h p _ ih => exact .right h p ih
  canDerive_single := fun (known : List SymSeed) (s : SymSeed) (h : DerivableFrom known s) => by
    rcases (derivableFrom_iff_descendant known s).mp h with ⟨k, hk, hd⟩
    exact ⟨k, hk, (derivableFrom_iff_descendant [k] s).mpr ⟨k, List.mem_singleton_self _, hd⟩⟩
  redaction_confidential := by
    intro hunique domain proof author revealed h _ batch hb c (secret : SymSeed) hmem hnot hderiv
    rcases (authenticates_iff ops domain proof author revealed).mp h with
      ⟨root, rev, hv, rfl, rfl⟩
    rcases List.mem_map.mp hb with ⟨sl', hsl', rfl⟩
    change (c, secret) ∈ (span 0 sl'.n).map sl'.leaf at hmem
    rcases List.mem_map.mp hmem with ⟨m, hm, hleaf⟩
    have hm' : m < sl'.n := by
      simp only [span, List.mem_map, List.mem_range] at hm
      omega
    change DerivableFrom (proof.openings.flatMap (fun o => o.seeds)) secret at hderiv
    rw [show secret = (sl'.leaf m).2 by rw [hleaf]] at hderiv
    rcases verifyLog_confidential ops hggmL hggmR pool hsound hhonest domain proof root rev hv
      sl' hsl' m hm' hderiv with ⟨sl, hsl, t, ht, htn, htleaf⟩
    rw [hleaf] at htleaf
    simp only at htleaf
    have hin : (t.2.1, secret) ∈ (signedLogToBatch sl).entries := by
      change (t.2.1, secret) ∈ (span 0 sl.n).map sl.leaf
      rw [← htleaf]
      exact List.mem_map_of_mem (by simp [span]; omega)
    have hceq := hunique _ hb _ (List.mem_map_of_mem hsl) c t.2.1 secret hmem hin
    exact hnot (hceq ▸ List.mem_map_of_mem ht)
  boundary_split_reunites := by
    intro domain proof author commits inLeft leftProof rightProof h hcomp hnr hL hR
    rcases (authenticates_iff ops domain proof author commits).mp h with
      ⟨root, rev, hv, rfl, rfl⟩
    change (proof.left.isNone && proof.openings.all (fun o => o.hashes.isEmpty)) = true at hcomp
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true,
      List.isEmpty_iff] at hcomp
    change proof.redacted = false at hnr
    rcases reuniteLog_split ops domain proof root rev hv hcomp.1 hcomp.2 hnr inLeft
      leftProof rightProof hL hR with ⟨U, hre, hauth, hleft, hnoh, hred, hvU⟩
    refine ⟨U, hre, ?_, hred, (authenticates_iff ops domain U _ _).mpr ⟨root, rev, hvU, hauth, rfl⟩⟩
    change (U.left.isNone && U.openings.all (fun o => o.hashes.isEmpty)) = true
    simp only [hleft, Option.isNone_none, Bool.true_and, List.all_eq_true, List.isEmpty_iff]
    exact hnoh

/-! ## 6. End-to-End Commit-Graph Forking -/

/-- Any scheme satisfying the specification is fork-redaction safe: forking
    keeps exactly the forked history authenticated, every surviving proof is
    redacted and cannot be reunited, and — with unique secrets — even the union
    of all forked proofs derives no discarded commit's blinding secret. -/
theorem satisfiesSpec_implies_forkRedactionSafe
    {Domain Author SigningKey Commit : Type}
    {S : Spec.Scheme Domain Author SigningKey Commit}
    {signedLog : List (Spec.SignedBatch Domain Author Commit S.Secret)}
    (hspec : Spec.SatisfiesSpec S signedLog) :
    Spec.ForkRedactionSafe S signedLog := by
  intro hunique G domain proofs history inFork _ hgraph
  dsimp only
  let forked := S.forkProofs proofs inFork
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
    rcases hspec.slice_complete domain p (G.authorOf c) cs inFork true hauth_p hne with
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
    exact hspec.slice_redact_marks_redacted p inFork p' hslice_p
  · intro p₁ hp₁ p₂
    rcases hmem_forked p₁ hp₁ with ⟨p, _, _, _, hslice_p, _, _⟩
    exact hspec.redacted_cannot_reunite p₁ p₂
      (Or.inl (hspec.slice_redact_marks_redacted p inFork p₁ hslice_p))
  · intro batch hb c secret hmem hout hderiv
    rcases hspec.canDerive_single _ _ hderiv with ⟨k, hk, hdk⟩
    rcases List.mem_flatMap.mp hk with ⟨p', hp', hkp'⟩
    rcases hmem_forked p' hp' with ⟨_, _, a, cs, hslice_p, _, hauth_p'⟩
    have hred := hspec.slice_redact_marks_redacted _ inFork p' hslice_p
    have hderiv' := hspec.canDerive_mono [k] (S.exposedSecrets p') secret
      (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hkp') hdk
    have hnot : c ∉ cs.filter inFork := by
      intro hm
      rw [List.mem_filter, hout] at hm
      exact Bool.noConfusion hm.2
    exact hspec.redaction_confidential hunique domain p' a (cs.filter inFork) hauth_p' hred
      batch hb c secret hmem hnot hderiv'

/-- **Twin Peaks Commit-Graph Fork & Redaction Theorem:**
    single root satisfies `Spec.ForkRedactionSafe`. -/
theorem twinPeaks_forkRedactionSafe {Domain Commit Hash PubKey PrivKey Sig : Type}
    [Inhabited Commit]
    (ops : CryptoOps Domain Commit Hash SymSeed PubKey PrivKey Sig)
    (hlawful : LawfulCrypto ops)
    (hggmL : ops.ggmLeft = SymSeed.left) (hggmR : ops.ggmRight = SymSeed.right)
    (pool : List (SignedLog Domain Commit SymSeed PubKey))
    (hsound : SoundCrypto ops pool) (hhonest : HonestSalts pool) :
    Spec.ForkRedactionSafe (twinPeaksScheme ops) (pool.map (@signedLogToBatch Domain Commit PubKey)) :=
  satisfiesSpec_implies_forkRedactionSafe
    (twinPeaks_satisfies_spec ops hlawful hggmL hggmR pool hsound hhonest)

end TwinPeaks.Impl
