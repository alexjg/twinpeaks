/-
  Keyless reunification of storage slices.

  Two non-redacted slices of one proof carry the same signature and, between
  them, the salt of every position they reveal. Reuniting reads both slices'
  revealed `(position, digest, salt)` triples without checking the signature
  and, when they cover every position, rebuilds the compact proof that opens
  every peak leaf by leaf. No signing key is involved.
-/
import TwinPeaks.Impl.Slicing
import TwinPeaks.Impl.Revealed

namespace TwinPeaks

/-- The revealed triples of a proof's openings, without checking its signature. -/
def openedTriples {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (resolve : DigestRef → Digest) (proof : LogProof PubKey Seed Hash DigestRef Sig) :
    Option (List (Nat × DigestRef × Seed)) :=
  (verifyOpenings ops resolve ((peaks proof.n).drop
    ((peaks proof.n).length - proof.openings.length)) proof.openings).map (fun r => r.2)

/-- The digest and salt revealed at position `i`, if any. -/
def lookupTriple {α β : Type} (ts : List (Nat × α × β)) (i : Nat) : Option (α × β) :=
  (ts.find? (fun t => t.1 == i)).map (fun t => t.2)

/-- Reunite two non-redacted slices into the compact proof of every position,
    or fail if either is redacted or together they leave a position out. -/
def reuniteLog {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (p₁ p₂ : LogProof PubKey Seed Hash Digest Sig) : Option (LogProof PubKey Seed Hash Digest Sig) :=
  if p₁.redacted || p₂.redacted then none
  else
    match openedTriples ops id p₁, openedTriples ops id p₂ with
    | some t₁, some t₂ =>
      match t₁ ++ t₂ with
      | [] => none
      | t₀ :: _ =>
        if (span 0 p₁.n).all (fun i => (lookupTriple (t₁ ++ t₂) i).isSome) then
          some (unitLogProof ops p₁.author (fun i => (lookupTriple (t₁ ++ t₂) i).getD t₀.2)
            p₁.n (fun _ => true) false p₁.signature)
        else none
    | _, _ => none

theorem openedTriples_of_verify {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (resolve : DigestRef → Digest) (proof : LogProof PubKey Seed Hash DigestRef Sig)
    (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev)) :
    openedTriples ops resolve proof = some rev := by
  rcases verifyLogDetail_unpack ops domain proof resolve root rev hv with
    ⟨_, _, _, _, roots, hops, _, _, _⟩
  simp [openedTriples, hops]

/-- In a list with strictly increasing positions, a position names at most one triple. -/
theorem eq_of_pairwise_fst {α : Type} {l : List (Nat × α)}
    (hpw : l.Pairwise (fun a b => a.1 < b.1)) {a b : Nat × α}
    (ha : a ∈ l) (hb : b ∈ l) (heq : a.1 = b.1) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hx, hxs⟩
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · have := hx b hb'; omega
    · have := hx a ha'; omega
    · exact ih hxs ha' hb'

/-- A sliced proof of a verified proof: it verifies, reveals the kept
    entries, keeps the author, length and signature, and is non-redacted when
    both the input and the slice are. -/
theorem sliceLog_some {Domain Digest Hash Seed PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (resolve : DigestRef → Digest) (keep : DigestRef → Bool) (redact : Bool)
    (proof out : LogProof PubKey Seed Hash DigestRef Sig)
    (root : Hash) (rev : List (Nat × DigestRef × Seed))
    (hv : verifyLogDetail ops domain proof resolve = some (root, rev))
    (hs : sliceLog ops resolve keep redact proof = some out) :
    verifyLogDetail ops domain out resolve = some (root, rev.filter (fun t => keep t.2.1)) ∧
      out.author = proof.author ∧ out.n = proof.n ∧ out.signature = proof.signature ∧
      out.redacted = (proof.redacted || redact) := by
  have hfields : out.author = proof.author ∧ out.n = proof.n ∧ out.signature = proof.signature := by
    unfold sliceLog at hs
    dsimp only at hs
    split at hs
    · cases hs
    · split at hs
      · cases hs
      · cases hs; exact ⟨rfl, rfl, rfl⟩
  cases hk : rev.any (fun t => keep t.2.1) with
  | false =>
    rw [sliceLog_none ops domain resolve keep redact proof root rev hv hk] at hs
    cases hs
  | true =>
    rcases sliceLog_verifies ops domain resolve keep redact proof root rev hv hk with
      ⟨out', hs', hred, hv'⟩
    rw [hs] at hs'
    cases hs'
    exact ⟨hv', hfields.1, hfields.2.1, hfields.2.2, hred⟩

/-- **Keyless Reunification:** splitting a verified compact, non-redacted
    proof into non-redacted slices by `inLeft` and its complement, then
    reuniting them, rebuilds a compact, non-redacted proof that verifies with
    the same root and reveals the same entries. -/
theorem reuniteLog_split {Domain Digest Hash Seed PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed PubKey PrivKey Sig)
    (domain : Domain) (P : LogProof PubKey Seed Hash Digest Sig)
    (root : Hash) (rev : List (Nat × Digest × Seed))
    (hv : verifyLogDetail ops domain P id = some (root, rev))
    (hleft : P.left = none) (hnohash : ∀ o ∈ P.openings, o.hashes = [])
    (hnr : P.redacted = false) (inLeft : Digest → Bool)
    (L R : LogProof PubKey Seed Hash Digest Sig)
    (hL : sliceLog ops id inLeft false P = some L)
    (hR : sliceLog ops id (fun c => !inLeft c) false P = some R) :
    ∃ U, reuniteLog ops L R = some U ∧ U.author = P.author ∧ U.left = none ∧
      (∀ o ∈ U.openings, o.hashes = []) ∧ U.redacted = false ∧
      verifyLogDetail ops domain U id = some (root, rev) := by
  rcases sliceLog_some ops domain id inLeft false P L root rev hv hL with
    ⟨hvL, hLa, hLn, hLs, hLr⟩
  rcases sliceLog_some ops domain id (fun c => !inLeft c) false P R root rev hv hR with
    ⟨hvR, _, _, _, hRr⟩
  rw [hnr, Bool.or_false] at hLr hRr
  have hoL := openedTriples_of_verify ops domain id L root _ hvL
  have hoR := openedTriples_of_verify ops domain id R root _ hvR
  rcases verifyLog_ordered ops domain P id root rev hv with ⟨hpw, hbd⟩
  rcases verifyLog_compact ops domain P id root rev hv hleft hnohash with ⟨hpos, hroot⟩
  rcases verifyLogDetail_unpack ops domain P id root rev hv with
    ⟨hpub, hn64, _, _, _, _, _, hsig, hne⟩
  have hT_sub : ∀ t ∈ rev.filter (fun t => inLeft t.2.1) ++
      rev.filter (fun t => !inLeft t.2.1), t ∈ rev := by
    intro t ht
    rcases List.mem_append.mp ht with h | h <;> exact (List.mem_filter.mp h).1
  have hT_cov : ∀ t ∈ rev, t ∈ rev.filter (fun t => inLeft t.2.1) ++
      rev.filter (fun t => !inLeft t.2.1) := by
    intro t ht
    cases hk : inLeft t.2.1
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ht, by simp [hk]⟩)
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨ht, hk⟩)
  generalize hT : rev.filter (fun t => inLeft t.2.1) ++
    rev.filter (fun t => !inLeft t.2.1) = T at hT_sub hT_cov
  have hlook : ∀ t ∈ rev, lookupTriple T t.1 = some t.2 := by
    intro t ht
    unfold lookupTriple
    cases hf : T.find? (fun u => u.1 == t.1) with
    | none =>
      have := List.find?_eq_none.mp hf t (hT_cov t ht)
      simp at this
    | some u =>
      have hu := List.mem_of_find?_eq_some hf
      have hu1 : u.1 = t.1 := by simpa using List.find?_some hf
      simp [eq_of_pairwise_fst hpw (hT_sub u hu) ht hu1]
  have hpos_n : 0 < P.n := by
    rcases List.exists_mem_of_ne_nil rev hne with ⟨t, ht⟩
    have := hbd t ht
    omega
  rcases List.exists_mem_of_ne_nil rev hne with ⟨tw, htw⟩
  have hTne : T ≠ [] := List.ne_nil_of_mem (hT_cov tw htw)
  cases T with
  | nil => exact absurd rfl hTne
  | cons t₀ rest =>
    let f : Nat → Digest × Seed := fun i => (lookupTriple (t₀ :: rest) i).getD t₀.2
    have hf : ∀ t ∈ rev, f t.1 = (id t.2.1, t.2.2) := by
      intro t ht
      simp [f, hlook t ht]
    have hall : (span 0 P.n).all (fun i => (lookupTriple (t₀ :: rest) i).isSome) = true := by
      rw [List.all_eq_true]
      intro i hi
      rw [← hpos] at hi
      rcases List.mem_map.mp hi with ⟨t, ht, rfl⟩
      simp [hlook t ht]
    have hU := verifyLog_unit ops domain P.author hpub f P.n hn64 (fun _ => true)
      ⟨0, hpos_n, rfl⟩ false P.signature root (hroot f hf) hsig
    refine ⟨unitLogProof ops P.author f P.n (fun _ => true) false P.signature, ?_, rfl, rfl, ?_,
      rfl, ?_⟩
    · unfold reuniteLog
      rw [hLr, hRr, hoL, hoR]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rw [hT]
      simp only [hLn, hall, hLa, hLs, ↓reduceIte]
      rfl
    · intro o ho
      simp only [unitLogProof, List.mem_map] at ho
      rcases ho with ⟨pk, _, rfl⟩
      dsimp only [unitOpening]
      simp
    · rw [hU]
      congr 2
      have : rev = (rev.map (fun t => t.1)).map (fun i => (i, (f i).1, (f i).2)) := by
        rw [List.map_map]
        conv => lhs; rw [← List.map_id rev]
        apply List.map_congr_left
        intro t ht
        have h := hf t ht
        simp only [id] at h
        simp only [id, Function.comp_apply, h]
      rw [this, hpos, List.filter_eq_self.mpr (fun _ _ => rfl)]

end TwinPeaks
