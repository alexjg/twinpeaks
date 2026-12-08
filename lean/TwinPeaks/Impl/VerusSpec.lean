/-
  The Verus verifier specification, transcribed into Lean.

  Part 1 of this file is a transcription of `spec_verify_proof` (`src/spec.rs`) and of every
  specification function it depends on, written to be compared with the Rust source line by
  line. It is deliberately not idiomatic Lean: it keeps the Verus names, the Verus argument
  order, the Verus branch structure, sequences indexed by position, and machine integers
  with explicit casts.

  Part 2 states how the transcription relates to the Lean verifier `verifyProofDetail`
  (`Impl/Verifier.lean`). The proofs are in `Impl/VerusSpecProofs.lean`.

  What a reader checks by hand is therefore only that Part 1 says what the Rust source says.
  That the two verifiers then agree is checked by Lean.

  ## Transcription conventions

  | Verus                                   | Here                                         |
  | --------------------------------------- | -------------------------------------------- |
  | `nat`                                   | `Nat`                                        |
  | `u8`, `u64`                             | `UInt8`, `UInt64`                            |
  | `x as nat` (from `u8`, `u64`)           | `x.toNat`                                    |
  | `n as u8`, `n as u64` (from `nat`)      | `UInt8.ofNat n`, `UInt64.ofNat n` (wrapping) |
  | `(a - b) as nat` (from `int`)           | `a - b` on `Nat` (zero when `a < b`)         |
  | `Seq<T>`, `Seq::empty()`, `seq![x]`     | `List T`, `[]`, `[x]`                        |
  | `s.len()`, `s[i]`                       | `s.length`, `s[i]!`                          |
  | `s.skip(k)`, `s.take(k)`                | `s.drop k`, `s.take k`                       |
  | `s.last()`, `s.drop_last()`             | `s.getLast!`, `s.dropLast`                   |
  | `s.push(x)`, `a + b` on sequences       | `s ++ [x]`, `a ++ b`                         |
  | `Seq::new(n, \|i\| e)`                  | `(List.range n).map fun i => e`              |
  | `forall\|i\| 0 <= i < n ==> p(i)`       | `(List.range n).all fun i => p i`            |
  | `&&&`, `&&`, `\|\|`, `!`, `<==>`        | `&&`, `&&`, `\|\|`, `!`, `==` on `Bool`      |
  | `&&`, `\|\|`, `==`, `!=` in an `if` test | `∧`, `∨`, `=`, `≠`                           |
  | `t.0`, `t.1` on a pair                  | `t.1`, `t.2`                                 |
  | `x.0` on a byte newtype, `x@`           | `x`                                          |
  | `Some(x)`, `None`                       | `some x`, `none`                             |
  | `1u64`, `0u8`                           | `1`, `(0 : UInt8)`                           |
  | `recommends e`                          | left out; it does not change the definition  |
  | `x is Some`, `x is None`                | `x.isSome`, `x.isNone`                       |
  | `decreases e`                           | `termination_by e`                           |
  | (none)                                  | `decreasing_by ...`, a termination proof     |
  | `spec_hash_leaf(..)`, `valid_signature(..)`, ... | `V.spec_hash_leaf ..`, `V.valid_signature ..`, ... |
  | a call to a function that uses a hash   | the same call with `V` as first argument     |

  Three places where the two languages differ in meaning, and how each is handled:

  * Out-of-range indexing. Verus `s[i]` with `i` out of range is an unspecified value; here
    `s[i]!` is the type's default value. The theorems of Part 2 hold whatever that default
    is, so no result depends on it.
  * Integer subtraction. Verus computes `a - b` in `int` and casts; a negative difference
    cast to `nat` is unspecified. Here it is zero. The one comparison Verus makes in `int`
    (`run_lengths[0] as nat == n - 1`) is transcribed in `Int`.
  * Types. The byte-array newtypes (`Digest`, `NodeHash`, `Seed`, `SequenceId`, `PublicKey`,
    `Signature`, `Domain`) are type parameters, and the hash and signature functions, which
    are uninterpreted in Verus below `keyed_digest`, are the fields of `VerusOps`. The
    32-byte signing message is typed as `Hash`. `SeedMode` is the Lean `SeedMode`
    (`Revealed`, `Prefix`, `LooseStep` are `.revealed`, `.prefix`, `.looseStep`).
-/
import TwinPeaks.Impl.Verifier

namespace TwinPeaks.VerusSpec

/-! ## Part 1. Transcription -/

/-! ### The hash and signature functions (`src/domain.rs`, `src/trusted/ed25519_boundary.rs`) -/

/-- The specification functions the verifier applies, with their Verus argument types. -/
structure VerusOps (Domain Digest Hash Seed SeqId PubKey Sig : Type) where
  spec_hash_leaf      : Digest → Seed → SeqId → Hash
  spec_hash_node      : Hash → Hash → Hash
  spec_hash_unwritten : Seed → UInt8 → UInt64 → Hash
  spec_hash_sign      : Domain → Hash → SeqId → UInt8 → Hash
  spec_ggm_left       : Seed → SeqId → UInt8 → UInt64 → Seed
  spec_ggm_right      : Seed → SeqId → UInt8 → UInt64 → Seed
  valid_public_key    : PubKey → Bool
  valid_signature     : PubKey → Hash → Sig → Bool

/-! ### Blocks (`src/block.rs`, `src/verus_proofs/block.rs`) -/

/-- `Block { height: u8, start: u64 }`. -/
structure Block where
  height : UInt8
  start  : UInt64
  deriving DecidableEq, Repr, Inhabited

def pow2 (h : Nat) : Nat :=
  if h = 0 then 1 else 2 * pow2 (h - 1)
termination_by h
decreasing_by omega

def block_size (blk : Block) : Nat :=
  pow2 blk.height.toNat

def block_end_excl (blk : Block) : Nat :=
  blk.start.toNat + block_size blk

def block_subset (sub anc : Block) : Bool :=
  anc.start.toNat ≤ sub.start.toNat && block_end_excl sub ≤ block_end_excl anc

def spec_step_height (pos rem : Nat) : Nat :=
  if rem < 2 then
    0
  else if pos % 2 = 0 then
    1 + spec_step_height (pos / 2) (rem / 2)
  else
    0
termination_by rem
decreasing_by omega

def spec_cover (pos rem : Nat) : List Block :=
  if rem = 0 then
    []
  else
    let h := spec_step_height pos rem
    let step := pow2 h
    if hstep : step = 0 ∨ step > rem then
      []
    else
      [{ height := UInt8.ofNat h, start := UInt64.ofNat pos }]
        ++ spec_cover (pos + step) (rem - step)
termination_by rem
decreasing_by simp only [step, h] at hstep ⊢; omega

def spec_peaks (n : Nat) : List Block :=
  spec_cover 0 n

def spec_tree_height (n : Nat) : Nat :=
  if n ≤ 1 then
    0
  else
    1 + spec_tree_height ((n + 1) / 2)
termination_by n
decreasing_by omega

def spec_step_block (n : Nat) : Block :=
  let h := spec_step_height n n
  { height := UInt8.ofNat h, start := UInt64.ofNat (n - pow2 h) }

/-! ### Tree bounds (`src/proof.rs`) -/

def spec_tree_bounds (height : UInt8) (unwritten : UInt64) : Bool :=
  height < 64 && unwritten.toNat < pow2 height.toNat

def spec_leaf_span (height : UInt8) (unwritten : UInt64) : Nat :=
  pow2 height.toNat - unwritten.toNat

section WithOps

variable {Domain Digest Hash Seed SeqId PubKey Sig : Type}
variable [Inhabited Digest] [Inhabited Hash] [Inhabited Seed]
variable (V : VerusOps Domain Digest Hash Seed SeqId PubKey Sig)

/-! ### Seed derivation (`src/verus_proofs/ggm.rs`) -/

def spec_derive_subseed (seq_id : SeqId) (h_anc p_anc : Nat) (s_anc : Seed) (h_sub p_sub : Nat) : Seed :=
  if h_anc ≤ h_sub then
    s_anc
  else
    let c := h_anc - 1
    let mid := p_anc + pow2 c
    if p_sub < mid then
      spec_derive_subseed seq_id c p_anc
        (V.spec_ggm_left s_anc seq_id (UInt8.ofNat c) (UInt64.ofNat p_anc)) h_sub p_sub
    else
      spec_derive_subseed seq_id c mid
        (V.spec_ggm_right s_anc seq_id (UInt8.ofNat c) (UInt64.ofNat mid)) h_sub p_sub
termination_by h_anc
decreasing_by all_goals omega

def spec_stream_block_salts (seq_id : SeqId) (h p : Nat) (s : Seed) : List Seed :=
  if h = 0 then
    [s]
  else
    let c := h - 1
    let mid := p + pow2 c
    spec_stream_block_salts seq_id c p (V.spec_ggm_left s seq_id (UInt8.ofNat c) (UInt64.ofNat p))
      ++ spec_stream_block_salts seq_id c mid (V.spec_ggm_right s seq_id (UInt8.ofNat c) (UInt64.ofNat mid))
termination_by h
decreasing_by all_goals omega

/-! ### The Merkle stack (`src/verus_proofs/merkle.rs`). The top of the stack is its last element. -/

def spec_push_and_merge (stack : List (UInt8 × Hash)) (h : UInt8) (x : Hash) : List (UInt8 × Hash) :=
  if stack.length = 0 then
    [(h, x)]
  else
    let top := stack.getLast!
    if top.1 = h ∧ h < 63 then
      spec_push_and_merge stack.dropLast (UInt8.ofNat (h.toNat + 1)) (V.spec_hash_node top.2 x)
    else
      stack ++ [(h, x)]
termination_by stack.length
decreasing_by simp [List.length_dropLast]; omega

def spec_feed_blocks (stack blocks : List (UInt8 × Hash)) : List (UInt8 × Hash) :=
  if blocks.length = 0 then
    stack
  else
    spec_feed_blocks (spec_push_and_merge V stack blocks[0]!.1 blocks[0]!.2) (blocks.drop 1)
termination_by blocks.length
decreasing_by simp; omega

/-! ### The verifier (`src/spec.rs`) -/

structure AbstractPeakProof (PubKey SeqId Seed Hash Digest Sig : Type) where
  author       : PubKey
  seq_id       : SeqId
  height       : UInt8
  unwritten    : UInt64
  pad          : Option Seed
  first_hidden : Bool
  run_lengths  : List UInt64
  seed_mode    : SeedMode
  seeds        : List Seed
  hashes       : List Hash
  digests      : List Digest
  signature    : Sig

def spec_sum_runs (run_lengths : List UInt64) : Nat :=
  if run_lengths.length = 0 then
    0
  else
    run_lengths[0]!.toNat + spec_sum_runs (run_lengths.drop 1)
termination_by run_lengths.length
decreasing_by simp; omega

def spec_revealed_total (is_hidden : Bool) (run_lengths : List UInt64) : Nat :=
  if run_lengths.length = 0 then
    0
  else
    let cur : Nat := if is_hidden then 0 else run_lengths[0]!.toNat
    cur + spec_revealed_total (!is_hidden) (run_lengths.drop 1)
termination_by run_lengths.length
decreasing_by simp; omega

def spec_revealed_pairs {R : Type} [Inhabited R] (pos : Nat) (is_hidden : Bool)
    (run_lengths : List UInt64) (entries : List R) : List (UInt64 × R) :=
  if run_lengths.length = 0 then
    []
  else
    let c := run_lengths[0]!.toNat
    if is_hidden then
      spec_revealed_pairs (pos + c) (!is_hidden) (run_lengths.drop 1) entries
    else
      ((List.range c).map fun i => (UInt64.ofNat (pos + i), entries[i]!))
        ++ spec_revealed_pairs (pos + c) (!is_hidden) (run_lengths.drop 1) (entries.drop c)
termination_by run_lengths.length
decreasing_by all_goals (simp; omega)

def spec_header_valid (proof : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) : Bool :=
  V.valid_public_key proof.author
  && spec_tree_bounds proof.height proof.unwritten
  && proof.height.toNat == spec_tree_height (spec_leaf_span proof.height proof.unwritten)
  && (proof.pad.isSome == decide (proof.unwritten > 0))
  && (
    let n := spec_leaf_span proof.height proof.unwritten
    decide (proof.run_lengths.length ≥ 1)
    && ((List.range proof.run_lengths.length).all fun i => decide (proof.run_lengths[i]! ≥ 1))
    && spec_sum_runs proof.run_lengths == n
    && decide (proof.digests.length ≥ 1)
    && proof.digests.length == spec_revealed_total proof.first_hidden proof.run_lengths
    && match proof.seed_mode with
      | .revealed => true
      | .prefix => proof.seeds.length == (spec_peaks n).length
      | .looseStep =>
        proof.seeds.length == 1
        && proof.digests.length == 1
        && if n = 1 then
            !proof.first_hidden
              && proof.run_lengths.length == 1
              && proof.run_lengths[0]! == 1
              && proof.hashes.length == 0
          else
            proof.first_hidden
              && proof.run_lengths.length == 2
              && decide ((proof.run_lengths[0]!.toNat : Int) = (n : Int) - 1)
              && proof.run_lengths[1]! == 1)

def spec_derive_from_cover (seq_id : SeqId) (cover_blocks : List Block) (cover_seeds : List Seed)
    (target : Block) : Option Seed :=
  if cover_blocks.length = 0 ∨ cover_seeds.length = 0 then
    none
  else
    let anc := cover_blocks[0]!
    if target.height ≤ anc.height ∧ block_subset target anc then
      some (spec_derive_subseed V seq_id anc.height.toNat anc.start.toNat cover_seeds[0]!
        target.height.toNat target.start.toNat)
    else
      spec_derive_from_cover seq_id (cover_blocks.drop 1) (cover_seeds.drop 1) target
termination_by cover_blocks.length
decreasing_by simp; omega

def spec_covering_seeds (proof : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) :
    Option (List Block × List Seed) :=
  let n := spec_leaf_span proof.height proof.unwritten
  match proof.seed_mode with
  | .revealed => none
  | .prefix => some (spec_peaks n, proof.seeds)
  | .looseStep => some ([spec_step_block n], proof.seeds)

def spec_block_salts_for_cover (seq_id : SeqId) (covering_seeds : Option (List Block × List Seed))
    (blocks : List Block) (seeds : List Seed) : Option (List Seed × List Seed) :=
  if blocks.length = 0 then
    some ([], seeds)
  else
    let b := blocks[0]!
    match covering_seeds with
    | some (cov_blocks, cov_seeds) =>
      match spec_derive_from_cover V seq_id cov_blocks cov_seeds b with
      | none => none
      | some s_b =>
        match spec_block_salts_for_cover seq_id covering_seeds (blocks.drop 1) seeds with
        | none => none
        | some (tail_salts, rem_seeds) =>
          some (spec_stream_block_salts V seq_id b.height.toNat b.start.toNat s_b ++ tail_salts, rem_seeds)
    | none =>
      if seeds.length = 0 then
        none
      else
        let s_b := seeds[0]!
        match spec_block_salts_for_cover seq_id covering_seeds (blocks.drop 1) (seeds.drop 1) with
        | none => none
        | some (tail_salts, rem_seeds) =>
          some (spec_stream_block_salts V seq_id b.height.toNat b.start.toNat s_b ++ tail_salts, rem_seeds)
termination_by blocks.length
decreasing_by all_goals (simp; omega)

def spec_leaf_blocks (seq_id : SeqId) (digests : List Digest) (salts : List Seed) : List (UInt8 × Hash) :=
  (List.range digests.length).map fun i => ((0 : UInt8), V.spec_hash_leaf digests[i]! salts[i]! seq_id)

def spec_hidden_blocks (blocks : List Block) (hashes : List Hash) : List (UInt8 × Hash) :=
  (List.range blocks.length).map fun i => (blocks[i]!.height, hashes[i]!)

def spec_unwritten_blocks (pad : Option Seed) (blocks : List Block) : List (UInt8 × Hash) :=
  match pad with
  | some p =>
    (List.range blocks.length).map fun i =>
      (blocks[i]!.height, V.spec_hash_unwritten p blocks[i]!.height blocks[i]!.start)
  | none => []

def spec_parse_runs (seq_id : SeqId) (covering_seeds : Option (List Block × List Seed)) (pos : Nat)
    (is_hidden : Bool) (run_lengths : List UInt64) (seeds : List Seed) (hashes : List Hash)
    (digests : List Digest) :
    Option (List (UInt8 × Hash) × List Seed × List Hash × List Digest) :=
  if run_lengths.length = 0 then
    some ([], seeds, hashes, digests)
  else
    let c := run_lengths[0]!.toNat
    let bs := spec_cover pos c
    if is_hidden then
      if hashes.length < bs.length then
        none
      else
        let cur_blocks := spec_hidden_blocks bs (hashes.take bs.length)
        match spec_parse_runs seq_id covering_seeds (pos + c) (!is_hidden)
            (run_lengths.drop 1) seeds (hashes.drop bs.length) digests with
        | none => none
        | some (tail_blocks, rs, rh, rd) => some (cur_blocks ++ tail_blocks, rs, rh, rd)
    else
      match spec_block_salts_for_cover V seq_id covering_seeds bs seeds with
      | none => none
      | some (salts, rem_seeds) =>
        if digests.length < c ∨ salts.length ≠ c then
          none
        else
          let cur_blocks := spec_leaf_blocks V seq_id (digests.take c) salts
          match spec_parse_runs seq_id covering_seeds (pos + c) (!is_hidden)
              (run_lengths.drop 1) rem_seeds hashes (digests.drop c) with
          | none => none
          | some (tail_blocks, rs, rh, rd) => some (cur_blocks ++ tail_blocks, rs, rh, rd)
termination_by run_lengths.length
decreasing_by all_goals (simp; omega)

def spec_verify_proof (domain : Domain) (proof : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) :
    Option Hash :=
  if !spec_header_valid V proof then
    none
  else
    let n := spec_leaf_span proof.height proof.unwritten
    let covering_seeds := spec_covering_seeds proof
    let init_seeds : List Seed :=
      match proof.seed_mode with
      | .revealed => proof.seeds
      | .prefix | .looseStep => []
    match spec_parse_runs V proof.seq_id covering_seeds 0 proof.first_hidden proof.run_lengths
        init_seeds proof.hashes proof.digests with
    | none => none
    | some (blocks, rs, rh, rd) =>
      if rs.length ≠ 0 ∨ rh.length ≠ 0 ∨ rd.length ≠ 0 then
        none
      else
        let uw_blocks := spec_unwritten_blocks V proof.pad (spec_cover n proof.unwritten.toNat)
        let final_stack := spec_feed_blocks V [] (blocks ++ uw_blocks)
        if final_stack.length = 1 ∧ final_stack[0]!.1 = proof.height then
          let root := final_stack[0]!.2
          let msg := V.spec_hash_sign domain root proof.seq_id proof.height
          if V.valid_signature proof.author msg proof.signature then
            some root
          else
            none
        else
          none

def peak_proof_accepted (domain : Domain) (proof : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) :
    Bool :=
  (spec_verify_proof V domain proof).isSome

/-! ## Part 2. How the transcription relates to the Lean verifier

  These three definitions say which Lean inputs correspond to which Verus inputs
  (`verification/CORRESPONDENCE.md` §2). -/

/-- The `CryptoOps` instance that corresponds to the Verus functions: each Lean primitive takes
    natural-number heights and positions and casts them to the Verus argument types. The four
    extra arguments are operations the Verus verifier specification does not use. -/
def toCryptoOps {PrivKey : Type} (hashPad : Seed → Nat → Seed) (hashSeq : Seed → SeqId)
    (pubOf : PrivKey → PubKey) (sign : PrivKey → Hash → Sig) :
    CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig where
  hashLeaf      := V.spec_hash_leaf
  hashNode      := V.spec_hash_node
  hashUnwritten := fun pad h p => V.spec_hash_unwritten pad (UInt8.ofNat h) (UInt64.ofNat p)
  hashPad       := hashPad
  hashSign      := fun dom root sid h => V.spec_hash_sign dom root sid (UInt8.ofNat h)
  hashSeq       := hashSeq
  ggmLeft       := fun s sid h p => V.spec_ggm_left s sid (UInt8.ofNat h) (UInt64.ofNat p)
  ggmRight      := fun s sid h p => V.spec_ggm_right s sid (UInt8.ofNat h) (UInt64.ofNat p)
  pubOf         := pubOf
  validPub      := V.valid_public_key
  sign          := sign
  verify        := V.valid_signature

/-- A Verus proof as a Lean proof: machine integers become natural numbers, and the resolved
    digests are the entries. -/
def toLean (proof : AbstractPeakProof PubKey SeqId Seed Hash Digest Sig) :
    PeakProof PubKey SeqId Seed Hash Digest Sig where
  author      := proof.author
  seqId       := proof.seq_id
  height      := proof.height.toNat
  unwritten   := proof.unwritten.toNat
  pad         := proof.pad
  firstHidden := proof.first_hidden
  runLengths  := proof.run_lengths.map (·.toNat)
  seedMode    := proof.seed_mode
  seeds       := proof.seeds
  hashes      := proof.hashes
  entries     := proof.digests
  signature   := proof.signature

/-- A Lean proof whose numbers fit the Verus field types, as a Verus proof. -/
def ofLean (p : PeakProof PubKey SeqId Seed Hash Digest Sig) :
    AbstractPeakProof PubKey SeqId Seed Hash Digest Sig where
  author       := p.author
  seq_id       := p.seqId
  height       := UInt8.ofNat p.height
  unwritten    := UInt64.ofNat p.unwritten
  pad          := p.pad
  first_hidden := p.firstHidden
  run_lengths  := p.runLengths.map UInt64.ofNat
  seed_mode    := p.seedMode
  seeds        := p.seeds
  hashes       := p.hashes
  digests      := p.entries
  signature    := p.signature

end WithOps

end TwinPeaks.VerusSpec
