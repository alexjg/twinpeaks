# Correspondence between the Verus and Lean specifications

## 1. Purpose and how to use it

The Verus proofs show that the Rust verifier computes `spec_verify_proof`
(`src/spec.rs`). The Lean model proves security and correctness theorems about
`verifyProof` / `verifyProofDetail` (`lean/TwinPeaks/Impl/Proof.lean`). This
document lets a reader check, by comparing definitions only, that these two
functions are the same function on corresponding inputs, and see exactly
where the two specifications differ.

What the reader has to trust:

- Lean and Verus as checkers of their own sides.
- That the excerpts below are the real definitions.
  [`check_correspondence.py`](check_correspondence.py) checks that every
  excerpt still occurs verbatim in the file it names (section 6). It does not
  check that an excerpt is the definition the prose says it is; the
  `file:line` references let a reader confirm that once.

What this document is not:

- It is not a proof. Nothing mechanical links the two sides. Where two
  definitions are not syntactically parallel, the argument for their
  agreement is given in prose and marked **Equivalent (argument needed)**.
- It does not read or rely on any proof body, lemma, loop invariant or exec
  code. It quotes theorem *statements* only in sections 2 and 4.

Line numbers in prose are a convenience and may drift; definitions are named
so they can be found by name.

## 2. The chain in four lines

**(i) Lean.** The theorems about the verifier are stated for an arbitrary
`ops : CryptoOps ...`:

| Theorem | Statement (no proof) |
| --- | --- |
| `verifyProof_sound` (`Impl/Proof.lean:1170`) | Under `CollisionResistant ops` and `EufCma ops signedTrees`, if `verifyProofDetail ops domain proof resolve = some (root, revealed)` then some honestly signed tree `st` has `st.domain = domain`, `st.author = proof.author`, `st.seqId = proof.seqId`, `st.height = proof.height`, `root` is its padded root, and every `(idx, r, salt) ∈ revealed` is a written leaf `(idx, (resolve r, salt))` of it with `idx < st.n`. |
| `verifyProof_sound_blocks` (`Impl/Proof.lean:1048`) | The same, plus: every block fed to the fold is the honest `padTreeHash` of a subtree of that tree. |
| `fullTree_verifies` (`Impl/Proof.lean:1243`) | Under `LawfulCrypto ops`, the canonical full-tree proof over `1 ≤ n ≤ 2^63` honestly derived commits verifies, with the honest root and every leaf revealed. |
| `looseTree_verifies` (`Impl/Proof.lean:1421`) | Under `LawfulCrypto ops`, the canonical loose proof for leaf `k` (`k + 1 ≤ 2^63`) verifies, with the honest root and the single leaf `k`. |
| `convertLooseToFallback_verifies` (`Impl/Proof.lean:1607`) | A verifying `looseStep` proof converts to a `revealed` proof that verifies with the same root and revealed leaves. |
| `sliceProof_verifies` (`Impl/Slicing.lean:1530`) | Slicing a verifying proof to a non-empty subset (with `redact`, or from a `prefix` proof, or a `looseStep` proof of span 1) gives a proof that verifies with the same root and exactly the kept revealed leaves. |
| `twinPeaks_satisfies_auth` (`Impl/Refinement.lean:2192`) | For any `ops` (any seed type), under `LawfulCrypto ops` and `SoundCrypto ops signedTrees` (`CollisionResistant ops`, `EufCma ops signedTrees`), `twinPeaksScheme ops` satisfies every law of `Spec.SatisfiesAuthSpec`: unforgeability, signing, ingestion, compaction, slicing, irreversibility of redaction, reunification and the shape half of count hiding. Each law is also a theorem with only the hypotheses its proof uses (`twinPeaks_unforgeable`: `CollisionResistant`, `EufCma`; `twinPeaks_sign_complete`, `twinPeaks_in_order_compacts`: `LawfulCrypto`; the others: none). |
| `twinPeaks_forkAuthenticated` (`Impl/Refinement.lean:2978`) | For any `ops`, with no hypothesis, `twinPeaksScheme ops` satisfies `Spec.ForkAuthenticated`. |
| `twinPeaks_satisfies_secrecy` (`Impl/Refinement.lean:2735`) | For `ops` whose seeds are symbolic (`Seed := SymSeed SeqId`, `ops.ggmLeft = SymSeed.left`, `ops.ggmRight = SymSeed.right`), under `SoundCrypto` and `SymbolicSeeds`, `twinPeaksScheme ops` satisfies the secrecy laws `Spec.SatisfiesSecrecySpec`. These do not transfer to the byte-level instance; see Finding 1. |

**(ii) Verus.** `verify_proof` (`src/verify.rs:1341`) has two postconditions:

- Soundness: `out is Ok` implies every entry resolves under `resolver`, and
  `spec_verify_proof(*domain, abstract_peak_proof(proof, digests)) == Some(summary.root)`
  for the resolved `digests`; the summary echoes `author`, `seq_id`,
  `height`, `unwritten`, `seed_mode`.
- Completeness: if every entry resolves and
  `spec_verify_proof(*domain, abstract_peak_proof(proof, digests)) is Some`,
  then `out is Ok`.

**(iii) The link needed.** On corresponding inputs,
`verifyProofDetail ops domain p resolve` returns `some (root, _)` exactly
when `spec_verify_proof(domain, P)` returns `Some(root)`, with the same
`root`. Section 3 establishes this, definition by definition.

**(iv) Corresponding inputs.** The representation map below. Verus values
embed into Lean values; every Lean value outside the image of the embedding is
rejected by `verifyProofDetail` (shown in the "Bounds" rows), so it suffices to
compare on the image.

*Proof record.* Lean `PeakProof PubKey SeqId Seed Hash DigestRef Sig`
(`Impl/Proof.lean:293`) and Verus `AbstractPeakProof` (`src/spec.rs:21`):

| Lean field | Verus field | Map | Bounds |
| --- | --- | --- | --- |
| `author : PubKey` | `author : PublicKey` | `PublicKey(b) ↦ b` | — |
| `seqId : SeqId` | `seq_id : SequenceId` | `SequenceId(b) ↦ b` | — |
| `height : Nat` | `height : u8` | `h ↦ h as nat` | Lean `height ≥ 64` is rejected by both. |
| `unwritten : Nat` | `unwritten : u64` | `u ↦ u as nat` | Lean requires `unwritten < 2^height ≤ 2^63`, so a Lean value `≥ 2^64` is rejected. |
| `pad : Option Seed` | `pad : Option<Seed>` | `Seed(b) ↦ b` | — |
| `firstHidden : Bool` | `first_hidden : bool` | identity | — |
| `runLengths : List Nat` | `run_lengths : Seq<u64>` | elementwise `as nat` | Lean requires the sum to be `2^height − unwritten ≤ 2^63`, so an element `≥ 2^64` is rejected. |
| `seedMode : SeedMode` | `seed_mode : SeedMode` | `revealed ↔ Revealed`, `prefix ↔ Prefix`, `looseStep ↔ LooseStep` | — |
| `seeds : List Seed` | `seeds : Seq<Seed>` | elementwise | — |
| `hashes : List Hash` | `hashes : Seq<NodeHash>` | elementwise `NodeHash(b) ↦ b` | — |
| `entries : List DigestRef` together with `resolve : DigestRef → Digest` | `digests : Seq<Digest>` | `digests = entries.map resolve` | See 3.26 for entries that do not resolve. |
| `signature : Sig` | `signature : Signature` | `Signature(b) ↦ b` | — |

*Scalars.* Lean `Nat` heights and positions correspond to Verus `u8` heights,
`u64` positions and `nat` spec arithmetic. Every height that reaches a hash
or a `Block` is `< 64` and every position is `≤ 2^63` (section 3.3), so the
`as u8` / `as u64` casts on the Verus side are exact on every reachable
value.

*Crypto operations.* Lean leaves the primitives abstract as fields of
`CryptoOps` (`Impl/Proof.lean:17`). The instance that corresponds to the Verus
specification is:

| `CryptoOps` field | Verus spec fn | Argument order and hashed bytes |
| --- | --- | --- |
| `hashLeaf d s sid` | `spec_hash_leaf(d, s, sid)` | `K_LEAF`, `digest ‖ salt ‖ seq_id` |
| `hashNode l r` | `spec_hash_node(l, r)` | `K_NODE`, `left ‖ right` |
| `hashUnwritten pad h p` | `spec_hash_unwritten(pad, h as u8, p as u64)` | `K_UNWRITTEN`, `pad ‖ BE1(h) ‖ BE8(p)` |
| `hashSign dom root sid h` | `spec_hash_sign(dom, root, sid, h as u8)` | key `dom.0`, `root ‖ seq_id ‖ BE1(h)`; result is `[u8; 32]`, which Lean types as `Hash` |
| `ggmLeft s sid h p` | `spec_ggm_left(s, sid, h as u8, p as u64)` | `K_GGM_L`, `seed ‖ seq_id ‖ BE1(h) ‖ BE8(p)`, first 16 bytes |
| `ggmRight s sid h p` | `spec_ggm_right(s, sid, h as u8, p as u64)` | `K_GGM_R`, same layout, first 16 bytes |
| `validPub pk` | `valid_public_key(pk.0)` | uninterpreted |
| `verify pk m sig` | `valid_signature(pk.0, m@, sig.0)` | uninterpreted; `m` is the 32-byte signing message |
| `hashPad k n` | `spec_hash_pad(k, n as u64)` | not used by the verifier |
| `hashSeq k` | `spec_hash_seq(k)` | not used by the verifier |
| `pubOf`, `sign` | none | signing is outside the Verus specification |

The Lean type parameters are instantiated as `Digest := [u8; 32]`,
`Hash := [u8; 32]`, `Seed := [u8; 16]`, `SeqId := [u8; 16]`,
`PubKey := [u8; 32]`, `Sig := [u8; 64]`, `Domain := [u8; 32]`.

*Results.*

| Lean | Verus | Relation |
| --- | --- | --- |
| `verifyProofDetail ops domain p resolve : Option (Hash × List (Nat × DigestRef × Seed))` | `spec_verify_proof(domain, P) : Option<NodeHash>` | `(verifyProofDetail …).map Prod.fst = spec_verify_proof(…)` under the map. The Lean second component (revealed index, entry, salt) has no counterpart in `spec_verify_proof`; see 3.27. |
| `verifyProof ops domain p resolve : Bool` | `peak_proof_accepted(domain, P) : bool` | equal |
| `(twinPeaksScheme ops).verify domain p : Option (PubKey × List Commit)` | `verify_proof` returning a `Verified` token | Lean returns `(p.author, entries in order)`; Verus returns the root and echoes `author`. On an accepted proof every entry is consumed, in order, so the Lean commit list is `proof.entries`, which the Verus caller already holds. |

## 3. Definition-by-definition comparison

Ordered bottom-up. Each subsection quotes the Lean definition, then the Verus
one. "Lean" paths are relative to `lean/TwinPeaks/`.

### 3.1 Blocks and powers of two

- Lean: `Peak`, `Peak.size`, `Peak.endExcl` (`Impl/Blocks.lean:9`, `:16`, `:18`).
- Verus: `Block` (`src/block.rs:52`), `pow2`, `block_size`, `block_end_excl`,
  `block_subset` (`src/verus_proofs/block.rs:9`, `:84`, `:88`, `:92`).
- `design/spec.md` §1 (glossary), §3.2.

<!-- excerpt: lean/TwinPeaks/Impl/Blocks.lean -->
```lean
structure Peak where
  h : Nat
  p : Nat
  deriving DecidableEq, Repr
-- …
def size (b : Peak) : Nat := 2 ^ b.h

def endExcl (b : Peak) : Nat := b.p + b.size
```

<!-- excerpt: src/block.rs -->
```rust
pub struct Block {
    /// Binary subtree height (`0` for a single leaf, `height < 64` for valid blocks).
    pub height: u8,
    /// Inclusive starting leaf index, aligned to a multiple of `2^height`.
    pub start: u64,
}
```

<!-- excerpt: src/verus_proofs/block.rs -->
```rust
pub open spec fn pow2(h: nat) -> nat
    decreases h,
{
    if h == 0 { 1 } else { 2 * pow2((h - 1) as nat) }
}
// …
pub open spec fn block_size(blk: Block) -> nat {
    pow2(blk.height as nat)
}

pub open spec fn block_end_excl(blk: Block) -> nat {
    (blk.start as nat) + block_size(blk)
}

pub open spec fn block_subset(sub: Block, anc: Block) -> bool {
    (anc.start as nat) <= (sub.start as nat) && block_end_excl(sub) <= block_end_excl(anc)
}
```

Same because: `Peak.h`/`Peak.p` are `Block.height`/`Block.start`; `pow2 h`
is `2 ^ h` (same recursion as `Nat.pow` on base 2); `size`/`block_size` and
`endExcl`/`block_end_excl` are the same expressions. `block_subset` is the
last two conjuncts of the containment test that Lean inlines in
`deriveFromCover` (3.19).

Differences:
- Lean fields are `Nat`; Verus fields are `u8` / `u64`. Every `Block` built in
  the verifier's closure has `height < 64` and `start ≤ 2^63` (3.3).
- Lean `Peak.SubsetOf` (`Impl/Blocks.lean:24`) states the same condition as
  `block_subset` but is not used by `verifyProof`; Verus `block_valid` is not
  used by `spec_verify_proof`. Both are outside the closures.

Verdict: **Identical up to representation.**

### 3.2 Step height

- Lean: `stepHeight` (`Impl/Blocks.lean:33`).
- Verus: `spec_step_height` (`src/verus_proofs/block.rs:97`).
- `design/spec.md` §3.2 (`cover`, the `min(ctz(pos), floor_log2(left))` step).

<!-- excerpt: lean/TwinPeaks/Impl/Blocks.lean -->
```lean
def stepHeight (pos rem : Nat) : Nat :=
  if rem < 2 then 0
  else if pos % 2 == 0 then 1 + stepHeight (pos / 2) (rem / 2)
  else 0
termination_by rem
```

<!-- excerpt: src/verus_proofs/block.rs -->
```rust
pub open spec fn spec_step_height(pos: nat, rem: nat) -> nat
    decreases rem,
{
    if rem < 2 {
        0
    } else if pos % 2 == 0 {
        1 + spec_step_height(pos / 2, rem / 2)
    } else {
        0
    }
}
```

Same because: clause for clause identical; both recurse on `rem`.

Differences:
- `design/spec.md` §3.2 writes the step as
  `min(if pos == 0 { 63 } else { ctz(pos) }, floor_log2(left))`. Neither
  side caps at 63 for `pos = 0`; for `left < 2^64` (which §3.2 requires)
  `floor_log2(left) ≤ 63`, so all three agree on that domain.

Verdict: **Identical up to representation.**

### 3.3 Minimal aligned cover

- Lean: `cover` (`Impl/Blocks.lean:90`).
- Verus: `spec_cover` (`src/verus_proofs/block.rs:171`).
- `design/spec.md` §3.2.

<!-- excerpt: lean/TwinPeaks/Impl/Blocks.lean -->
```lean
def cover (pos rem : Nat) : List Peak :=
  if rem = 0 then []
  else
    let h := stepHeight pos rem
    ⟨h, pos⟩ :: cover (pos + 2 ^ h) (rem - 2 ^ h)
termination_by rem
decreasing_by
  exact Nat.sub_lt (by omega) (Nat.two_pow_pos _)
```

<!-- excerpt: src/verus_proofs/block.rs -->
```rust
pub open spec fn spec_cover(pos: nat, rem: nat) -> Seq<Block>
    decreases rem,
{
    if rem == 0 {
        Seq::empty()
    } else {
        let h = spec_step_height(pos, rem);
        let step = pow2(h);
        if step == 0 || step > rem {
            Seq::empty()
        } else {
            seq![Block { height: h as u8, start: pos as u64 }]
                + spec_cover(pos + step, (rem - step) as nat)
        }
    }
}
```

Same because: `rem = 0` gives the empty list on both sides; otherwise both
emit `(stepHeight pos rem, pos)` and recurse on `(pos + 2^h, rem − 2^h)`.

Differences:
- Verus has an extra guard `step == 0 || step > rem` returning the empty
  sequence. For `rem ≥ 1`, `1 ≤ 2^stepHeight(pos, rem) ≤ rem` (the defining
  property of `stepHeight`: it only increments while `rem ≥ 2` and then
  recurses on `rem / 2`), so the guard is never true.
- Verus casts `h as u8` and `pos as u64`. In the closure `cover` is called
  with `pos + rem ≤ 2^height ≤ 2^63` (runs: `pos + c ≤ s ≤ 2^63`; padding:
  `cover(s, unwritten)` ends at `2^height`; `peaks(s)` starts at 0). Then
  `pos < 2^64` and `h ≤ floor_log2(rem) ≤ 63`, so the casts are exact.
- `List` vs `Seq`; cons vs `seq![…] +`.

Verdict: **Equivalent (argument needed: the guard is unreachable and the
casts are exact for `pos + rem ≤ 2^63`; both are stated above).**

### 3.4 Peaks

- Lean: `peaks` (`Impl/Blocks.lean:100`).
- Verus: `spec_peaks` (`src/verus_proofs/block.rs:189`).
- `design/spec.md` §1, §3.4, §5 step 4.

<!-- excerpt: lean/TwinPeaks/Impl/Blocks.lean -->
```lean
def peaks (n : Nat) : List Peak := cover 0 n
```

<!-- excerpt: src/verus_proofs/block.rs -->
```rust
pub open spec fn spec_peaks(n: nat) -> Seq<Block> {
    spec_cover(0, n)
}
```

Same because: both are `cover 0 n`.

Differences: none beyond 3.3.

Verdict: **Identical up to representation.**

### 3.5 Tree height

- Lean: `treeHeight` (`Impl/Blocks.lean:588`).
- Verus: `spec_tree_height` (`src/verus_proofs/block.rs:589`).
- `design/spec.md` §3.3 (`tree_height`), §5 step 2.

<!-- excerpt: lean/TwinPeaks/Impl/Blocks.lean -->
```lean
def treeHeight (n : Nat) : Nat :=
  if n ≤ 1 then 0 else 1 + treeHeight ((n + 1) / 2)
termination_by n
decreasing_by omega
```

<!-- excerpt: src/verus_proofs/block.rs -->
```rust
pub open spec fn spec_tree_height(n: nat) -> nat
    decreases n,
{
    if n <= 1 {
        0
    } else {
        1 + spec_tree_height(((n + 1) / 2) as nat)
    }
}
```

Same because: clause for clause identical.

Differences: none.

Verdict: **Identical up to representation.**

### 3.6 Step block

- Lean: `stepBlock` (`Impl/Blocks.lean:640`).
- Verus: `spec_step_block` (`src/verus_proofs/block.rs:662`).
- `design/spec.md` §4.1 (`step_block(n) = (ctz(n), n − 2^ctz(n))`), §5 step 4.

<!-- excerpt: lean/TwinPeaks/Impl/Blocks.lean -->
```lean
def stepBlock (n : Nat) : Peak :=
  let h := stepHeight n n
  ⟨h, n - 2 ^ h⟩
```

<!-- excerpt: src/verus_proofs/block.rs -->
```rust
pub open spec fn spec_step_block(n: nat) -> Block {
    let h = spec_step_height(n, n);
    Block { height: h as u8, start: (n - pow2(h)) as u64 }
}
```

Same because: same height `stepHeight n n`, same start `n − 2^h`.

Differences:
- Lean `n - 2 ^ h` is truncated `Nat` subtraction; Verus `n - pow2(h)` is
  `int` subtraction then `as u64`. The verifier calls it only with
  `1 ≤ n ≤ 2^63`, where `2^h ≤ n` (3.3), so both are the exact difference.

Verdict: **Identical up to representation.**

### 3.7 Cryptographic primitives

- Lean: `CryptoOps` (`Impl/Proof.lean:17`). The fields are parameters.
- Verus: `spec_hash_leaf`, `spec_hash_node`, `spec_hash_unwritten`,
  `spec_hash_sign`, `spec_ggm_msg`, `spec_ggm_left`, `spec_ggm_right`,
  `spec_be8`, `spec_first16` (`src/domain.rs:125`–`:187`; also
  `spec_hash_pad`, `spec_hash_seq`, outside the verifier closure), the key
  constants `K_*` and `Domain` (`src/domain.rs`), and the uninterpreted
  `keyed_digest` (`src/trusted/blake3_boundary.rs:10`), `valid_public_key`,
  `valid_signature` (`src/trusted/ed25519_boundary.rs:10`, `:11`).
- `design/spec.md` §2.1, §2.2, §3.2, §3.3, §3.4.

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
structure CryptoOps (Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type) where
  hashLeaf      : Digest → Seed → SeqId → Hash
  hashNode      : Hash → Hash → Hash
  hashUnwritten : Seed → Nat → Nat → Hash
  hashPad       : Seed → Nat → Seed
  hashSign      : Domain → Hash → SeqId → Nat → Hash
  hashSeq       : Seed → SeqId
  ggmLeft       : Seed → SeqId → Nat → Nat → Seed
  ggmRight      : Seed → SeqId → Nat → Nat → Seed
  pubOf         : PrivKey → PubKey
  validPub      : PubKey → Bool
  sign          : PrivKey → Hash → Sig
  verify        : PubKey → Hash → Sig → Bool
```

<!-- excerpt: src/domain.rs -->
```rust
pub open spec fn spec_be8(x: u64) -> Seq<u8> {
    seq![
        ((x >> 56u64) & 0xffu64) as u8,
        ((x >> 48u64) & 0xffu64) as u8,
        ((x >> 40u64) & 0xffu64) as u8,
        ((x >> 32u64) & 0xffu64) as u8,
        ((x >> 24u64) & 0xffu64) as u8,
        ((x >> 16u64) & 0xffu64) as u8,
        ((x >> 8u64) & 0xffu64) as u8,
        (x & 0xffu64) as u8,
    ]
}

pub open spec fn spec_first16(x: [u8; 32]) -> [u8; 16] {
    [
        x[0], x[1], x[2], x[3], x[4], x[5], x[6], x[7],
        x[8], x[9], x[10], x[11], x[12], x[13], x[14], x[15],
    ]
}

pub open spec fn spec_hash_leaf(digest: Digest, salt: Seed, seq_id: SequenceId) -> NodeHash {
    NodeHash(keyed_digest(K_LEAF, digest.0@ + salt.0@ + seq_id.0@))
}

pub open spec fn spec_hash_node(left: NodeHash, right: NodeHash) -> NodeHash {
    NodeHash(keyed_digest(K_NODE, left.0@ + right.0@))
}
// …
pub open spec fn spec_hash_unwritten(pad: Seed, h: u8, p: u64) -> NodeHash {
    NodeHash(keyed_digest(K_UNWRITTEN, pad.0@ + seq![h] + spec_be8(p)))
}
// …
pub open spec fn spec_hash_sign(
    domain: Domain,
    root: NodeHash,
    seq_id: SequenceId,
    height: u8,
) -> [u8; 32] {
    keyed_digest(domain.0, root.0@ + seq_id.0@ + seq![height])
}
// …
pub open spec fn spec_ggm_msg(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seq<u8> {
    seed.0@ + seq_id.0@ + seq![child_h] + spec_be8(child_p)
}

pub open spec fn spec_ggm_left(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_L, spec_ggm_msg(seed, seq_id, child_h, child_p))))
}

pub open spec fn spec_ggm_right(seed: Seed, seq_id: SequenceId, child_h: u8, child_p: u64) -> Seed {
    Seed(spec_first16(keyed_digest(K_GGM_R, spec_ggm_msg(seed, seq_id, child_h, child_p))))
}
```

<!-- excerpt: src/trusted/blake3_boundary.rs -->
```rust
pub uninterp spec fn keyed_digest(key: [u8; 32], msg: Seq<u8>) -> [u8; 32];
```

<!-- excerpt: src/trusted/ed25519_boundary.rs -->
```rust
pub uninterp spec fn valid_public_key(bytes: [u8; 32]) -> bool;
pub uninterp spec fn valid_signature(author: [u8; 32], message: Seq<u8>, signature: [u8; 64]) -> bool;
```

Same because: the instance in section 2 (iv) defines each Lean field as the
Verus function with the same argument order. Lean never looks inside a field,
so any Verus definition is an admissible instance.

Differences:
- Lean is abstract over the primitives; Verus fixes the keys and byte
  layouts on top of one uninterpreted `keyed_digest`. The layouts match
  `design/spec.md` §2.2 table row by row (`K_LEAF`, `K_NODE`, `K_UNWRITTEN`,
  `K_SIGN(D)` = `domain.0`, `K_GGM_L`, `K_GGM_R`). Below the field level
  (`spec_be8`, `spec_first16`, `spec_ggm_msg`, `keyed_digest`, the constants)
  there is nothing to compare: the Lean model has no counterpart.
- Lean heights and positions are `Nat`; the byte encodings are `BE1` and
  `BE8`. The instance must cast (`h as u8`, `p as u64`). Exact on every
  reachable argument (section 2 (iv)), but see Finding 5 for what this does
  to the Lean hypotheses on `ops`.
- Lean `hashSign` returns `Hash`, the type of node hashes; Verus returns a
  bare `[u8; 32]`, not a `NodeHash`. With `Hash := [u8; 32]` this is the same
  value.
- `CollisionResistant`, `EufCma`, `LawfulCrypto` are hypotheses on Lean
  theorems, not definitions; Verus assumes nothing about the primitives.

Verdict: **Identical up to representation** (the instance is defined by
section 2 (iv)).

### 3.8 GGM sub-seed derivation

- Lean: `deriveSubseed` (`Impl/GGM.lean:11`).
- Verus: `spec_derive_subseed` (`src/verus_proofs/ggm.rs:14`).
- `design/spec.md` §3.2 (`derive_subseed`).

<!-- excerpt: lean/TwinPeaks/Impl/GGM.lean -->
```lean
def deriveSubseed {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (hAnc pAnc : Nat) (sAnc : Seed) (hSub pSub : Nat) : Seed :=
  if hAnc ≤ hSub then sAnc
  else
    let c := hAnc - 1
    let mid := pAnc + 2 ^ c
    if pSub < mid then
      deriveSubseed ggmLeft ggmRight sid c pAnc (ggmLeft sAnc sid c pAnc) hSub pSub
    else
      deriveSubseed ggmLeft ggmRight sid c mid (ggmRight sAnc sid c mid) hSub pSub
termination_by hAnc - hSub
```

<!-- excerpt: src/verus_proofs/ggm.rs -->
```rust
pub open spec fn spec_derive_subseed(
    seq_id: SequenceId,
    h_anc: nat,
    p_anc: nat,
    s_anc: Seed,
    h_sub: nat,
    p_sub: nat,
) -> Seed
    decreases h_anc,
{
    if h_anc <= h_sub {
        s_anc
    } else {
        let c = (h_anc - 1) as nat;
        let mid = p_anc + pow2(c);
        if p_sub < mid {
            spec_derive_subseed(seq_id, c, p_anc, spec_ggm_left(s_anc, seq_id, c as u8, p_anc as u64), h_sub, p_sub)
        } else {
            spec_derive_subseed(seq_id, c, mid, spec_ggm_right(s_anc, seq_id, c as u8, mid as u64), h_sub, p_sub)
        }
    }
}
```

Same because: same base case `hAnc ≤ hSub`; same `c`, `mid`; left child
`(c, pAnc)` via `ggmLeft`, right child `(c, mid)` via `ggmRight`, with the
arguments `(seed, sid, c, position)` in the same order.

Differences:
- Lean passes `ggmLeft`/`ggmRight` as parameters; Verus calls the fixed spec
  functions (with the casts of the 3.7 instance).
- Termination measure `hAnc − hSub` vs `h_anc`. No effect on the value.

Verdict: **Identical up to representation.**

### 3.9 Block salt streaming

- Lean: `streamBlockSalts` (`Impl/GGM.lean:24`).
- Verus: `spec_stream_block_salts` (`src/verus_proofs/ggm.rs:38`).
- `design/spec.md` §3.2 (leaf salts of a block), §5 step 5.

<!-- excerpt: lean/TwinPeaks/Impl/GGM.lean -->
```lean
def streamBlockSalts {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId) :
    Nat → Nat → Seed → List Seed
  | 0, _, s => [s]
  | c + 1, p, s =>
    let mid := p + 2 ^ c
    streamBlockSalts ggmLeft ggmRight sid c p (ggmLeft s sid c p) ++
      streamBlockSalts ggmLeft ggmRight sid c mid (ggmRight s sid c mid)
```

<!-- excerpt: src/verus_proofs/ggm.rs -->
```rust
pub open spec fn spec_stream_block_salts(seq_id: SequenceId, h: nat, p: nat, s: Seed) -> Seq<Seed>
    decreases h,
{
    if h == 0 {
        seq![s]
    } else {
        let c = (h - 1) as nat;
        let mid = p + pow2(c);
        spec_stream_block_salts(seq_id, c, p, spec_ggm_left(s, seq_id, c as u8, p as u64))
            + spec_stream_block_salts(seq_id, c, mid, spec_ggm_right(s, seq_id, c as u8, mid as u64))
    }
}
```

Same because: height 0 yields `[s]`; height `c + 1` concatenates the left
child's stream then the right child's, with the same child seeds as 3.8.

Differences: pattern match on `c + 1` vs `h − 1`; `List ++` vs `Seq +`.

Verdict: **Identical up to representation.**

### 3.10 `push_and_merge`

- Lean: `pushAndMerge` (`Impl/Merkle.lean:88`).
- Verus: `spec_push_and_merge` (`src/verus_proofs/merkle.rs:14`).
- `design/spec.md` §3.5 (`push`).

<!-- excerpt: lean/TwinPeaks/Impl/Merkle.lean -->
```lean
def pushAndMerge {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Nat × Hash)) (h : Nat) (x : Hash) : List (Nat × Hash) :=
  match stack with
  | [] => [(h, x)]
  | (topH, left) :: rest =>
    if topH == h && h < 63 then
      pushAndMerge hashNode rest (h + 1) (hashNode left x)
    else
      (h, x) :: stack
```

<!-- excerpt: src/verus_proofs/merkle.rs -->
```rust
pub open spec fn spec_push_and_merge(
    stack: Seq<(u8, NodeHash)>,
    h: u8,
    x: NodeHash,
) -> Seq<(u8, NodeHash)>
    decreases stack.len(),
{
    if stack.len() == 0 {
        seq![(h, x)]
    } else {
        let top = stack.last();
        if top.0 == h && h < 63 {
            spec_push_and_merge(stack.drop_last(), (h + 1) as u8, spec_hash_node(top.1, x))
        } else {
            stack.push((h, x))
        }
    }
}
```

Same because: Lean's stack top is the list head; Verus's is `stack.last()`.
Under the reversal map (Lean list = reverse of Verus sequence) both: push
`(h, x)` onto an empty stack; if the top has height `h` and `h < 63`, pop
the top and recurse with `(h + 1, node(top_hash, x))` (older hash on the
left, as in §3.5); otherwise push. The branch structure and the guard are
the same. Because the merge branch needs `h < 63`, `h + 1 ≤ 63` and the
Verus `(h + 1) as u8` is exact. The recording variants have the same guard:
Lean `pushAndMergeTracked` (`Impl/Merkle.lean:406`, `topB.h == b.h && b.h < 63`)
and Verus `spec_push_and_merge_tracked` (`src/verus_proofs/merkle.rs`,
`top.0.height == blk.height && blk.height < 63`); both are outside the
verifier closure.

Differences: stack orientation only.

Relation to `design/spec.md` §3.5 and to the Rust exec code. §3.5's `push`
has two `require`s: `h < 63` before each merge, and fewer than 64 entries
before the append; a failed `require` rejects. The two formal definitions
have neither failure: where §3.5 rejects a merge they push, and they have
no entry limit. Verus states the failure condition separately as
`spec_push_and_merge_ok(stack, h)` (`src/verus_proofs/merkle.rs:93`): it is
false exactly when the merge loop reaches a top of height `h ≥ 63` equal to
the incoming height, or when the final append would be onto a stack of 64
or more entries, i.e. exactly when one of §3.5's `require`s fails. The
exec `MerkleStack::push_and_merge` (`src/merkle.rs:81`, `requires
height < 64`) ensures `out is Ok <==> spec_push_and_merge_ok(old, height)`
and, on `Ok`, a new stack equal to `spec_push_and_merge(old, height, hash)`;
it returns `Err(InvalidGeometry)` otherwise. So the exec code is §3.5, and
`spec_push_and_merge` is its total extension.

The verifier uses the fold only through "folds to": both
`spec_verify_proof` and `verifyProofDetail` accept only a final stack of
exactly one entry, at height `proof.height` (3.24). On every block sequence,
the formal fold ends in exactly one entry `(H, R)` if and only if §3.5's
`push` loop never fails a `require` and ends holding exactly `(H, R)`:
- Where no `require` fails, §3.5 and the formal fold compute the same stack.
- In both formal definitions an entry leaves the stack only by being popped
  as the top when the incoming height equals its height and is `< 63`.
  Hence (a) an entry of height `≥ 63` is never popped, and (b) if an entry
  `A` lies directly above an entry `E` with `A.h ≥ E.h`, then `E` is never
  popped again: `A` can only be popped into a merged entry of height
  `A.h + 1 > E.h`, which does not merge with `E` and is pushed above it.
- If §3.5's `h < 63` fails, the formal fold pushes a second entry of height
  `h ≥ 63` on top of one of the same height; by (a) neither is ever popped,
  so the fold ends with at least two entries.
- If §3.5's entry limit fails, the formal fold appends a 65th entry. A fold
  that ends with one entry has, before every push, a stack that is strictly
  decreasing in height from bottom to top (by (b)) with every height `≤ 62`
  (by (a): an entry of height `≥ 63` with anything pushed later above it is
  never removed), so at most 63 entries; the limit is never reached on such
  a fold, and a fold that reaches it does not end with one entry.
So `spec_verify_proof` / `verifyProofDetail` reject exactly where a
verifier implementing §3.5 literally would reject at the fold. On the
verifier's own inputs neither case arises at all: the blocks tile
`[0, 2^height)` with `height ≤ 63`, and Lean proves that such a tiling folds
to `[(height, root)]` (`validTiling_exists_eval`, `Impl/Merkle.lean:289`,
which now carries `height < 64`); Verus proves the corresponding fact for
the exec stack (`lemma_push_aligned`: pushing a block of height `h` onto a
strictly decreasing stack whose span is a multiple of `2^h` and at most
`2^63 − 2^h` satisfies `spec_push_and_merge_ok`). On the Verus side the
argument above is a proved lemma: `lemma_feed_single_ok`
(`src/verus_proofs/merkle.rs`) states that whenever `spec_feed_blocks` ends
as exactly one entry, every push along it satisfied
`spec_push_and_merge_ok`. Lean has no counterpart of that lemma; there the
argument remains on paper. `design/spec.md` §3.5 carries a non-normative note
to the same effect.

Verdict: **Identical up to representation.**

### 3.11 Fold

- Lean: `feedBlocks` (`Impl/Merkle.lean:99`).
- Verus: `spec_feed_blocks` (`src/verus_proofs/merkle.rs:34`).
- `design/spec.md` §3.5 ("folds to").

<!-- excerpt: lean/TwinPeaks/Impl/Merkle.lean -->
```lean
def feedBlocks {Hash : Type} (hashNode : Hash → Hash → Hash)
    (stack : List (Nat × Hash)) : List (Nat × Hash) → List (Nat × Hash)
  | [] => stack
  | (h, x) :: bs => feedBlocks hashNode (pushAndMerge hashNode stack h x) bs
```

<!-- excerpt: src/verus_proofs/merkle.rs -->
```rust
pub open spec fn spec_feed_blocks(
    stack: Seq<(u8, NodeHash)>,
    blocks: Seq<(u8, NodeHash)>,
) -> Seq<(u8, NodeHash)>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        stack
    } else {
        spec_feed_blocks(
            spec_push_and_merge(stack, blocks[0].0, blocks[0].1),
            blocks.skip(1),
        )
    }
}
```

Same because: left fold of `push_and_merge` over the blocks, in order.

Differences: stack orientation as in 3.10. A final stack of length 1 is the
same under reversal.

Verdict: **Identical up to representation.**

### 3.12 Proof record and seed mode

- Lean: `SeedMode`, `PeakProof` (`Impl/Proof.lean:285`, `:293`).
- Verus: `SeedMode` (`src/proof.rs:65`), `AbstractPeakProof`,
  `abstract_peak_proof` (`src/spec.rs:21`, `:37`), and the byte types in
  `src/types.rs`.
- `design/spec.md` §4.1.

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
inductive SeedMode where
  | revealed
  | prefix
  | looseStep
  deriving DecidableEq, Repr
-- …
structure PeakProof (PubKey SeqId Seed Hash DigestRef Sig : Type) where
  author      : PubKey
  seqId       : SeqId
  height      : Nat
  unwritten   : Nat
  pad         : Option Seed
  firstHidden : Bool
  runLengths  : List Nat
  seedMode    : SeedMode
  seeds       : List Seed
  hashes      : List Hash
  entries     : List DigestRef
  signature   : Sig
  deriving Repr
```

<!-- excerpt: src/proof.rs -->
```rust
pub enum SeedMode {
// …
    Revealed,
// …
    Prefix,
// …
    LooseStep,
}
```

<!-- excerpt: src/spec.rs -->
```rust
pub struct AbstractPeakProof {
    pub author: PublicKey,
    pub seq_id: SequenceId,
    pub height: u8,
    pub unwritten: u64,
    pub pad: Option<Seed>,
    pub first_hidden: bool,
    pub run_lengths: Seq<u64>,
    pub seed_mode: SeedMode,
    pub seeds: Seq<Seed>,
    pub hashes: Seq<NodeHash>,
    pub digests: Seq<Digest>,
    pub signature: Signature,
}

/// Project a concrete `PeakProof<R>` and its resolved `digests` into an `AbstractPeakProof`.
pub open spec fn abstract_peak_proof<R>(
    proof: &PeakProof<R>,
    digests: Seq<Digest>,
) -> AbstractPeakProof {
    AbstractPeakProof {
        author: proof.author,
        seq_id: proof.seq_id,
        height: proof.height,
        unwritten: proof.unwritten,
        pad: proof.pad,
        first_hidden: proof.first_hidden,
        run_lengths: proof.run_lengths@,
        seed_mode: proof.seed_mode,
        seeds: proof.seeds@,
        hashes: proof.hashes@,
        digests,
        signature: proof.signature,
    }
}
```

<!-- excerpt: src/types.rs -->
```rust
pub struct Digest(pub [u8; 32]);
// …
pub struct NodeHash(pub [u8; 32]);
// …
pub struct PublicKey(pub [u8; 32]);
// …
pub struct Signature(pub [u8; 64]);
// …
pub struct SequenceId(pub [u8; 16]);
// …
pub struct Seed(pub [u8; 16]);
```

Same because: field for field, in the same order (table in section 2 (iv)).
`abstract_peak_proof` copies every field of the concrete `PeakProof<R>`
except `entries`, which it replaces by the resolved `digests`.

Differences:
- Lean keeps `entries : List DigestRef` and resolves inside `parseRuns`;
  Verus resolves before the specification (3.26).
- Lean numeric fields are `Nat`; Verus `u8`/`u64` (bounds in section 2 (iv)).

Verdict: **Identical up to representation.**

### 3.13 Tree bounds and span

- Lean: inline in `headerChecksOk` and `wideCoverForProof` (quoted in 3.15):
  `decide (proof.height < 64) && decide (proof.unwritten < 2 ^ proof.height)`
  and `2 ^ proof.height - proof.unwritten`.
- Verus: `spec_tree_bounds`, `spec_leaf_span` (`src/proof.rs:160`, `:165`).
- `design/spec.md` §4.1 (span), §5 step 2.

<!-- excerpt: src/proof.rs -->
```rust
pub open spec fn spec_tree_bounds(height: u8, unwritten: u64) -> bool {
    height < 64 && (unwritten as nat) < pow2(height as nat)
}

/// Leaf span `2^height - unwritten` (meaningful when `spec_tree_bounds`).
pub open spec fn spec_leaf_span(height: u8, unwritten: u64) -> nat {
    (pow2(height as nat) - (unwritten as nat)) as nat
}
```

Same because: same two comparisons; same span expression. Verus
`(… ) as nat` of an `int` difference is the truncated difference, like Lean
`Nat` subtraction; under the bounds it is exact and `≥ 1`.

Differences: Lean has no named definition.

Verdict: **Identical up to representation.**

### 3.14 Sum of run lengths

- Lean: `sumLengths` (`Impl/Proof.lean:318`).
- Verus: `spec_sum_runs` (`src/spec.rs:57`).
- `design/spec.md` §5 step 3.

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def sumLengths : List Nat → Nat
  | [] => 0
  | c :: cs => c + sumLengths cs
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_sum_runs(run_lengths: Seq<u64>) -> nat
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        0
    } else {
        (run_lengths[0] as nat) + spec_sum_runs(run_lengths.skip(1))
    }
}
```

Same because: same right fold of `+` from 0, without overflow on either side.

Differences: none beyond `List` vs `Seq`.

Verdict: **Identical up to representation.**

### 3.15 Header and seed-mode checks

- Lean: `headerChecksOk` (`Impl/Proof.lean:618`) and the validating half of
  `wideCoverForProof` (`Impl/Proof.lean:669`).
- Verus: `spec_header_valid` (`src/spec.rs:126`).
- `design/spec.md` §5 steps 1–4.

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def headerChecksOk {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) : Bool :=
  ops.validPub proof.author &&
  decide (proof.height < 64) &&
  decide (proof.unwritten < 2 ^ proof.height) &&
  (proof.height == treeHeight (2 ^ proof.height - proof.unwritten)) &&
  !proof.runLengths.isEmpty &&
  proof.runLengths.all (fun c => decide (1 ≤ c)) &&
  (sumLengths proof.runLengths == 2 ^ proof.height - proof.unwritten) &&
  !proof.entries.isEmpty &&
  (proof.pad.isSome == (proof.unwritten != 0))
```

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def wideCoverForProof {PubKey SeqId Seed Hash DigestRef Sig : Type}
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig) :
    Option (Option (List (Peak × Seed)) × List Seed) :=
  let n := 2 ^ proof.height - proof.unwritten
  match proof.seedMode with
  | .revealed => some (none, proof.seeds)
  | .prefix =>
    let pks := peaks n
    if proof.seeds.length == pks.length then
      some (some (pks.zip proof.seeds), [])
    else none
  | .looseStep =>
    match proof.seeds with
    | [sStep] =>
      if proof.entries.length == 1 &&
         (if n == 1 then
            !proof.firstHidden && proof.runLengths == [1] && proof.hashes.isEmpty
          else
            proof.firstHidden && proof.runLengths == [n - 1, 1]) then
        some (some [(stepBlock n, sStep)], [])
      else none
    | _ => none
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_header_valid(proof: AbstractPeakProof) -> bool {
    &&& valid_public_key(proof.author.0)
    &&& spec_tree_bounds(proof.height, proof.unwritten)
    &&& proof.height as nat == spec_tree_height(spec_leaf_span(proof.height, proof.unwritten))
    &&& (proof.pad is Some <==> proof.unwritten > 0)
    &&& ({
        let n = spec_leaf_span(proof.height, proof.unwritten);
        &&& proof.run_lengths.len() >= 1
        &&& (forall|i: int| 0 <= i < proof.run_lengths.len() ==> proof.run_lengths[i] >= 1)
        &&& spec_sum_runs(proof.run_lengths) == n
        &&& proof.digests.len() >= 1
        &&& proof.digests.len() == spec_revealed_total(proof.first_hidden, proof.run_lengths)
        &&& match proof.seed_mode {
            SeedMode::Revealed => true,
            SeedMode::Prefix => proof.seeds.len() == spec_peaks(n).len(),
            SeedMode::LooseStep => {
                &&& proof.seeds.len() == 1
                &&& proof.digests.len() == 1
                &&& if n == 1 {
                    !proof.first_hidden
                        && proof.run_lengths.len() == 1
                        && proof.run_lengths[0] == 1u64
                        && proof.hashes.len() == 0
                } else {
                    proof.first_hidden
                        && proof.run_lengths.len() == 2
                        && proof.run_lengths[0] as nat == n - 1
                        && proof.run_lengths[1] == 1u64
                }
            }
        }
    })
}
```

Same because, conjunct by conjunct (Lean → Verus):

| Lean | Verus | §5 step |
| --- | --- | --- |
| `ops.validPub proof.author` | `valid_public_key(proof.author.0)` | 1 |
| `height < 64`, `unwritten < 2 ^ height` | `spec_tree_bounds(…)` | 2 |
| `height == treeHeight (2 ^ height - unwritten)` | `height as nat == spec_tree_height(spec_leaf_span(…))` | 2 |
| `pad.isSome == (unwritten != 0)` | `pad is Some <==> unwritten > 0` | 2 |
| `!runLengths.isEmpty` | `run_lengths.len() >= 1` | 3 |
| `runLengths.all (1 ≤ ·)` | `forall i, run_lengths[i] >= 1` | 3 |
| `sumLengths runLengths == 2 ^ height - unwritten` | `spec_sum_runs(run_lengths) == n` | 3 |
| `!entries.isEmpty` | `digests.len() >= 1` | 3 |
| (none: enforced by `parseRuns` and the remainder check) | `digests.len() == spec_revealed_total(…)` | 3 |
| `.revealed => some …` (no check) | `Revealed => true` | 4 |
| `.prefix`: `seeds.length == (peaks n).length` | `Prefix => seeds.len() == spec_peaks(n).len()` | 4 |
| `.looseStep`: `seeds = [sStep]` | `seeds.len() == 1` | 4 |
| `.looseStep`: `entries.length == 1` | `digests.len() == 1` | 4 |
| `.looseStep`, `n == 1`: `!firstHidden && runLengths == [1] && hashes.isEmpty` | same three conjuncts | 4 |
| `.looseStep`, else: `firstHidden && runLengths == [n - 1, 1]` | `first_hidden && len == 2 && run_lengths[0] == n - 1 && run_lengths[1] == 1` | 4 |

Differences:
- Distribution: Verus puts every check of steps 1–4 in one predicate; Lean
  splits them between `headerChecksOk` (steps 1–3) and `wideCoverForProof`
  (step 4), which `verifyProofDetail` evaluates in sequence. Both return
  plain rejection without error detail, so the order of checks does not
  matter.
- `digests.len() == spec_revealed_total(…)` has no Lean conjunct. Argument:
  Lean `parseRuns` takes exactly `c` entries from each revealed run (failing
  if fewer remain) and `verifyProofDetail` rejects a non-empty `remEntries`.
  So Lean rejects exactly when the entry count differs from the revealed
  total, as Verus does. Verus also re-checks the same count through
  `spec_parse_runs` and the `rd.len() != 0` check, so its header conjunct is
  redundant on its own side.
- `n - 1`: Lean `Nat`, Verus `int`; `n ≥ 1` under the bounds, so equal.
- Lean `n == 1` is evaluated after `headerChecksOk`, so `n ≥ 1` there too.

Verdict: **Equivalent (argument needed: the revealed-total conjunct is
enforced on the Lean side by `parseRuns` plus the `remEntries` check;
argument above).**

### 3.16 Revealed total

- Lean: none.
- Verus: `spec_revealed_total` (`src/spec.rs:67`).
- `design/spec.md` §5 step 3 ("`entries.len()` equal to the total revealed length").

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_revealed_total(is_hidden: bool, run_lengths: Seq<u64>) -> nat
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        0
    } else {
        let cur: nat = if is_hidden { 0 } else { run_lengths[0] as nat };
        cur + spec_revealed_total(!is_hidden, run_lengths.skip(1))
    }
}
```

Used only by the conjunct discussed in 3.15.

Verdict: **No counterpart** (the check it supports is enforced in Lean by
other means; see 3.15).

### 3.17 Covering seeds and initial seeds

- Lean: the value returned by `wideCoverForProof` (quoted in 3.15):
  `(wideCover, initSeeds)`.
- Verus: `spec_covering_seeds` (`src/spec.rs:189`) and the `init_seeds`
  binding in `spec_verify_proof` (quoted in 3.24).
- `design/spec.md` §5 step 4.

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_covering_seeds(proof: AbstractPeakProof) -> Option<(Seq<Block>, Seq<Seed>)> {
    let n = spec_leaf_span(proof.height, proof.unwritten);
    match proof.seed_mode {
        SeedMode::Revealed => None,
        SeedMode::Prefix => Some((spec_peaks(n), proof.seeds)),
        SeedMode::LooseStep => Some((seq![spec_step_block(n)], proof.seeds)),
    }
}
```

Same because, by mode (Lean `(wideCover, initSeeds)` → Verus
`(covering_seeds, init_seeds)`):

| Mode | Lean | Verus |
| --- | --- | --- |
| `revealed` | `(none, proof.seeds)` | `(None, proof.seeds)` |
| `prefix` | `(some ((peaks n).zip seeds), [])` | `(Some((spec_peaks(n), seeds)), empty)` |
| `looseStep` | `(some [(stepBlock n, sStep)], [])` with `seeds = [sStep]` | `(Some((seq![spec_step_block(n)], seeds)), empty)` with `seeds.len() == 1` |

Differences:
- Lean pairs blocks with seeds in one list (`zip`); Verus keeps two parallel
  sequences. In `prefix` mode the lengths are equal (3.15), so `zip` loses
  nothing; in `looseStep` both have one element.

Verdict: **Identical up to representation.**

### 3.18 Run representation

- Lean: `expandRuns` (`Impl/Proof.lean:314`).
- Verus: no definition; `spec_parse_runs` threads `is_hidden` and flips it
  per run (quoted in 3.22).
- `design/spec.md` §5 step 3 ("Runs alternate in kind, starting hidden iff
  `first_hidden`").

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def expandRuns : Bool → List Nat → List (Bool × Nat)
  | _, [] => []
  | isHid, c :: cs => (isHid, c) :: expandRuns (!isHid) cs
```

Same because: `parseRuns` on `expandRuns firstHidden runLengths` sees run
`i` with kind `firstHidden` xor (`i` odd); `spec_parse_runs` called with
`is_hidden = first_hidden` and `!is_hidden` on each recursive call sees the
same kind for run `i`.

Differences: Lean materialises the `(kind, length)` list; Verus carries the
kind as a parameter.

Verdict: **Identical up to representation.**

### 3.19 Seed of a block from covering seeds

- Lean: `deriveFromCover` (`Impl/Proof.lean:371`).
- Verus: `spec_derive_from_cover` (`src/spec.rs:161`), with `block_subset` (3.1).
- `design/spec.md` §5 step 5 ("require some pair `(B, s_B)` among them with
  `b` contained in `B`").

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def deriveFromCover {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (coverSeeds : List (Peak × Seed)) (target : Peak) : Option Seed :=
  match coverSeeds.find? (fun bs => decide (target.h ≤ bs.1.h ∧ bs.1.p ≤ target.p ∧ target.endExcl ≤ bs.1.endExcl)) with
  | some (anc, sAnc) => some (deriveSubseed ggmLeft ggmRight sid anc.h anc.p sAnc target.h target.p)
  | none => none
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_derive_from_cover(
    seq_id: SequenceId,
    cover_blocks: Seq<Block>,
    cover_seeds: Seq<Seed>,
    target: Block,
) -> Option<Seed>
    decreases cover_blocks.len(),
{
    if cover_blocks.len() == 0 || cover_seeds.len() == 0 {
        None
    } else {
        let anc = cover_blocks[0];
        if target.height <= anc.height && block_subset(target, anc) {
            Some(spec_derive_subseed(
                seq_id,
                anc.height as nat,
                anc.start as nat,
                cover_seeds[0],
                target.height as nat,
                target.start as nat,
            ))
        } else {
            spec_derive_from_cover(seq_id, cover_blocks.skip(1), cover_seeds.skip(1), target)
        }
    }
}
```

Same because: both take the first covering pair whose block contains the
target with height at least the target's (`find?` is first-match; Verus
recurses on the tail), and return `deriveSubseed` from that pair down to the
target; `None` if no pair matches. The containment test is the same three
conjuncts (`target.h ≤ anc.h`, `anc.p ≤ target.p`,
`target.endExcl ≤ anc.endExcl`).

Differences:
- Verus stops when either parallel sequence is exhausted; Lean iterates a
  zipped list, which stops at the shorter one. Same.
- The height conjunct is implied by the other two for aligned blocks; both
  sides keep it.

Verdict: **Identical up to representation.**

### 3.20 Block seeds and leaf salts of a revealed run

- Lean: `obtainBlockSeeds`, `mapOption`, `expandBlockSeeds`
  (`Impl/Proof.lean:528`, `:485`, `:425`).
- Verus: `spec_block_salts_for_cover` (`src/spec.rs:200`).
- `design/spec.md` §5 step 5 (revealed run: obtain `s_b`; stream its salts).

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def obtainBlockSeeds {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId)
    (wideCover : Option (List (Peak × Seed)))
    (bs : List Peak) (seeds : List Seed) : Option (List Seed × List Seed) :=
  match wideCover with
  | some cov =>
    match mapOption (deriveFromCover ggmLeft ggmRight sid cov) bs with
    | some bSeeds => some (bSeeds, seeds)
    | none => none
  | none =>
    if seeds.length < bs.length then none
    else some (seeds.take bs.length, seeds.drop bs.length)
```

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def mapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, mapOption f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none
```

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def expandBlockSeeds {Seed SeqId : Type} (ggmLeft ggmRight : Seed → SeqId → Nat → Nat → Seed) (sid : SeqId) :
    List (Peak × Seed) → List Seed
  | [] => []
  | (b, s) :: rest =>
    streamBlockSalts ggmLeft ggmRight sid b.h b.p s ++ expandBlockSeeds ggmLeft ggmRight sid rest
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_block_salts_for_cover(
    seq_id: SequenceId,
    covering_seeds: Option<(Seq<Block>, Seq<Seed>)>,
    blocks: Seq<Block>,
    seeds: Seq<Seed>,
) -> Option<(Seq<Seed>, Seq<Seed>)>
    decreases blocks.len(),
{
    if blocks.len() == 0 {
        Some((Seq::empty(), seeds))
    } else {
        let b = blocks[0];
        match covering_seeds {
            Some((cov_blocks, cov_seeds)) => {
                match spec_derive_from_cover(seq_id, cov_blocks, cov_seeds, b) {
                    None => None,
                    Some(s_b) => match spec_block_salts_for_cover(seq_id, covering_seeds, blocks.skip(1), seeds) {
                        None => None,
                        Some((tail_salts, rem_seeds)) => Some((
                            spec_stream_block_salts(seq_id, b.height as nat, b.start as nat, s_b) + tail_salts,
                            rem_seeds,
                        )),
                    },
                }
            }
            None => {
                if seeds.len() == 0 {
                    None
                } else {
                    let s_b = seeds[0];
                    match spec_block_salts_for_cover(seq_id, covering_seeds, blocks.skip(1), seeds.skip(1)) {
                        None => None,
                        Some((tail_salts, rem_seeds)) => Some((
                            spec_stream_block_salts(seq_id, b.height as nat, b.start as nat, s_b) + tail_salts,
                            rem_seeds,
                        )),
                    }
                }
            }
        }
    }
}
```

Correspondence: Verus `spec_block_salts_for_cover(sid, cov, bs, seeds)`
equals, in Lean terms,
`(obtainBlockSeeds … cov bs seeds).map (fun (bSeeds, rem) => (expandBlockSeeds … (bs.zip bSeeds), rem))`
— Lean computes all block seeds first and then the salts (inside
`parseRuns`, 3.22); Verus does both per block.

Same because (by induction on `bs`):
- With covering seeds: Verus fails iff `spec_derive_from_cover` fails for
  some block, which is when `mapOption (deriveFromCover …) bs` fails; it
  returns the concatenated streams of each block with its derived seed,
  which is `expandBlockSeeds (bs.zip bSeeds)`; `seeds` is returned
  untouched on both sides.
- Without: Verus consumes one seed per block and fails when `seeds` runs
  out, i.e. iff `seeds.len() < bs.len()`; the seeds used are
  `seeds.take bs.len()` in order and the remainder is
  `seeds.drop bs.len()`, as in Lean.

Differences:
- Restructuring as above (derive-all-then-stream vs per block).
- `mapOption` evaluates `f x` and the tail before matching; no observable
  difference for total functions.

Verdict: **Equivalent (argument needed: the induction on `bs` above).**

### 3.21 Leaf blocks and hidden blocks

- Lean: `unitBlocks` (`Impl/Proof.lean:329`), applied in `parseRuns` to
  `leafHashes := pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2 sid)`,
  and `bs.zip curHashes` for hidden runs (both quoted in 3.22).
- Verus: `spec_leaf_blocks`, `spec_hidden_blocks` (`src/spec.rs:244`, `:255`).
- `design/spec.md` §5 step 5 (the `push` calls).

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def unitBlocks {α : Type} (pos : Nat) : List α → List (Peak × α)
  | [] => []
  | x :: xs => (⟨0, pos⟩, x) :: unitBlocks (pos + 1) xs
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_leaf_blocks(
    seq_id: SequenceId,
    digests: Seq<Digest>,
    salts: Seq<Seed>,
) -> Seq<(u8, NodeHash)>
    recommends digests.len() == salts.len(),
{
    Seq::new(digests.len(), |i: int| (0u8, spec_hash_leaf(digests[i], salts[i], seq_id)))
}

/// Pair hidden cover `blocks` with consumed `hashes` into `(h, x)` blocks.
pub open spec fn spec_hidden_blocks(blocks: Seq<Block>, hashes: Seq<NodeHash>) -> Seq<(u8, NodeHash)>
    recommends blocks.len() == hashes.len(),
{
    Seq::new(blocks.len(), |i: int| (blocks[i].height, hashes[i]))
}
```

Same because: a revealed run contributes, per leaf `i`, a height-0 block
with hash `hashLeaf(digest_i, salt_i, sid)` (same argument order); a hidden
run contributes, per cover block, `(block height, next hash)`. Lean carries
the block position (`Peak`) and drops it before the fold
(`allBlocks.map fun bh => (bh.1.h, bh.2)`, 3.24); Verus never carries it.

Differences:
- Positions are kept in Lean only (used by `revealed`, 3.27).
- `recommends` on Verus is not a check; `spec_parse_runs` calls both with
  equal lengths (3.22).

Verdict: **Identical up to representation.**

### 3.22 Run parsing

- Lean: `ParseResult`, `parseRuns` (`Impl/Proof.lean:562`, `:571`).
- Verus: `spec_parse_runs` (`src/spec.rs:274`).
- `design/spec.md` §5 step 5.

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
structure ParseResult (Hash DigestRef Seed : Type) where
  blocks        : List (Peak × Hash)
  revealed      : List (Nat × DigestRef × Seed)
  revealedCover : List (Peak × Seed)
  remSeeds      : List Seed
  remHashes     : List Hash
  remEntries    : List DigestRef

/-- Parse and hash all runs over `[0, n)` left-to-right (§5 Step 5). -/
def parseRuns {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig) (sid : SeqId)
    (resolve : DigestRef → Digest)
    (wideCover : Option (List (Peak × Seed)))
    (pos : Nat) :
    List (Bool × Nat) → List Seed → List Hash → List DigestRef →
      Option (ParseResult Hash DigestRef Seed)
  | [], seeds, hashes, entries =>
    some ⟨[], [], [], seeds, hashes, entries⟩
  | (true, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    if hashes.length < bs.length then none
    else
      let curHashes := hashes.take bs.length
      let remHashes := hashes.drop bs.length
      let curBlocks := bs.zip curHashes
      match parseRuns ops sid resolve wideCover (pos + c) rest seeds remHashes entries with
      | none => none
      | some tail =>
        some { tail with blocks := curBlocks ++ tail.blocks }
  | (false, c) :: rest, seeds, hashes, entries =>
    let bs := cover pos c
    match obtainBlockSeeds ops.ggmLeft ops.ggmRight sid wideCover bs seeds with
    | none => none
    | some (bSeeds, remSeeds) =>
      if entries.length < c then none
      else
        let curEntries := entries.take c
        let remEntries := entries.drop c
        let curCov := bs.zip bSeeds
        let salts := expandBlockSeeds ops.ggmLeft ops.ggmRight sid curCov
        let pairs := curEntries.zip salts
        let leafHashes := pairs.map (fun rs => ops.hashLeaf (resolve rs.1) rs.2 sid)
        let curBlocks := unitBlocks pos leafHashes
        let curRevealed := (unitBlocks pos pairs).map (fun x => (x.1.p, x.2.1, x.2.2))
        match parseRuns ops sid resolve wideCover (pos + c) rest remSeeds hashes remEntries with
        | none => none
        | some tail =>
          some {
            tail with
            blocks := curBlocks ++ tail.blocks
            revealed := curRevealed ++ tail.revealed
            revealedCover := curCov ++ tail.revealedCover
          }
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_parse_runs(
    seq_id: SequenceId,
    covering_seeds: Option<(Seq<Block>, Seq<Seed>)>,
    pos: nat,
    is_hidden: bool,
    run_lengths: Seq<u64>,
    seeds: Seq<Seed>,
    hashes: Seq<NodeHash>,
    digests: Seq<Digest>,
) -> Option<(Seq<(u8, NodeHash)>, Seq<Seed>, Seq<NodeHash>, Seq<Digest>)>
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        Some((Seq::empty(), seeds, hashes, digests))
    } else {
        let c = run_lengths[0] as nat;
        let bs = spec_cover(pos, c);
        if is_hidden {
            if hashes.len() < bs.len() {
                None
            } else {
                let cur_blocks = spec_hidden_blocks(bs, hashes.take(bs.len() as int));
                match spec_parse_runs(
                    seq_id, covering_seeds, pos + c, !is_hidden,
                    run_lengths.skip(1), seeds, hashes.skip(bs.len() as int), digests,
                ) {
                    None => None,
                    Some((tail_blocks, rs, rh, rd)) => Some((cur_blocks + tail_blocks, rs, rh, rd)),
                }
            }
        } else {
            match spec_block_salts_for_cover(seq_id, covering_seeds, bs, seeds) {
                None => None,
                Some((salts, rem_seeds)) => {
                    if digests.len() < c || salts.len() != c {
                        None
                    } else {
                        let cur_blocks = spec_leaf_blocks(seq_id, digests.take(c as int), salts);
                        match spec_parse_runs(
                            seq_id, covering_seeds, pos + c, !is_hidden,
                            run_lengths.skip(1), rem_seeds, hashes, digests.skip(c as int),
                        ) {
                            None => None,
                            Some((tail_blocks, rs, rh, rd)) => Some((cur_blocks + tail_blocks, rs, rh, rd)),
                        }
                    }
                }
            }
        }
    }
}
```

Same because, clause by clause:
- No runs: both return no blocks and the three remainders unchanged.
- Hidden run of length `c`: both take `bs = cover(pos, c)`, fail if fewer
  than `|bs|` hashes remain, pair `bs` with the next `|bs|` hashes (3.21),
  and recurse at `pos + c` with the hashes advanced and seeds and entries
  untouched.
- Revealed run of length `c`: both obtain block seeds and salts for `bs`
  (3.20), fail if fewer than `c` entries/digests remain, hash leaf `i` as
  `hashLeaf(digest_i, salt_i, sid)` (3.21), and recurse at `pos + c` with
  the remaining seeds and entries/digests and the hashes untouched.
- The output block list is the current run's blocks followed by the tail's,
  and the remainders are the tail's, on both sides.

Differences:
- Verus rejects if `salts.len() != c`; Lean has no such check and instead
  zips `curEntries` with `salts`, which would truncate. Argument: `salts` is
  the concatenated streams of the blocks of `cover(pos, c)`, whose sizes
  `2^h` sum to `c` (cover tiles `[pos, pos + c)`), and a block stream has
  length `2^h` (3.9). So `|salts| = c` always: the Verus check never fires
  and the Lean `zip` never truncates.
- Lean resolves `entries` with `resolve` at hashing time; Verus receives
  resolved `digests` (3.26).
- Lean additionally returns `revealed` (index, entry, salt) and
  `revealedCover` (block, seed) for each revealed run. These do not
  influence `blocks` or the remainders and so not the root. Verus has no
  counterpart in this function.
- `ParseResult` record vs a 4-tuple.

Verdict: **Equivalent (argument needed: `|salts| = c` for every revealed
run; argument above).**

### 3.23 Unwritten padding blocks

- Lean: `unwrittenBlocks` (`Impl/Proof.lean:694`).
- Verus: `spec_unwritten_blocks` (`src/spec.rs:263`), applied to
  `spec_cover(n, unwritten)` in `spec_verify_proof`.
- `design/spec.md` §3.3, §5 step 7.

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def unwrittenBlocks {Domain Digest Hash Seed SeqId PubKey PrivKey Sig : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (pad : Option Seed) (n unwritten : Nat) : List (Peak × Hash) :=
  match pad with
  | some s => (cover n unwritten).map (fun b => (b, ops.hashUnwritten s b.h b.p))
  | none => []
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_unwritten_blocks(pad: Option<Seed>, blocks: Seq<Block>) -> Seq<(u8, NodeHash)> {
    match pad {
        Some(p) => Seq::new(
            blocks.len(),
            |i: int| (blocks[i].height, spec_hash_unwritten(p, blocks[i].height, blocks[i].start)),
        ),
        None => Seq::empty(),
    }
}
```

Same because: with a pad, each block `(h, p)` of `cover(n, unwritten)` gets
`hashUnwritten(pad, h, p)`; without, nothing. `design/spec.md` §5 step 7
says "if `unwritten > 0`"; both sides key on the pad instead, and the
header check (3.15) makes `pad is Some` equivalent to `unwritten > 0`.

Differences: Lean takes `n unwritten` and builds the cover; Verus takes the
cover as an argument. Lean keeps the `Peak`; Verus only the height.

Verdict: **Identical up to representation.**

### 3.24 Stateless verification

- Lean: `verifyProofDetail` (`Impl/Proof.lean:805`).
- Verus: `spec_verify_proof` (`src/spec.rs:327`).
- `design/spec.md` §5 (all steps).

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def verifyProofDetail {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) :
    Option (Hash × List (Nat × DigestRef × Seed)) :=
  if !headerChecksOk ops proof then none
  else
    match wideCoverForProof proof with
    | none => none
    | some (wideCover, initSeeds) =>
      let n := 2 ^ proof.height - proof.unwritten
      let runs := expandRuns proof.firstHidden proof.runLengths
      match parseRuns ops proof.seqId resolve wideCover 0 runs initSeeds proof.hashes proof.entries with
      | none => none
      | some parsed =>
        if !parsed.remSeeds.isEmpty || !parsed.remHashes.isEmpty || !parsed.remEntries.isEmpty then
          none
        else
          let allBlocks := parsed.blocks ++ unwrittenBlocks ops proof.pad n proof.unwritten
          let finalStack := feedBlocks ops.hashNode []
            (allBlocks.map fun bh => (bh.1.h, bh.2))
          match finalStack with
          | [(topH, root)] =>
            if topH == proof.height &&
               ops.verify proof.author
                 (ops.hashSign domain root proof.seqId proof.height)
                 proof.signature then
              some (root, parsed.revealed)
            else none
          | _ => none
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_verify_proof(domain: Domain, proof: AbstractPeakProof) -> Option<NodeHash> {
    if !spec_header_valid(proof) {
        None
    } else {
        let n = spec_leaf_span(proof.height, proof.unwritten);
        let covering_seeds = spec_covering_seeds(proof);
        let init_seeds: Seq<Seed> = match proof.seed_mode {
            SeedMode::Revealed => proof.seeds,
            SeedMode::Prefix | SeedMode::LooseStep => Seq::empty(),
        };
        match spec_parse_runs(
            proof.seq_id,
            covering_seeds,
            0,
            proof.first_hidden,
            proof.run_lengths,
            init_seeds,
            proof.hashes,
            proof.digests,
        ) {
            None => None,
            Some((blocks, rs, rh, rd)) => {
                if rs.len() != 0 || rh.len() != 0 || rd.len() != 0 {
                    None
                } else {
                    let uw_blocks = spec_unwritten_blocks(proof.pad, spec_cover(n, proof.unwritten as nat));
                    let final_stack = spec_feed_blocks(Seq::empty(), blocks + uw_blocks);
                    if final_stack.len() == 1 && final_stack[0].0 == proof.height {
                        let root = final_stack[0].1;
                        let msg = spec_hash_sign(domain, root, proof.seq_id, proof.height);
                        if valid_signature(proof.author.0, msg@, proof.signature.0) {
                            Some(root)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                }
            }
        }
    }
}
```

Same because, step by step (Lean → Verus → §5):

| Lean | Verus | §5 |
| --- | --- | --- |
| `headerChecksOk` then `wideCoverForProof` succeeds | `spec_header_valid` | 1–4 (3.15) |
| `(wideCover, initSeeds)` | `covering_seeds`, `init_seeds` | 4 (3.17) |
| `parseRuns … wideCover 0 (expandRuns firstHidden runLengths) initSeeds hashes entries` | `spec_parse_runs(seq_id, covering_seeds, 0, first_hidden, run_lengths, init_seeds, hashes, digests)` | 5 (3.18, 3.22) |
| `remSeeds`, `remHashes`, `remEntries` all empty | `rs`, `rh`, `rd` all empty | 6 |
| `parsed.blocks ++ unwrittenBlocks …` | `blocks + uw_blocks` | 5, 7 (3.23) |
| `feedBlocks ops.hashNode [] (… map (h, x))` | `spec_feed_blocks(Seq::empty(), …)` | 5, 7, 8 (3.10, 3.11) |
| `finalStack = [(topH, root)]` and `topH == proof.height` | `final_stack.len() == 1 && final_stack[0].0 == proof.height` | 8 |
| `ops.verify author (ops.hashSign domain root seqId height) signature` | `valid_signature(author.0, spec_hash_sign(domain, root, seq_id, height)@, signature.0)` | 9 |
| `some (root, parsed.revealed)` | `Some(root)` | — |

Differences:
- Lean returns `(root, revealed)`; Verus returns `root`. Under the map,
  `(verifyProofDetail …).map Prod.fst = spec_verify_proof(…)`.
- Lean computes `n` after the header; Verus inside. No effect.
- Lean checks the signature in the same `if` as the height (`&&`); Verus
  nests. Both reject on either failure.
- Everything else is inherited from the components above. The only
  non-syntactic steps in the whole chain are the arguments in 3.3, 3.15,
  3.20 and 3.22.

Verdict: **Equivalent (argument needed: projection to the root, plus the
component arguments listed above).**

### 3.25 Boolean acceptance

- Lean: `verifyProof` (`Impl/Proof.lean:838`).
- Verus: `peak_proof_accepted` (`src/spec.rs:386`).

<!-- excerpt: lean/TwinPeaks/Impl/Proof.lean -->
```lean
def verifyProof {Domain Digest Hash Seed SeqId PubKey PrivKey Sig DigestRef : Type}
    (ops : CryptoOps Domain Digest Hash Seed SeqId PubKey PrivKey Sig)
    (domain : Domain)
    (proof : PeakProof PubKey SeqId Seed Hash DigestRef Sig)
    (resolve : DigestRef → Digest) : Bool :=
  (verifyProofDetail ops domain proof resolve).isSome
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn peak_proof_accepted(domain: Domain, proof: AbstractPeakProof) -> bool {
    spec_verify_proof(domain, proof) is Some
}
```

Same because: both are "the detailed verifier returned something".

Verdict: **Identical up to representation** (given 3.24).

### 3.26 Entry resolution

- Lean: the `resolve : DigestRef → Digest` parameter of `verifyProofDetail`
  (total); `twinPeaksScheme` uses `id`.
- Verus: `spec_verify_resolved` (`src/spec.rs:374`), `entries_resolve`,
  `resolved_digest_seq`, `resolved_digests` (`src/verify.rs:211`, `:217`,
  `:228`), and `DigestResolver::spec_resolve`.
- `design/spec.md` §5 ("A verifier MUST reject the proof if any revealed
  entry cannot be resolved to a digest").

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_verify_resolved<R>(
    domain: Domain,
    proof: &PeakProof<R>,
    digests: Option<Seq<Digest>>,
) -> Option<NodeHash> {
    match digests {
        Some(ds) => spec_verify_proof(domain, abstract_peak_proof(proof, ds)),
        None => None,
    }
}
```

<!-- excerpt: src/verify.rs -->
```rust
pub open spec fn entries_resolve<R, Res: DigestResolver<R>>(entries: Seq<R>, resolver: &Res) -> bool {
    forall|i: int| 0 <= i < entries.len() ==> (#[trigger] resolver.spec_resolve(entries[i])) is Some
}
// …
pub open spec fn resolved_digest_seq<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Seq<Digest> {
    Seq::new(entries.len(), |i: int| resolver.spec_resolve(entries[i])->Some_0)
}
// …
pub open spec fn resolved_digests<R, Res: DigestResolver<R>>(
    entries: Seq<R>,
    resolver: &Res,
) -> Option<Seq<Digest>> {
    if entries_resolve(entries, resolver) {
        Some(resolved_digest_seq(entries, resolver))
    } else {
        None
    }
}
```

Correspondence: when every entry resolves, Verus
`spec_verify_resolved(d, p, resolved_digests(p.entries@, res))` equals
Lean `verifyProofDetail ops d p resolve` projected to the root, with
`resolve r := res.spec_resolve(r)->Some_0` (Lean applies `resolve` to
exactly the consumed entries, and on an accepted proof that is all of them).
When some entry does not resolve, Verus rejects; Lean has no partial
resolver, so there is no corresponding Lean input.

Differences:
- Partial vs total resolution. Verus resolves every entry up front; Lean
  resolves each entry when it hashes it. On accepted proofs the two sets of
  entries coincide.

Verdict: **No counterpart** for the unresolved-entry rule (Verus side
matches `design/spec.md` §5); for resolving inputs the pair reduces to 3.24.

### 3.27 Outside the verifier closures

These definitions are not needed to read `spec_verify_proof` or
`verifyProof` but are near neighbours; listed so every item has a place.

**Revealed pairs.** Lean `ParseResult.revealed` (3.22) and
`extractIndexedEntries` (`Impl/Refinement.lean:93`) ↔ Verus
`spec_revealed_pairs`, `spec_proof_revealed_pairs` (`src/spec.rs:83`,
`:105`). Used by the slicing contracts (section 4) and by
`twinPeaksScheme.verify` / `sliceByCommit`.

<!-- excerpt: lean/TwinPeaks/Impl/Refinement.lean -->
```lean
def extractIndexedEntries {Commit : Type} (pos : Nat) :
    List (Bool × Nat) → List Commit → List (Nat × Commit)
  | [], _ => []
  | (true, c) :: rest, entries => extractIndexedEntries (pos + c) rest entries
  | (false, c) :: rest, entries =>
    (unitBlocks pos (entries.take c)).map (fun x => (x.1.p, x.2)) ++
      extractIndexedEntries (pos + c) rest (entries.drop c)
```

<!-- excerpt: src/spec.rs -->
```rust
pub open spec fn spec_revealed_pairs<R>(
    pos: nat,
    is_hidden: bool,
    run_lengths: Seq<u64>,
    entries: Seq<R>,
) -> Seq<(u64, R)>
    decreases run_lengths.len(),
{
    if run_lengths.len() == 0 {
        Seq::empty()
    } else {
        let c = run_lengths[0] as nat;
        if is_hidden {
            spec_revealed_pairs(pos + c, !is_hidden, run_lengths.skip(1), entries)
        } else {
            Seq::new(c, |i: int| ((pos + i) as u64, entries[i]))
                + spec_revealed_pairs(pos + c, !is_hidden, run_lengths.skip(1), entries.skip(c as int))
        }
    }
}

/// The revealed `(leaf_index, entry)` pairs of `proof`, in ascending leaf order.
pub open spec fn spec_proof_revealed_pairs<R>(proof: &PeakProof<R>) -> Seq<(u64, R)> {
    spec_revealed_pairs(0, proof.first_hidden, proof.run_lengths@, proof.entries@)
}
```

Same on proofs whose entry count equals the revealed total (every accepted
proof): each revealed run `[pos, pos + c)` pairs leaf `pos + i` with the
next entry. Differences: Verus indexes `entries[i]` without a length check
(unspecified past the end); Lean `take c` truncates. The Lean
`ParseResult.revealed` additionally carries the salt. Verdict:
**Equivalent (argument needed: entry count equals the revealed total).**

**Revealed blocks.** Verus `spec_revealed_blocks` (`src/spec.rs:112`) ↔ Lean
`revealedRunBlocks` (`Impl/CountHiding.lean:33`). Same recursion: each
revealed run contributes `cover pos c`. Used by `redact_proof`'s contract and
by Lean count hiding. Verdict: **Identical up to representation** (not
quoted; outside the closure).

**Honest root.** Lean `hashTreeLeaf`, `padTreeHash`, `buildTree`
(`Impl/Proof.lean:39`, `:48`; `Impl/Merkle.lean:30`) define the honest
padded root top-down; they appear in the statements of the Lean theorems,
not in `verifyProof`. Verus `spec_hist_root` (`src/verus_proofs/frontier_writer.rs:663`)
defines the writer's root by folding. Not compared here. Verdict:
**No counterpart in the verifier closure.**

**`hashPad`, `hashSeq`, `pubOf`, `sign`.** See the table in section 2 (iv).

### 3.28 Completeness checklist

Verus closure of `spec_verify_proof` (plus the resolution wrappers used by
`verify_proof`'s postcondition):

| Verus item | Where |
| --- | --- |
| `Block`, `pow2`, `block_size`, `block_end_excl`, `block_subset` | 3.1 |
| `spec_step_height` | 3.2 |
| `spec_cover` | 3.3 |
| `spec_peaks` | 3.4 |
| `spec_tree_height` | 3.5 |
| `spec_step_block` | 3.6 |
| `spec_hash_leaf`, `spec_hash_node`, `spec_hash_unwritten`, `spec_hash_sign`, `spec_ggm_left`, `spec_ggm_right`, `spec_ggm_msg`, `spec_be8`, `spec_first16`, `K_LEAF`, `K_NODE`, `K_UNWRITTEN`, `K_GGM_L`, `K_GGM_R`, `Domain`, `keyed_digest`, `valid_public_key`, `valid_signature` | 3.7 |
| `spec_derive_subseed` | 3.8 |
| `spec_stream_block_salts` | 3.9 |
| `spec_push_and_merge` | 3.10 |
| `spec_feed_blocks` | 3.11 |
| `SeedMode`, `AbstractPeakProof`, `abstract_peak_proof`, `Digest`, `NodeHash`, `PublicKey`, `Signature`, `SequenceId`, `Seed` | 3.12 |
| `spec_tree_bounds`, `spec_leaf_span` | 3.13 |
| `spec_sum_runs` | 3.14 |
| `spec_header_valid` | 3.15 |
| `spec_revealed_total` | 3.16 |
| `spec_covering_seeds` | 3.17 |
| `spec_derive_from_cover` | 3.19 |
| `spec_block_salts_for_cover` | 3.20 |
| `spec_leaf_blocks`, `spec_hidden_blocks` | 3.21 |
| `spec_parse_runs` | 3.22 |
| `spec_unwritten_blocks` | 3.23 |
| `spec_verify_proof` | 3.24 |
| `peak_proof_accepted` | 3.25 |
| `spec_verify_resolved`, `entries_resolve`, `resolved_digest_seq`, `resolved_digests`, `DigestResolver::spec_resolve` | 3.26 |
| (outside) `spec_revealed_pairs`, `spec_proof_revealed_pairs`, `spec_revealed_blocks`, `spec_hash_pad`, `spec_hash_seq`, `block_valid` | 3.27, 3.7, 3.1 |

Lean closure of `verifyProof`:

| Lean item | Where |
| --- | --- |
| `Peak`, `Peak.size`, `Peak.endExcl` | 3.1 |
| `stepHeight` | 3.2 |
| `cover` | 3.3 |
| `peaks` | 3.4 |
| `treeHeight` | 3.5 |
| `stepBlock` | 3.6 |
| `CryptoOps` | 3.7 |
| `deriveSubseed` | 3.8 |
| `streamBlockSalts` | 3.9 |
| `pushAndMerge` | 3.10 |
| `feedBlocks` | 3.11 |
| `SeedMode`, `PeakProof` | 3.12 |
| (inline bounds and span) | 3.13 |
| `sumLengths` | 3.14 |
| `headerChecksOk`, `wideCoverForProof` (validation) | 3.15 |
| `wideCoverForProof` (construction) | 3.17 |
| `expandRuns` | 3.18 |
| `deriveFromCover` | 3.19 |
| `obtainBlockSeeds`, `mapOption`, `expandBlockSeeds` | 3.20 |
| `unitBlocks` | 3.21 |
| `ParseResult`, `parseRuns` | 3.22 |
| `unwrittenBlocks` | 3.23 |
| `verifyProofDetail` | 3.24 |
| `verifyProof` | 3.25 |
| (the `resolve` parameter) | 3.26 |
| (outside) `Peak.SubsetOf`, `extractIndexedEntries`, `revealedRunBlocks`, `hashTreeLeaf`, `padTreeHash`, `buildTree` | 3.1, 3.27 |

Library functions used without restatement: Lean `List.find?`, `zip`,
`take`, `drop`, `map`, `all`, `isEmpty`, `++`; Verus `Seq::take`, `skip`,
`last`, `drop_last`, `push`, `+`, `Seq::new`.

Verdict counts over sections 3.1–3.26 (26 entries):

| Verdict | Count | Sections |
| --- | ---: | --- |
| Identical up to representation | 19 | 3.1, 3.2, 3.4, 3.5, 3.6, 3.7, 3.8, 3.9, 3.10, 3.11, 3.12, 3.13, 3.14, 3.17, 3.18, 3.19, 3.21, 3.23, 3.25 (3.25 given 3.24) |
| Equivalent (argument needed) | 5 | 3.3, 3.15, 3.20, 3.22, 3.24 |
| Differs | 0 | — |
| No counterpart | 2 | 3.16, 3.26 |

(3.27 lists neighbours outside the closures and is not counted.)

## 4. Beyond the verifier

The other operations have no single specification function on the Verus
side; they have contracts. "Lean law" is a field of `Spec.SatisfiesSpec`
(`Spec.lean`): a field of `Spec.SatisfiesAuthSpec`, proved for any `ops` by
`twinPeaks_satisfies_auth`, or a secrecy field of `Spec.SatisfiesSecrecySpec`,
proved for symbolic seeds by `twinPeaks_satisfies_secrecy` (Finding 1); or a
generic theorem in `Impl/`. Verus contracts are quoted in paraphrase;
locations name the function.

| Operation | Lean law (statement) | Verus contract | Same? |
| --- | --- | --- | --- |
| Slicing, non-redacting | `slice_empty`: no kept commit ⇒ `slice … = none`. `slice_complete`: some kept commit and (`redact = true` or `isSplittable proof`) ⇒ `some sliced` that authenticates exactly `commits.filter keep`; in `twinPeaksScheme`, `isSplittable p` is `p.seedMode == .prefix || (p.seedMode == .looseStep && 2 ^ p.height - p.unwritten == 1)`, and `slice p keep false` passes `redact` unchanged to `sliceProof`, which returns `none` on a non-splittable proof. `sliceProof_verifies` (generic): same root, revealed = filtered revealed. | `slice_proof` (`src/slice.rs`): `Ok` ⇒ `seed_mode == Prefix`, same `author`/`seq_id`/`height`/`unwritten`/`pad`/`signature`/`seeds`, `spec_proof_revealed_pairs(p) == spec_proof_revealed_pairs(proof).filter(keep)`, and for every `domain` where the input is accepted, the output is accepted with the same root. Well-formed input with prefix seeds: `Ok` iff entries resolve and a revealed leaf is kept; else `UnresolvedEntry` / `EmptySlice`. Input without prefix seeds: `MissingPrefixSeeds`. | Same. `isSplittable` is `spec_carries_prefix_seeds`; where Verus returns `MissingPrefixSeeds`, Lean `slice … false` returns `none` and `slice_complete` promises nothing (Finding 2, resolved). Lean `keep` is on commits; Verus `keep` is on `(index, entry)`. |
| Redaction | `slice_redact_marks_redacted`, `redaction_preserved`, `redaction_confidential` (symbolic underivability of excised secrets), `redaction_hides_count_shape` (shape equality across a bucket; any `ops`), `redaction_hides_count_opaque` (symbolic opacity of hidden hashes). | `redact_proof` (`src/slice.rs`): `Ok` ⇒ `seed_mode == Revealed`, `unwritten == 0`, `pad is None`, revealed pairs filtered by `keep`, each seed is `spec_derive_from_cover` of the input's seed sources for a block of `spec_revealed_blocks` all of whose leaves are revealed, and acceptance with the same root is preserved. Completeness on well-formed inputs as for `slice_proof`. | Structural parts agree. Confidentiality and count hiding are Lean-only; Verus proves only seed provenance. |
| Reunite | `boundary_split_reunites`: two non-redacting slices of a compact proof reunite into a compact, non-redacted proof authenticating all commits. `redacted_cannot_reunite`. | `reunite_proof` (`src/compact.rs`): `Ok` ⇒ the result is the full-tree proof `spec_reunited(source, digests)` (`Prefix`, one revealed run, no hashes, `entries == full_entries`, the source's header, pad, seeds and signature) and the specification accepts it with `summary.root`. `Ok` ⟺ `Prefix` source, one entry per leaf of the span, entries resolve, and the specification accepts `spec_reunited`. Non-`Prefix` ⇒ `NotPrefixProof`; bad bounds ⇒ `InvalidGeometry`; wrong count ⇒ `InvalidReunificationLength`. On an accepted `Prefix` source with the right count: `Ok` ⟺ the entries resolve and the signature is valid for the root of their full tree, which is then `summary.root`. `tracker::compose::full_proof_slice_reunite`: a writer's full proof, sliced to any non-empty selection, reunites with the writer's leaves into the same full proof, which passes `verify_proof` with the writer's root. | Different shapes: Lean reunites two slices; Verus takes one slice plus all entries. Both prove success on a split of a full proof (Finding 4, resolved). |
| Writer step | `sign_complete`: signing appends `c` and the proof authenticates `[c]`. `writerSignStep_verifies`, `looseTree_verifies` (generic): the loose proof verifies with the honest root. | `Writer::complete_step` (`src/writer.rs`): `Ok` ⇒ leaves appended (`adopted ++ [own]`), own proof in loose form with span = new length, and (for a step prepared on this writer) `spec_step_accepted`: `spec_verify_proof` over `[own]` gives `own_root`, plus the extension witness. `Ok` whenever the prepared step is current, the author key is valid and the given signature is valid over the prepared message. | Same claim for the own proof. Lean signs internally (`LawfulCrypto`); Verus takes the signature from the caller and requires it to verify. Lean `sign` has no adoption; `writerSignStep` does. |
| Full proof | `compact_single`: a non-empty tracker exports one zero-hash, non-redacted, splittable proof authenticating all tracked commits. `fullTree_verifies` (generic). | `Writer::full_proof`, `Tracker::full_proof` (`src/writer.rs`, `src/tracker.rs`): `Ok` ⇒ `entries == leaves`, `Prefix`, and under `wf()` `spec_verify_proof` gives the tracked / writer root; `Err` only `EmptySequence`, iff empty. | Same claim. Lean returns a list (empty for an empty tracker); Verus returns `Err(EmptySequence)`. |
| Tracker admit | `in_order_compacts`: in-order proofs of a session always fold. `ingest_nonblocking`: any verified single-commit proof either folds or yields a redacted fallback that authenticates `[c]`. | `Tracker::admit_step` (`src/tracker.rs`): `Advanced` ⇒ leaves appended, root = step root, extension accepted, seeds updated; `Fallback` ⇒ state unchanged, fallback proof `Revealed` with the step's author, sequence, entries and signature, accepted by the specification under the token's domain with the token's root over every digests the step's proof is accepted over (from `convert_loose_to_fallback`: acceptance of the loose proof implies acceptance of the fallback with the same root, for every domain and digests), and the reason (`Gap`, `Stale`, `Mismatch`) holds exactly when its condition holds. `tracker::compose::verify_admit_fallback`: the fallback passes `verify_proof` with the loose proof's root. | In-order folding agrees in intent. Both prove that the fallback verifies with the same root (Finding 4, resolved). Lean `ingest` takes one commit and any proof; Verus takes a `Verified` loose step plus adoption data. |
| Tracker advance | none in `SatisfiesSpec`. | `Tracker::advance_from_proof` (`src/tracker.rs`): `Ok(n)` ⇒ length `n`, root = prefix proof root, leaves extended by `tail_digests`; `Ok` under the stated conditions. | Verus only. |
| Compaction | `compact_single` (above). | `Tracker::full_proof` (above). | As "Full proof". |
| Unforgeability | `unforgeable`; `verifyProof_sound`. | none: Verus treats hashes and signatures as uninterpreted. | Lean only. |

## 5. Findings

Most serious first. None of these is a disagreement between
`spec_verify_proof` and `verifyProofDetail` on corresponding inputs: no such
disagreement was found (see the end of this section).

1. **The top-level Lean theorem is stated for symbolic seeds only.**
   `twinPeaks_satisfies_spec` requires `Seed := SymSeed SeqId`,
   `ops.ggmLeft = SymSeed.left` and `ops.ggmRight = SymSeed.right`, i.e. GGM
   children are free constructors. The instance built from the Verus
   functions (3.7) has 16-byte seeds and `spec_ggm_left`/`spec_ggm_right`,
   so `SatisfiesSpec` (including `unforgeable`) is not proved for it as
   stated. What transfers to that instance are the generic theorems of
   section 2 (i): `verifyProof_sound`, `fullTree_verifies`,
   `looseTree_verifies`, `convertLooseToFallback_verifies`,
   `sliceProof_verifies`, `writerSignStep_verifies`. `VERIFICATION.md`
   ("Limits") says secrecy is symbolic, but not that the authenticity laws
   are also proved only at the symbolic instance. No input-level
   disagreement. Suggested resolution: state the laws that do not depend on
   seed secrecy (at least `unforgeable`, `sign_complete`, `slice_complete`,
   `compact_single`) for arbitrary `ops`, or say in `VERIFICATION.md` that
   the bridge to the Rust side goes through the generic theorems.
   **Resolved.** `twinPeaksScheme` is now defined for any seed type (its
   `CanDerive` is closure under `ops.ggmLeft`/`ops.ggmRight`, which is
   `DerivableFrom` for symbolic seeds). `Spec.SatisfiesSpec` is split into
   `SatisfiesAuthSpec` (every law that does not mention `CanDerive`,
   including the shape half of count hiding) and `SatisfiesSecrecySpec`
   (`canDerive_mem`, `redaction_confidential`, the opacity half of count
   hiding). `twinPeaks_satisfies_auth` proves the first for arbitrary `ops`
   under `LawfulCrypto` and `SoundCrypto` (`CollisionResistant`, `EufCma`),
   so it applies to the instance of 3.7, subject to collision resistance
   being idealised as injectivity. Only the secrecy laws
   remain symbolic (`twinPeaks_satisfies_secrecy`); `VERIFICATION.md` says
   which laws hold under which assumptions.

2. **Lean `Spec.slice` with `redact = false` redacts inputs without prefix
   seeds.** `sliceByCommit` (`Impl/Refinement.lean:156`) sets
   `effRedact := redact || (proof.seedMode != .prefix)`. On a verifying
   `revealed` proof, or a `looseStep` proof with span `> 1`,
   `slice p keep false` returns a `revealed` (redacted) proof. Verus
   `slice_proof` returns `MissingPrefixSeeds` there, and `design/spec.md`
   §8.1 step 4 permits `redact == false` only on `Prefix` (or `LooseStep`
   with `s == 1`). The adapter also redacts a `looseStep` proof of span 1,
   which §8.1 and `slice_proof` slice without redaction. Lean `sliceProof`
   itself matches §8.1 (it returns `none` when `!redact && !canPreserve`).
   So the `slice_complete` law for `redact = false` holds in Lean because of
   the adapter, and does not describe `slice_proof`. `design/spec.md` and
   Verus agree. Suggested resolution: either make `slice_complete`
   conditional on prefix seeds when `redact = false` (matching §8.1 and
   Verus), or record this as an intended difference between `Spec.Scheme`
   and the crate API in `lean/README.md`.
   **Resolved.** `sliceByCommit` now passes `redact` to `sliceProof`
   unchanged, so `slice p keep false` is `none` exactly where `slice_proof`
   returns `MissingPrefixSeeds` and a span-1 loose step is sliced without
   redaction. `Spec.Scheme` gained `isSplittable` (in `twinPeaksScheme`:
   `spec_carries_prefix_seeds`); `slice_complete` now assumes
   `redact = true ∨ isSplittable proof`, and `compact_single` now also
   states that the exported proof is splittable.

3. **`push_and_merge` disagrees three ways off the verifier's domain.**
   Stack `[(63, a)]` (one entry), push `(63, b)`: `design/spec.md` §3.5
   rejects (`require h < 63`); Verus `spec_push_and_merge` returns
   `[(63, a), (63, b)]`; Lean `pushAndMerge` returns `[(64, hashNode a b)]`.
   §3.5's limit of 64 entries is in neither specification. The verifier
   never reaches these cases (3.10), so `spec_verify_proof` and
   `verifyProofDetail` still agree; any other use of these functions on a
   sequence that is not an aligned tiling of `[0, 2^H)`, `H ≤ 63`, would see
   the difference. `design/spec.md` matches neither. Suggested resolution:
   make both specifications agree with §3.5 (a failure result), or document
   one intended total extension on all three, or add the tiling invariant of
   3.10 as a stated lemma on both sides.
   **Resolved** (the two formal sides). Lean `pushAndMerge` and
   `pushAndMergeTracked` now merge only when `h < 63`, with the same branch
   structure as Verus, so 3.10 is identical up to representation; Lean
   theorems about folding trees and tilings now assume height `< 64`. 3.10
   records how §3.5's `require`s relate to the total formal definitions (the
   exec code implements §3.5 through `spec_push_and_merge_ok`, and the
   verifier's "folds to" check rejects on the same inputs).

4. **Completeness facts proved in Lean but not stated in Verus.**
   (a) Fallback proofs: Lean proves that the fallback verifies with the same
   root and revealed leaves (`convertLooseToFallback_verifies`,
   `ingest_nonblocking`); Verus `convert_loose_to_fallback` and
   `admit_step`'s `Fallback` clause describe the fallback's fields but do
   not state `spec_verify_proof` of it. (b) Reunite: Lean proves
   `boundary_split_reunites` (success on split halves); Verus
   `reunite_proof` states only what holds when it returns `Ok`. No
   input-level disagreement. Suggested resolution: add the corresponding
   `ensures` clauses on the Verus side if the crate means to claim them.
   **Resolved.** Verus now states both: (a) `convert_loose_to_fallback` and
   both `admit_step`s ensure the specification accepts the fallback over the
   loose proof's digests with the same domain and root
   (`lemma_fallback_accepted`); (b) `reunite_proof` characterizes `Ok`
   exactly, and `tracker::compose::full_proof_slice_reunite` checks that a
   boundary slice of a writer's full proof reunites into that same proof
   with the writer's root (section 4).

5. **Lean primitives take unbounded `Nat` heights and positions; the byte
   encodings do not.** `hashUnwritten`, `hashSign`, `ggmLeft`, `ggmRight`
   take `Nat`; the Verus functions take `u8`/`u64` (`BE1`/`BE8`). The
   corresponding instance must cast, so for example
   `hashSign d r s 0 = hashSign d r s 256`, while `CollisionResistant.sign_inj`
   demands `0 = 256` from that equation. This does not change
   `verifyProofDetail`, which applies the primitives only to in-range values
   (height `< 64`, positions `≤ 2^63`). It is a second, more visible reason
   (besides counting: `hashNode` maps 64 bytes to 32, so `node_inj` already
   fails for `Hash := [u8; 32]`) why the `CollisionResistant` hypotheses are
   not satisfied by the byte-level instance; that is the known idealisation
   in `VERIFICATION.md` ("What is assumed"). Whether the Lean proofs use the
   hypotheses only at in-range arguments cannot be decided from definitions.
   `design/spec.md` §2.2 fixes `BE1`/`BE8`, matching Verus. Suggested
   resolution: bound the arguments in `CollisionResistant` (e.g. `h < 64`,
   `p < 2^64`) or give `CryptoOps` bounded argument types, so the remaining
   gap is only the stated idealisation.
   **Resolved.** Of the hypotheses on `ops`, only
   `CollisionResistant.sign_inj` asked for injectivity in a `Nat` argument
   (the height, `BE1` in the message). It is now bounded at 256, the range
   of `BE1`:
   `sign_inj : ∀ dom₁ r₁ s₁ h₁ dom₂ r₂ s₂ h₂, h₁ < 256 → h₂ < 256 → ops.hashSign dom₁ r₁ s₁ h₁ = ops.hashSign dom₂ r₂ s₂ h₂ → dom₁ = dom₂ ∧ r₁ = r₂ ∧ s₁ = s₂ ∧ h₁ = h₂`.
   Its one use, in `verifyProof_sound_blocks` (`Impl/Proof.lean`), compares
   the verifier's message (`proof.height < 64`, from `headerChecksOk`) with
   the message of the signed tree `st` that `EufCma` returns. For the second
   bound, `SignedTree` has a new field `height_lt_256 : height < 256`. It is
   a well-formedness condition of the message encoding, not an assumption
   about honest writers: the signed message has exactly one octet for the
   height, so a signed message with a larger height does not exist. A signer
   that signs a tree with a height byte in 64..255 is still covered: the
   verifier rejects heights `≥ 64`, and bounded injectivity separates that
   message from every message a verifier computes. The bound is 256 and not
   64 because 64 would be an assumption about what signers sign. No other
   construction of `SignedTree` exists in the model (the log is a hypothesis
   of the theorems), and `signedTreeToBatch` and `Spec.SignedBatch` are
   unchanged; the top-level theorems now range over logs whose trees carry
   the field, and are otherwise unchanged.
   What remains: `leaf_ne_unwritten` and `node_ne_unwritten` take heights
   and positions but only say that differently keyed hashes never collide,
   which truncating those arguments does not contradict; `node_inj` and
   `leaf_inj` take no `Nat`; `EufCma` and `LawfulCrypto` state no
   injectivity. No hypothesis for a general seed type states injectivity of
   `hashUnwritten`, `hashPad` (count, `BE8`), `ggmLeft` or `ggmRight` in
   their `Nat` arguments, so no proof can use it. In the symbolic secrecy
   model, `ops.ggmLeft = SymSeed.left` and `ops.ggmRight = SymSeed.right`
   are free constructors and so distinguish all natural heights and
   positions; that is part of treating seeds as terms, not a hypothesis on a
   byte-level instance (`padSeparated` and `honestSeed` state no injectivity
   of `hashPad`). Collision resistance as injectivity (`node_inj` already
   fails for `Hash := [u8; 32]` by counting) remains the stated
   idealisation.

6. **Unresolved entries have no Lean counterpart.** Lean `resolve` is
   total; Verus (and `design/spec.md` §5) reject when an entry does not
   resolve. Equivalent on resolving inputs (3.26). Suggested resolution:
   none needed; recorded so the restriction of the correspondence is
   explicit.

Not findings, but recorded: the Verus `cover` guard and casts (3.3), the
redundant `spec_revealed_total` header conjunct (3.15), and the
`salts.len() != c` check (3.22) are unreachable or redundant on the
verifier's inputs; the arguments are given in place.

**On the verifier itself:** no divergence was found between
`spec_verify_proof` and `verifyProofDetail` on corresponding inputs. Every
clause of each has a matching clause in the other (section 3), and the five
places where the definitions are not syntactically parallel are covered by
short arguments (3.3, 3.15, 3.20, 3.22, 3.24). Confidence is high that
the clause alignment is complete, because both definitions were read in
full together with every definition they depend on. The arguments
themselves are on paper: none is machine-checked as a cross-system
statement.

## 6. Keeping this document true

`verification/check_correspondence.py` (run by `verification/verify.sh`
after the trust audit) reads this file and checks every excerpt:

- An excerpt is a fenced code block immediately preceded by a line
  `<!-- excerpt: path/relative/to/repo -->`.
- The block's lines, with trailing whitespace removed, must occur as
  consecutive whole lines of the named file.
- A line containing only `-- …` or `// …` is an elision marker. It splits
  the block into pieces; each piece must occur in the file, in order, after
  the previous one.
- The script fails, naming the excerpt's line in this file and the first
  line of the piece, if a file is missing or a piece no longer matches.

It does not check prose, line numbers, verdicts or arguments. When either
side changes:

1. Run `python3 verification/check_correspondence.py`. A failure means a
   quoted definition changed or moved to another file.
2. Re-read the changed definition against its counterpart, update the
   excerpt, the "Same because", "Differences" and verdict of its
   subsection, and the verdict counts in 3.28.
3. If a definition was added to or removed from either closure, update the
   checklist in 3.28 and add or remove a subsection.
4. If a signature in the representation map (section 2 (iv)) changed, update
   the tables there.
5. If a Verus contract or a Lean law in section 4 changed, update its row.
6. Re-check section 5: add a finding for any new divergence; remove one
   only when both sides (and `design/spec.md`) have been brought into line.

A change that keeps every excerpt verbatim can still change meaning (for
example a changed definition of a function that is referenced but not
quoted, or a changed `CryptoOps` instance). The checklist in 3.28 is the
list of definitions to re-read in that case.
