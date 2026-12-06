# Twin Peaks Signatures

**Status:** Draft specification, v2 (plain Merkle tree + GGM blinding tree).

## Motivation

Authenticated commit graphs avoid signing every edit forever by **compacting**
signatures: once many commits are bundled into a fragment, a single signature
transitively authenticates every commit by that author inside it. This breaks
down when you **fork a history at an earlier point and discard everything after
the fork**. A fragment that straddles the fork point loses the commits leading
up to its covering signature, and the usual workarounds either leak the
discarded history or grow linearly with it.

**Twin Peaks** places a thin layer between an author's signatures and their
digests. Each **writer** (one process holding the author's key) keeps an
ephemeral **sequence**: an append-only list of 32-octet digests, treated as the
leaves of two parallel binary trees—a **complete binary Merkle digest tree**
over `[0, 2^H)` (padded on the right with domain-separated padding hashes
blinded by a per-signature pad) and a matching **GGM blinding-salt tree**.
When a writer appends a digest (plus any adopted same-author digests), it signs
**one single tree root** covering all `n` leaves written so far. The result:

- **Single-signature incremental signing.** Exactly **one** Ed25519 signature
  per step—even when adopting arbitrarily many digests in the same step. A
  loose proof at leaf `k` carries `popcount(k)` left-sibling hashes (zero right
  hashes), one 16-octet GGM step seed (plus a 16-octet padding pad when `k + 1`
  is not a power of two), and verifies statelessly in `O(log k)` hashes and
  `O(1)` memory.
- **Exact single-proof compaction for arbitrary `n`.** Every new signature
  retires the previous signature, so any sequence prefix `[0, n)`—not only
  powers of two—compacts into **one** zero-hash proof with one Ed25519
  signature and `popcount(n)` 16-octet prefix seeds covering `[0, n)` (and zero
  future leaves `>= n`), plus a 16-octet padding pad when `n` is not a power
  of two.
- **Exact keyless reunification.** Non-redacting boundary slices carry
  `SeedMode::Prefix` (`cover(0, n)` seeds), letting third parties reunite any
  split fragments `[0, b)` and `[b, n)` back into a single zero-hash proof
  without the author's private key.
- **Keyless slicing and redaction.** Any party can cut a signed proof down to
  any non-empty subset of its leaves in time proportional to the revealed
  entries and proof size (never `O(2^H)`). Excised digests are hidden by
  128-bit salts whose ancestor seeds are erased, and unwritten padding is
  coalesced into the trailing hidden run (`unwritten = 0`) while the padding
  pad is dropped, hiding both the excised digests and the exact pre-fork leaf
  count `n` within `(2^(H-1), 2^H]`.
- **Concurrency without coordination or persisted writer state.** Several
  processes may sign with the same key at once (browser tabs, workers, or
  restarted servers). Each keeps its own in-memory sequence and shares no
  mutable state. A writer may **adopt** same-author digests made by other
  writers into its own sequence, and embeddings can bound loose-commit proof
  size by rotating writer sequences at fragment boundaries.

## Informal overview

After `n` leaves (`1 <= n <= 2^63`), let `H = ceil_log2(n)` and
`unwritten = 2^H - n`. The Merkle tree has `2^H` leaves:
- Written leaves `i in [0, n)` have `H(0, i) = BLAKE3_KEYED(K_LEAF, d_i || salt[i])`.
- Unwritten leaves `[n, 2^H)` are tiled by the blocks `(h, p)` of
  `cover(n, unwritten)`, each with the blinded padding hash
  `U(pad_n, h, p) = BLAKE3_KEYED(K_UNWRITTEN, pad_n || BE1(h) || BE8(p))`, where
  `pad_n` is a 16-octet per-signature pad derived from the writer's root seed
  and `n`.

```text
                       R_6  σ6  (H=3, n=6, unwritten=2)
                      /                                \
            [0..3]                                    [4..7]
           /      \                                  /      \
       [0..1]    [2..3]                          [4..5]    U(pad_6, 1, 6)
        /  \      /  \                            /  \
      L0    L1  L2    L3                        L4    L5
```

| Leaf `k` | `n = k+1` | `H` | `unwritten` | Loose left hashes (`cover(0, k)`) | Step seed (`step_block(n)`) | Pad |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 1 | 0 | 0 | — (0) | `seed(0, 0)` | — |
| 1 | 2 | 1 | 0 | `H(0, 0)` (1) | `seed(1, 0)` | — |
| 2 | 3 | 2 | 1 | `H(1, 0)` (1) | `seed(0, 2)` | `pad_3` |
| 3 | 4 | 2 | 0 | `H(1, 0), H(0, 2)` (2) | `seed(2, 0)` | — |
| 4 | 5 | 3 | 3 | `H(2, 0)` (1) | `seed(0, 4)` | `pad_5` |
| 5 | 6 | 3 | 2 | `H(2, 0), H(0, 4)` (2) | `seed(1, 4)` | `pad_6` |
| 6 | 7 | 3 | 1 | `H(2, 0), H(1, 4)` (2) | `seed(0, 6)` | `pad_7` |
| 7 | 8 | 3 | 0 | `H(2, 0), H(1, 4), H(0, 6)` (3) | `seed(3, 0)` | — |

Every proof has the same shape: **one signed Merkle tree of height `H`, with
`unwritten` trailing unwritten leaves (`n = 2^H - unwritten`), where `[0, n)`
is partitioned left to right into alternating hidden and revealed runs.** One
stateless single-pass verification loop handles loose proofs, full proofs,
boundary slices, and redacted fork proofs in under 8 KiB of working memory and
zero heap allocation.

---

## 1. Scope and conventions

This specification lets an **author**, identified by an Ed25519 public key `A`,
incrementally authenticate opaque 32-octet **digests** (such as commit hashes)
from one or more concurrent writers within an application **domain**. It is
independent of fragment boundaries, commit graph layout, wire framing, and
payload codecs. For causal slicing and adoption, it assumes only that the
embedding defines a strict, acyclic **causal ancestor** relation on digests.

### Conventions

- **MUST**, **MUST NOT**, **SHOULD**, and **MAY** express requirements,
  prohibitions, recommendations, and permitted choices.
- Concatenation is written `||`.
- `BE1(x)` and `BE8(x)` are 1-octet and 8-octet big-endian unsigned encodings.
- Integer arithmetic is mathematical: overflow or truncation is never a valid
  result.
- `MAX_LEAVES = 2^63`. Sequence leaf counts satisfy `0 <= n <= 2^63`, and leaf
  indices satisfy `0 <= i < 2^63`.
- `tree_height(n)` (for `1 <= n <= 2^63`) is the smallest `H in 0..63` such
  that `n <= 2^H`.
- `popcount(x)` is the number of `1` bits in `x`.
- `ctz(x)` for `x > 0` is the number of trailing zero bits in `x`.
- `floor_log2(x)` for `x > 0` is $\lfloor \log_2 x \rfloor \in 0..63$.
- An aligned dyadic **block** `(h, p)` with `0 <= h < 64`, `2^h` dividing `p`,
  and `p + 2^h < 2^64` is the aligned leaf interval `[p, p + 2^h − 1]`.
- `peaks(n) = cover(0, n)` (for `0 <= n <= 2^63`) is the minimal list of
  aligned blocks tiling `[0, n)`, tallest first (`popcount(n)` blocks).
- `step_block(n) = (ctz(n), n − 2^ctz(n))` (for `1 <= n <= 2^63`) is the last
  block of `cover(0, n)`—the newly completed dyadic block ending at leaf `n − 1`.

---

## 2. Cryptographic primitives and domain separation

### 2.1 Ed25519

Signatures are 64 octets; public keys are 32 octets. Verification MUST enforce
strict Ed25519 verification: canonical `S < ℓ`, canonical `R`, and rejection of
small-order `A` and `R` (as implemented by `ed25519-dalek`'s `verify_strict`).
The signed message is always the 32-octet root message of section 3.4.

### 2.2 BLAKE3 keyed domain separation

All hashes use BLAKE3 in keyed mode, `BLAKE3_KEYED(key, msg)`, producing 32
octets. Seven internal domain keys are fixed 32-octet constants derived once
with BLAKE3's `derive_key(context, "")`, and the root-signing key `K_SIGN(D)`
binds an application-specific domain `app_domain`:

| Key | Derivation | Message layout | Bytes |
| --- | --- | --- | ---: |
| `K_LEAF` | `derive_key("twinpeaks-v1 leaf", "")` | `digest(32) \|\| salt(16)` | 48 |
| `K_NODE` | `derive_key("twinpeaks-v1 node", "")` | `left(32) \|\| right(32)` | 64 |
| `K_UNWRITTEN` | `derive_key("twinpeaks-v1 unwritten", "")` | `pad(16) \|\| BE1(h) \|\| BE8(p)` | 25 |
| `K_PAD` | `derive_key("twinpeaks-v1 pad", "")` | `k_root(16) \|\| BE8(n)` | 24 |
| `K_SIGN(D)` | `derive_key("twinpeaks-v1 root", app_domain)` | `root(32) \|\| seq_id(16) \|\| BE1(H)` | 49 |
| `K_SEQ` | `derive_key("twinpeaks-v1 seq", "")` | `k_root(16)` | 16 |
| `K_GGM_L` | `derive_key("twinpeaks-v1 ggm-left", "")` | `seed(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 25 |
| `K_GGM_R` | `derive_key("twinpeaks-v1 ggm-right", "")` | `seed(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 25 |

Every message is at most 64 octets, so every hash is a single BLAKE3
compression. Salts, seeds, pads, and sequence IDs are the first 16 octets of
the 32-octet output (written `[0..16]`).

The default domain uses `app_domain = ""`. Applications that share Ed25519 keys
across protocols SHOULD select a distinct non-empty `app_domain` (for example,
`"stockfoil-v1"`) so proofs from one protocol can never verify under another.

---

## 3. Constructions

### 3.1 Writers and sequences

A **writer** is a single process that signs with the author's key. Each writer
has one **sequence**: a list of leaf digests `d_0, d_1, …` (with leaf count
`n <= 2^63`) and a fresh, uniformly random 16-octet root seed `K_root`. Its
**sequence ID** is

```text
seq_id = BLAKE3_KEYED(K_SEQ, K_root)[0..16]
```

The sequence ID is public; `K_root` is secret to the writer and is never
shared, persisted, derived deterministically from the signing key, or reused
(section 6.4).

Each leaf is either an **own leaf** (a commit this writer made) or an
**adopted leaf** (a commit by the same author made by another writer). The two
are indistinguishable in proofs. In embeddings with a causal order, a writer
MUST maintain:

- **S1 (authorship).** Every leaf digest is a commit by the same author. An
  adopted digest MUST already be authenticated by a verified proof under the
  same key and domain; a writer MUST NOT adopt a digest merely because it
  claims that author.
- **S2 (causality).** When a writer appends an own leaf for commit `c`, every
  earlier leaf of the sequence is a strict causal ancestor of `c`.
- **S3 (no duplicates).** A digest appears at most once in a sequence.

### 3.2 GGM salt tree and streaming block derivation

Each sequence has a binary seed tree rooted at height 64, position 0 with seed
`K_root`. For any node `(h, p)` with `h > 0`, let `c = h − 1` and
`mid = p + 2^c`. Its children are:

```text
seed(c, p)   = BLAKE3_KEYED(K_GGM_L, seed(h, p) || BE1(c) || BE8(p))[0..16]
seed(c, mid) = BLAKE3_KEYED(K_GGM_R, seed(h, p) || BE1(c) || BE8(mid))[0..16]
```

The salt of leaf `i` is `salt[i] = seed(0, i)`.

Given the seed `s_anc` of an ancestor block `(h_anc, p_anc)` containing a
sub-block `(h_sub, p_sub)` (`0 <= h_sub <= h_anc`), `derive_subseed` descends
in `h_anc − h_sub` hashes and `O(1)` space without expanding sibling subtrees.
Streaming all `2^h` leaf salts of a block `(h, p)` left-to-right uses an
iterative depth-first stack of at most `h` pending right-child frames
(`<= 63` frames, `< 2 KiB`) with zero heap allocation.

The **minimal aligned cover** `cover(x, rem)` of a half-open interval
`[x, x + rem)` (`x + rem < 2^64`) is the unique sequence of aligned blocks
produced greedily left to right:

```text
cover(x, rem):
    out = []
    pos = x
    left = rem
    while left > 0:
        h = min(if pos == 0 { 63 } else { ctz(pos) }, floor_log2(left))
        out.push((h, pos))
        step = 1 << h
        pos  = pos + step
        left = left - step
    return out
```

### 3.3 Merkle nodes and unwritten padding

For a signature over `n` written leaves (`H = tree_height(n)`,
`unwritten = 2^H − n`), if `unwritten > 0` the writer derives a 16-octet
**padding pad** directly from its root seed:

```text
pad_n = BLAKE3_KEYED(K_PAD, K_root || BE8(n))[0..16]
```

`pad_n` is per-`n`, not per-sequence: every signature in a sequence blinds its
padding with a different pad. It is not a node of the GGM tree, so no disclosed
GGM seed (section 4.1) reveals it.

```text
H(0, i)  = BLAKE3_KEYED(K_LEAF, d_i || salt[i])                    for 0 <= i < n
H(h, p)  = U(pad_n, h, p)                                          for (h, p) in cover(n, unwritten)
H(h, p)  = BLAKE3_KEYED(K_NODE, H(h − 1, p) || H(h − 1, p + 2^(h−1)))  for other nodes (h > 0)
                                                                   not inside a padding block
U(pad, h, p) = BLAKE3_KEYED(K_UNWRITTEN, pad || BE1(h) || BE8(p))
```

Padding is defined only on the blocks of `cover(n, unwritten)`: these tile
`[n, 2^H)`, and no hash is assigned to unwritten leaves or sub-blocks below
them. `U` is **not** recursively consistent (`U(pad, h, p)` is not the node hash
of two padding children), and need not be, since every party folds padding at
exactly the blocks of `cover(n, unwritten)`.

### 3.4 Tree root and signature

After `n` leaves (`1 <= n <= 2^63`), let `H = tree_height(n)` and
`R_n = H(H, 0)`. The writer signs **one** message:

```text
M(D, seq_id, H) = BLAKE3_KEYED(K_SIGN(D), R_n || seq_id || BE1(H))
σ_n             = Ed25519_Sign(sk_A, M(D, seq_id, H))
```

Binding `D`, `seq_id`, and `H` prevents cross-protocol replay, height
confusion, subtree substitution, and cross-sequence replay, while **deliberately
not binding `n`**: when a proof is redacted for a fork, excised commits
`[r + 1, n)` and unwritten padding `[n, 2^H)` coalesce into a single hidden run
`[r + 1, 2^H)` (`unwritten = 0`) and the pad is dropped, hiding the exact
pre-fork leaf count `n` (section 9). Only the padding contribution to `R_n`
depends on `pad_n`; the signed message layout is unchanged. Domain separation
between `K_LEAF`, `K_NODE`, and `K_UNWRITTEN` prevents forging a real leaf in
`[n, 2^H)` or substituting a padding hash for a written leaf or node.

---

## 4. Proof structure

### 4.1 `PeakProof` and `SeedMode`

A `PeakProof` authenticates a non-empty subset of the leaves of one signed
tree of height `H`. Its **span** is `s = 2^H − unwritten >= 1`, and `[0, s)` is
partitioned left to right into alternating hidden and revealed runs.

The span is a property of the proof; `n` remains the writer's leaf count. On
every proof that has not been redacted, `unwritten = 2^H − n` and so `s = n`.
A redacted proof (section 8.1) has `unwritten = 0` and so `s = 2^H >= n`: its
trailing hidden run covers the excised leaves and the padding together, and
the proof does not reveal `n`.

```text
enum SeedMode {
    Revealed,   // redacted: one seed per block of cover(pos, c) for each revealed run
    Prefix,     // unredacted: cover(0, n) seeds (popcount(n) seeds covering [0, n))
    LooseStep,  // unredacted loose step: one seed for step_block(n) = (ctz(n), n - 2^ctz(n))
}

PeakProof<DigestRef> {
    author:       [u8; 32],       // Ed25519 public key A
    seq_id:       [u8; 16],
    height:       u8,             // H in 0..63
    unwritten:    u64,            // u in 0..2^H; span s = 2^H - u >= 1
    pad:          Option<[u8; 16]>, // pad_n; present iff unwritten > 0
    first_hidden: bool,           // kind of the first run
    run_lengths:  Vec<u64>,       // each >= 1; kinds alternate; sum = s
    seed_mode:    SeedMode,
    seeds:        Vec<[u8; 16]>,  // per SeedMode
    hashes:       Vec<[u8; 32]>,  // for each hidden run [x, x+c): H(b) for b in cover(x, c)
    entries:      Vec<DigestRef>, // one per revealed leaf, in order
    signature:    [u8; 64],       // σ_n over M(D, seq_id, H)
}
```

Crucially, **no valid `SeedMode` ever exposes a GGM seed covering any unwritten
leaf `>= n`**: `Prefix` exposes only `cover(0, n)` (`[0, n)`), `LooseStep`
exposes only `step_block(n) ⊆ [0, n)`, and `Revealed` exposes only revealed
runs.

`pad` carries `pad_n` exactly when the proof still has unwritten padding
(`unwritten > 0`); a verifier needs it to recompute the padding hashes of
section 3.3. It discloses nothing about any leaf: it is independent of the GGM
tree and only blinds padding. Proofs with `unwritten = 0`—trees with `n` a
power of two and all redacted fork proofs—carry `pad = None`.

### 4.2 Canonical forms

- **Loose form** (what a writer emits for its own digest at leaf `k`, `n = k + 1`):
  `height = tree_height(n)`, `unwritten = 2^height − n`; one hidden run `[0, k)`
  (absent when `k = 0`) followed by one revealed run `[k, k + 1)`;
  `seed_mode = LooseStep`, `seeds = [seed(step_block(n))]` (16 octets),
  `pad = pad_n` if `unwritten > 0` (16 octets) and `None` otherwise,
  `hashes = [H(b) for b in cover(0, k)]` (`popcount(k)` hashes). An embedding
  MAY omit `height`, `unwritten`, `run_lengths`, and `seed_mode` on this form,
  since `k` determines them.
- **Full tree:** one revealed run covering `[0, n)`; `seed_mode = Prefix`,
  `seeds = [seed(b) for b in cover(0, n)]` (`popcount(n) * 16` octets),
  `pad = pad_n` when `unwritten > 0`, `hashes = []`, one 64-octet Ed25519
  signature—for **any** `n`, not just powers of two.
- **Boundary slice (non-redacting):** a sliced proof (`hashes` non-empty) in an
  un-redacted history whose hidden leaves belong to other items of the same
  snapshot. Keeping `seed_mode = Prefix` (`seeds = cover(0, n)`), `unwritten`,
  and `pad` lets a third-party compactor later reunite split fragments into a
  single zero-hash full-tree proof (section 8.2).
- **Redacted slice:** any proof produced when excising digests for
  confidentiality (section 8.3), derived from an already-redacted proof, or
  retained as a standalone fallback under section 7.2. Redacted slices MUST use
  `seed_mode = Revealed`; fork-redacted slices also set `unwritten = 0` and
  `pad = None`, coalescing excised suffixes with unwritten padding into one
  hidden suffix.

### 4.3 `AdoptionRecord`

A writer that adopts `m >= 1` leaves when making a step attaches:

```text
AdoptionRecord {
    adopted:     Vec<AdoptedRun>,  // the m adopted digests, in leaf order
    extra_seeds: Vec<[u8; 16]>,    // seed per newly completed frontier block other than step_block(n)
}

AdoptedRun =
    | Digests(Vec<[u8; 32]>)
    | SeqRun { seq_id: [u8; 16], start: u64, count: u64 }
```

Because the plain Merkle tree requires only one signature per step,
`AdoptionRecord` carries **zero extra signatures**—only `<= floor_log2(m) + 1`
16-octet GGM seeds.

---

## 5. Stateless verification

Given a `Domain` `D`, a `PeakProof`, and a resolver for its `entries`, a
verifier MUST enforce every rule below; any violation invalidates the proof.

1. Require `author` to decode as a valid Ed25519 public key (section 2.1).
2. Require `height < 64` and `unwritten < 2^height`. Let
   `s = 2^height − unwritten` (`1 <= s <= 2^63`) be the span (section 4.1).
   Require `pad` to be present if and only if `unwritten > 0`.
3. Require `run_lengths` to be non-empty, every length `>= 1`, and the lengths
   to sum (without overflow) to `s`. Runs alternate in kind, starting hidden
   iff `first_hidden`. Require at least one revealed run and `entries.len()`
   equal to the total revealed length.
4. Validate `seed_mode`:
   - `Prefix`: require `seeds.len() == popcount(s)` and form the wide cover
     `cover(0, s)` zipped with `seeds`.
   - `LooseStep`: require `height == tree_height(s)`, `seeds.len() == 1`,
     `entries.len() == 1`, canonical loose `first_hidden`/`run_lengths`/`hashes`,
     and form the 1-block wide cover `[step_block(s)]` zipped with `seeds`.
   - `Revealed`: no wide cover; seeds are consumed sequentially across revealed
     cover blocks.
5. Initialize an empty `MerkleStack` (capacity 64), an optional
   `WideCoverCursor` (stack-allocated `<= 64`-entry `Peaks` + `SpineCache`),
   and `pos = 0`. For each run of length `c`:
   - **Hidden run:** for each block `(h, _)` of `cover(pos, c)` in order,
     consume the next element `x` of `hashes` and call
     `push_and_merge(stack, h, x)`. *(No GGM derivations are performed for
     hidden runs.)*
   - **Revealed run:** for each block `(h_b, p_b)` of `cover(pos, c)` in order:
     - Obtain `s_b`: if `wide_cursor` is present, derive `s_b` from the unique
       containing block in the wide cover via `SpineCache`; otherwise consume
       the next element of `seeds`.
     - Stream the `2^h_b` leaf salts of `(h_b, p_b, s_b)` left-to-right using
       `BlockSaltCursor` (`<= 63` frames). For each `salt`, consume the next
       entry `r` of `entries` and call
       `push_and_merge(stack, 0, BLAKE3_KEYED(K_LEAF, resolve(r) || salt))`.
   - Set `pos = pos + c`.
6. Require every element of `hashes`, `seeds` (when `seed_mode == Revealed`),
   and `entries` to have been consumed exactly once.
7. If `unwritten > 0`, for each block `(h, p)` of `cover(s, unwritten)` in
   order, call `push_and_merge(stack, h, U(pad, h, p))` (one hash per block, at
   most `H` hashes).
8. Require `stack` to hold exactly one entry, `(height, root)`.
9. Require strict Ed25519 verification of `signature` under `author` over
   `M(D, seq_id, height)` computed from `root`.

Verification is stateless, runs in a single left-to-right pass, and uses
under 8 KiB of working memory (excluding the Ed25519 check) with zero heap allocation and
`O(entries.len() + hashes.len() + height)` hashing work.

---

## 6. Signing protocol

### 6.1 Writer state

A `Writer` holds, **in memory only**:
- `domain`, `author`, `K_root` (zeroized on drop), and `seq_id`,
- `n`, the number of leaves appended so far (`0 <= n <= 2^63`), and
- the frontier roots of `cover(0, n)` (`<= 64` entries).

### 6.2 A step: adopt, append, sign

To append own digest `d` while adopting digests `x_0 … x_{m−1}` (`m >= 0`,
requiring `n + m + 1 <= 2^63`; otherwise start a new sequence per section 6.3):

1. The embedding verifies S1–S3 locally.
2. Append `x_0 … x_{m−1}` onto the frontier (`cover(0, k)` where `k = n + m`).
3. Snapshot the `popcount(k)` frontier roots as `own_left_hashes`.
4. Append `d` at index `k`, producing `cover(0, k + 1)`.
5. Let `H = tree_height(k + 1)` and `unwritten = 2^H − (k + 1)`. If
   `unwritten > 0`, derive `pad_{k+1}` (section 3.3). Fold `cover(0, k + 1)`
   followed by `U(pad_{k+1}, h, p)` over the blocks `(h, p)` of
   `cover(k + 1, unwritten)` to compute the single root `R_{k+1}` and signing
   message `M(D, seq_id, H)`.
6. Sign `M(D, seq_id, H)` **once** with Ed25519.
7. Derive GGM seeds for the newly completed frontier blocks `(h, p)` of
   `cover(0, k + 1)` with `p + 2^h > n`. The last is `step_block(k + 1)`
   (`own_seed`); any earlier ones (`m >= 1`) form `extra_seeds`.
8. Emit a canonical loose `PeakProof` (`SeedMode::LooseStep`,
   `seeds = [own_seed]`, `pad = pad_{k+1}` if `unwritten > 0`,
   `hashes = own_left_hashes`, `entries = [d]`, `signature`) plus an optional
   `AdoptionRecord` if `m >= 1`.
9. Set `n = k + 1`.

### 6.3 Sequence rotation and bounding incremental proof size

A writer MUST abandon its current sequence and start a new one with a fresh
`K_root` whenever its next own digest does not causally follow its previous own
digest, or if `n + m + 1` would exceed `2^63`.

Because loose proofs carry `popcount(k)` hashes (mean `½ log₂ k`), embeddings
with long-lived writer sessions SHOULD additionally rotate sequences at
fragment boundaries once `n` reaches a soft threshold `K_soft` (e.g., rotating
after a fragment-head commit when `n >= 1024`, with a hard cap `K_hard = 4096`).
Fragment-aligned rotation bounds mean loose commit hash overhead to `O(1)`
(~4–5 hashes) forever without splitting fragments across sequences.

### 6.4 Writer state is never persisted or shared

`K_root` and `n` MUST NOT be written to persistent storage, shared across
processes, restored from backups, or derived deterministically from the
long-term `SigningKey` alone. A restarted process starts a fresh sequence at
`n = 0`.

---

## 7. Receiver tracking: step admission, fallback, and advancement

For active sequences, a `SequenceTracker` tracks per `(author, seq_id)`:
- the contiguous verified leaf count `n`,
- `frontier`: `<= 64` `FrontierBlock { peak, root, seed }` entries matching
  `cover(0, n)` (no per-block signatures), and
- the single latest signed root `(height, unwritten, pad, root, signature)`.

### 7.1 Admitting a loose step

Given an admitted digest `c` carrying a statelessly verified loose proof at
leaf `k = n_new − 1` and optional `AdoptionRecord` (`m` adopted digests,
`extra_seeds`):

1. **Contiguity.** If `k < m` or `self.n != k − m`, fall back via section 7.2
   without blocking `c`.
2. **Causality and uniqueness.** Verify S1–S3 and resolve `SeqRun`s.
3. **Frontier update and seed consistency.** For each newly completed block
   `m_blk` of `cover(0, n_new)` with `end_excl > self.n` paired with its seed
   from `extra_seeds ++ [own_proof.seeds[0]]`:
   - Check `entry.seed == derive_subseed(m_blk, entry.peak)` for every merged
     stored `FrontierBlock` in `[m_blk.start, self.n)`, pushing `entry.root`.
   - Stream `[max(m_blk.start, self.n), m_blk.end_excl())` leaves and fold to
     `m_blk`'s root.
4. **Root consistency.** Fold the resulting `cover(0, n_new)` frontier plus
   `U(own_proof.pad, h, p)` over the blocks `(h, p)` of
   `cover(n_new, unwritten)` and require the result to equal `own_root`.
   *(Zero extra Ed25519 verifications are required.)*
5. **Commit.** Atomically update `n`, `frontier`, and the latest signed root
   (including `own_proof.pad`), which a snapshot exports for the full-tree form
   of section 4.2.

### 7.2 Fallback on sequence-step failure

If any check in section 7.1 fails, admit `c` without mutating tracker state by
converting `own_proof` via `convert_loose_to_fallback` (`SeedMode::Revealed`,
`seeds = [salt[k]]`, retaining `hashes`, `unwritten`, `pad`, and `signature`).

### 7.3 Advancing sequences from admitted fragment proofs

When syncing compacted fragments, `SequenceTracker` MAY advance from `self.n`
to any `target_n > self.n` given a verified `SeedMode::Prefix` proof whose
`seeds` match `cover(0, target_n)` and whose digests for `[self.n, target_n)`
are known, checking seed consistency against `[0, self.n)` and verifying that
the folded root (padding blinded by the proof's `pad`) equals `verified.root`.

---

## 8. Third-party operations (no private key required)

### 8.1 Slicing

Given a verified `PeakProof`, a non-empty subset `T` of its revealed leaves,
and `redact: bool`:

1. **Rebuild.** Require `pad` to be present iff `unwritten > 0`. Replay
   `[0, n)` AND the padding blocks `U(pad, h, p)` of `cover(n, unwritten)` into
   `TrackedMerkleStack`, recording every pushed and merged `(block, hash)`.
2. **Run-interval partitioning (`O(|entries| + |hashes| + H)`).** Walk input
   runs in `[0, n)` left-to-right, partitioning revealed runs by `T` and
   coalescing adjacent segments. When `redact == true` and `unwritten > 0`,
   append a hidden segment of length `unwritten` (coalescing with any trailing
   hidden segment) and set `unwritten' = 0`.
3. **Hashes.** Emit `tracked.lookup(b)` for each block `b` of `cover(x, c)` in
   each output hidden run.
4. **Seeds:**
   - `redact == false` (permitted on `SeedMode::Prefix`, or `LooseStep` when
     `n == 1`): set `seed_mode = Prefix`, `unwritten' = unwritten`,
     `pad' = pad`, and keep `seeds = cover(0, n)`.
   - `redact == true`: set `seed_mode = Revealed`, `unwritten' = 0`,
     `pad' = None`, derive `seed(b)` for each block `b` of `cover(x, c)` in
     each output revealed run, and omit every wider seed and `pad` from the
     output. The padding hashes survive only inside the hidden-suffix hashes
     of step 3.

### 8.2 Compaction (assembling and reuniting trees)

- **Reunite:** Given any verified `SeedMode::Prefix` proof for `(H, unwritten)`
  (`n = 2^H − unwritten`) and all `n` leaf digests `[0, n)`, emit **one**
  zero-hash full-tree proof (`hashes = []`, `seeds = cover(0, n)`, the same
  `pad`, 1 signature) and retire all earlier signatures from the same sequence.
- **Boundary slice:** For a fragment covering a subset `F ⊂ [0, n)`, slice the
  `SeedMode::Prefix` proof to `F` with `redact = false`, preserving
  `cover(0, n)` so later super-fragment compaction can reunite it cleanly.

### 8.3 Forking and redaction

To fork an admitted history to an ancestor-closed commit set `D`:
1. Retain verbatim any fragment wholly inside `D` (re-slicing with
   `redact = true` if any proof extends outside `D`).
2. Drop items disjoint from `D`.
3. Decompose straddling fragments inside `D` and slice all covering proofs with
   `redact = true`, setting `seed_mode = Revealed`, `unwritten = 0`,
   `pad = None`, and omitting all seeds covering leaves outside `D`.
4. **Destroy every unredacted copy.** Slicing produces new proofs; it does not
   alter its inputs. The party performing the fork MUST delete, from memory and
   from storage, every item that still carries seeds or a pad covering leaves
   outside `D`: the source proofs, loose proofs of commits outside `D`, and any `SequenceTracker` state for the affected sequences.
   Redaction gives no protection against a party that retains such a copy, or
   that received one before the fork.

---

## 9. Security and privacy

Under Ed25519 existential unforgeability and the collision resistance, preimage
resistance, and PRF security of keyed BLAKE3:

- **Authenticity:** Accepting a `PeakProof` under domain `D` establishes that
  `author` signed `(root, seq_id, H)` committing to every revealed digest.
  Distinct domain keys separate `K_LEAF`, `K_NODE`, `K_UNWRITTEN`, `K_PAD`,
  `K_SIGN(D)`, `K_SEQ`, `K_GGM_L`, and `K_GGM_R`.
- **Redaction confidentiality & count hiding:** After `redact = true`, every
  excised leaf is blinded by an independent 128-bit salt whose ancestor seeds
  are erased, AND `unwritten` is collapsed to `0` and `pad` is dropped, hiding
  both the excised digests and the exact pre-fork leaf count `n` within
  `(2^(H-1), 2^H]`. Count hiding rests on the pad being dropped: some blocks
  of the hidden suffix's cover may lie wholly in `[n, 2^H)`, and their hashes
  are padding hashes `U(pad_n, h, p)`. Were padding a public function of
  `(h, p)` (as a static `UNWRITTEN[h]` would be), such a block would be
  recognisable and would pin `n` to a sub-range; for example, `H = 10`,
  `n = 600`, kept leaves `0..=520` would expose the padding blocks `(7, 640)`
  and `(8, 768)`, pinning `n` to `(576, 640]`. Since `pad_n` is a PRF output
  under the secret `K_root`, never derivable from any disclosed GGM seed, and
  absent from the redacted proof, padding hashes are indistinguishable from
  excised-leaf and node hashes. Consequently, with `r` the last kept leaf, the
  redacted proof has the same shape (`height`, runs, hash and seed counts) for
  every candidate `n > r` with `tree_height(n) = H`, and its hidden hashes are
  pseudorandom whichever candidate is the true one. Anyone who holds an
  unredacted proof for the same signature (which carries `pad_n` and
  `unwritten`) already knows `n`; redaction does not hide `n` from them.
- **Warning on unsalted auxiliary host indexes:** Any host Bloom/Fuse filter or
  database index keyed by unsalted digests MUST be rebuilt solely from `D` on a
  redacted fork.

---

## 10. Overheads summary

| Quantity | Bound |
| --- | --- |
| Signature / seed / hash / `seq_id` | 64 / 16 / 32 / 16 octets |
| Full-tree proof for **any** leaf count `n` | `64 + 16 · popcount(n)` octets (1 signature, 0 hashes), plus 16 octets of `pad` when `n` is not a power of two |
| Own loose proof at leaf `k` (`m = 0`, `n = k + 1`) | `80 + 32 · popcount(k)` octets when `n` is a power of two, `96 + 32 · popcount(k)` octets otherwise (bounded to `O(1)` by fragment-aligned rotation) |
| Unredacted proof (`Prefix`, `LooseStep`, or fallback) with `unwritten > 0` | 16 octets of `pad` on top of its seeds, hashes, and signature; redacted fork proofs carry none |
| Adoption step (`m >= 1`) | **1 signature** + `<= 16 · (floor_log2(m) + 1)` octets of `extra_seeds` |
| Stateless verifier working memory | under 8 KiB (excluding the Ed25519 check), zero heap allocation |
| Writer / active tracker state | `<= 64` frontier entries (about 3 KiB per writer, about 4 KiB per tracked `seq_id`) |
| Slicing time & memory | `O(entries.len() + hashes.len() + H)` |
