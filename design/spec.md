# Twin Peaks Signatures

Status: draft specification. The protocol version is the `twinpeaks-v2`
prefix of the domain-separation strings in section 2.2; any change that alters
a hash or the signed message changes that prefix.

## Motivation

Authenticated commit graphs avoid keeping one signature per edit by
compacting signatures: once many commits are bundled into a fragment, a single
signature transitively authenticates every commit by that author inside it.
This breaks down when a history is forked at an earlier point and everything
after the fork is discarded. A fragment that straddles the fork point loses
the commits leading up to its covering signature, and the usual workarounds
either leak the discarded history or grow linearly with it.

Twin Peaks places a thin layer between an author's signatures and their
digests. Each writer (one process holding the author's key) keeps an
ephemeral sequence: an append-only list of 32-octet digests. The digests are
the leaves of a binary Merkle tree of height `H` over `[0, 2^H)`, padded on the
right with padding hashes blinded by a per-signature pad, and each leaf is
blinded by a salt drawn from a GGM seed tree. When a writer appends a digest
(plus any adopted same-author digests), it signs the root of that one tree,
which covers all `n` leaves written so far. The terms used here are defined in
the glossary of section 1. The result:

- Incremental signing with one signature per step. A step costs exactly one
  signature, however many digests it adopts. A loose proof at leaf `k`
  carries `popcount(k)` left-sibling hashes and no right-sibling hashes, one
  32-octet step seed, and a 32-octet pad when `k + 1` is not a power of two.
  It verifies statelessly in `O(log k)` hashes and constant memory.
- Single-proof compaction for any `n`. Each signature covers every earlier
  leaf of its sequence, so the latest one makes all earlier ones redundant.
  Any prefix `[0, n)`, not only powers of two, compacts into one full-tree
  proof with no hashes, one signature and `popcount(n)` 32-octet prefix
  seeds covering `[0, n)` and no leaf `>= n`, plus a 32-octet pad when `n` is
  not a power of two.
- Keyless reunification. Boundary slices keep the prefix seeds and the pad, so
  any party can reunite the fragments of a split sequence into one full-tree
  proof without the author's private key (section 8.2).
- Keyless slicing and redaction. Any party can cut a signed proof down to any
  non-empty subset of its revealed leaves in time proportional to the revealed
  entries and the proof size, never `O(2^H)`. A redacted proof omits every
  seed covering an excised leaf, so excised digests stay hidden behind 256-bit
  salts. It also merges the padding into the trailing hidden run
  (`unwritten = 0`) and drops the pad, so it hides the pre-fork leaf count `n`
  within `(2^(H-1), 2^H]` (sections 8.1, 9.3 and 9.4). Both properties hold
  only once every unredacted copy is destroyed (section 8.3).
- Concurrency without coordination or persisted writer state. Several
  processes may sign with the same key at once (browser tabs, workers, or
  restarted servers). Each keeps its own in-memory sequence and shares no
  mutable state. A writer may adopt same-author digests made by other writers
  into its own sequence, and embeddings can bound the size of loose proofs by
  rotating writer sequences at fragment boundaries (section 6.3).

## Informal overview

After `n` leaves (`1 <= n <= 2^63`), let `H = tree_height(n)` and
`unwritten = 2^H - n`. The Merkle tree has `2^H` leaves:
- Written leaves `i in [0, n)` have
  `H(0, i) = BLAKE3_KEYED(K_LEAF, d_i || salt[i] || seq_id)`.
- Unwritten leaves `[n, 2^H)` are tiled by the blocks `(h, p)` of
  `cover(n, unwritten)`, each with the blinded padding hash
  `U(pad_n, h, p) = BLAKE3_KEYED(K_UNWRITTEN, pad_n || seq_id || BE1(h) || BE8(p))`, where
  `pad_n` is a 32-octet per-signature pad derived from the writer's root seed,
  `seq_id` and `n`.

```text
                       R_6  σ6  (H=3, n=6, unwritten=2)
                      /                                \
            [0, 4)                                    [4, 8)
           /      \                                  /      \
       [0, 2)    [2, 4)                          [4, 6)    U(pad_6, 1, 6)
        /  \      /  \                            /  \
      L0    L1  L2    L3                        L4    L5
```

The loose proof a writer emits for each of its first eight leaves (no
adoption), with the hashes it carries, its step seed and its pad:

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

Every proof has the same shape: one signed Merkle tree of height `H` with
`unwritten` trailing unwritten leaves, whose span `[0, s)`
(`s = 2^H - unwritten`) is partitioned left to right into alternating hidden
and revealed runs. A proof that has not been redacted has `s = n`; a redacted
proof has `unwritten = 0` and so `s = 2^H`. One stateless single-pass
verification procedure (section 5) handles loose proofs, full-tree proofs,
boundary slices, redacted proofs and fallback forms, in bounded working memory
and without heap allocation.

---

## 1. Scope and conventions

This specification lets an **author**, identified by a 32-octet author ID `A`
(section 2.1), incrementally authenticate opaque 32-octet **digests** (such as commit hashes)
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

### Glossary

Each term is defined once, in the section given in parentheses; this list
only summarises.

- **block**: an aligned dyadic leaf interval `(h, p)`, the leaves
  `[p, p + 2^h)` (conventions above).
- **cover**: `cover(x, rem)`, the minimal list of blocks tiling
  `[x, x + rem)`, left to right (section 3.2).
- **peaks(n)**: `cover(0, n)`, the `popcount(n)` blocks tiling `[0, n)`,
  tallest first (conventions above).
- **writer**: one process that signs with the author's key and holds one
  sequence at a time (section 3.1).
- **sequence**: a writer's append-only list of leaf digests, with its secret
  root seed `K_root` and public sequence ID `seq_id`; `n` is its leaf count
  (section 3.1).
- **seed**: the 32-octet value `seed(h, p)` of node `(h, p)` of a sequence's
  GGM tree; it yields the seed of every block inside `(h, p)` (section 3.2).
- **salt**: `salt[i] = seed(0, i)`, the seed that blinds the digest of leaf
  `i` in its leaf hash (sections 3.2 and 3.3).
- **pad**: `pad_n`, the 32-octet per-signature value, derived from `K_root`,
  `seq_id` and `n` and not part of the GGM tree, that blinds the padding hashes of the
  tree signed at `n` (section 3.3).
- **span**: of a proof, `s = 2^height − unwritten`, the leaves `[0, s)` that
  its runs partition. It equals the writer's leaf count `n` except on a
  proof redacted by section 8.1, where it is `2^height` (section 4.1).
- **run**: a maximal stretch of a proof's span whose leaves are all
  **hidden** (carried as the hashes of its cover) or all **revealed** (carried
  as entries) (section 4.1).
- **frontier**: the blocks of `peaks(n)` together with their subtree roots
  (and, in a tracker, their seeds), from which a writer or tracker extends a
  sequence (sections 6.1 and 7).
- **prefix seeds**: the `popcount(n)` seeds of the blocks of `peaks(n)`,
  carried by `SeedMode::Prefix` proofs (section 4.1).
- **covering seeds**: the `(block, seed)` pairs from which a verifier derives
  revealed salts: the prefix seeds of a `Prefix` proof, or the step seed of a
  `LooseStep` proof (section 5, step 4).
- **loose proof**: the proof a writer emits for its own digest at leaf `k`,
  carrying the step seed `seed(step_block(k + 1))` and the `popcount(k)` hashes
  of `cover(0, k)` (section 4.2).
- **full-tree proof**: a proof with one revealed run over `[0, n)`, the prefix
  seeds and no hashes (section 4.2).
- **boundary slice**: a sliced proof that keeps the prefix seeds, `unwritten`
  and the pad, so that it can later be reunited (sections 4.2 and 8.1).
- **redacted proof**: a proof in `SeedMode::Revealed`, which carries seeds
  only for blocks of revealed leaves (section 4.2). Redaction by section 8.1
  also sets `unwritten = 0` and drops the pad; a fallback form keeps them.
- **fallback form**: a loose proof converted to `SeedMode::Revealed` with its
  step seed replaced by its leaf's salt, kept when a tracker cannot admit the
  step (section 7.2).
- **author ID**: the 32-octet value `A` that names an author, computed from the
  author's public key (section 2.1).
- **statement**: the 32-octet message `M` that the author signs. It commits to
  the domain, the author ID, the sequence, the height and the root (section
  3.4).
- **tracker**: a receiver's state for one `(author, seq_id)`: the verified
  leaf count, the frontier and the latest signed root (section 7).

---

## 2. Cryptographic primitives and domain separation

### 2.1 Signature scheme

Twin Peaks does not fix a signature scheme. A protocol that embeds it MUST fix
exactly one, and MUST change scheme only by changing its own version. No proof
carries an algorithm identifier, and peers do not negotiate one.

The scheme signs 32-octet statements (section 3.4) and MUST have these
properties:

- It is existentially unforgeable under chosen-message attack.
- Verification is a deterministic function of the public key, the statement and
  the signature, so that all peers agree on which signatures are valid.

A signing key MUST NOT be used with any other scheme, nor to sign data that
could be mistaken for a statement.

A scheme also defines the **author ID** of a public key: 32 octets, computed so
that finding two keys with the same ID is infeasible. A scheme whose public keys
are 32 octets long MAY use the key itself; any other scheme uses a
collision-resistant hash of the key. A verifier obtains public keys by means outside this specification, and MUST
check that a key's author ID is the one in the proof before using it.

One statement can have several valid signatures, for example because signing is
randomized. Embeddings MUST NOT use signature octets to identify a proof or to
decide whether two proofs are equal.

Appendix B gives a recommended scheme.

### 2.2 BLAKE3 keyed domain separation

All hashes use BLAKE3 in keyed mode, `BLAKE3_KEYED(key, msg)`, producing 32
octets. Six internal domain keys are fixed 32-octet constants derived once
with BLAKE3's `derive_key(context, "")`, and the root-signing key `K_SIGN(D)`
binds an application-specific domain `app_domain`:

| Key | Derivation | Message layout | Bytes |
| --- | --- | --- | ---: |
| `K_LEAF` | `derive_key("twinpeaks-v2 leaf", "")` | `digest(32) \|\| salt(32) \|\| seq_id(16)` | 80 |
| `K_NODE` | `derive_key("twinpeaks-v2 node", "")` | `left(32) \|\| right(32)` | 64 |
| `K_UNWRITTEN` | `derive_key("twinpeaks-v2 unwritten", "")` | `pad(32) \|\| seq_id(16) \|\| BE1(h) \|\| BE8(p)` | 57 |
| `K_PAD` | `derive_key("twinpeaks-v2 pad", "")` | `k_root(32) \|\| seq_id(16) \|\| BE8(n)` | 56 |
| `K_SIGN(D)` | `derive_key("twinpeaks-v2 root", app_domain)` | `root(32) \|\| seq_id(16) \|\| BE1(H) \|\| author(32)` | 81 |
| `K_GGM_L` | `derive_key("twinpeaks-v2 ggm-left", "")` | `seed(32) \|\| seq_id(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 57 |
| `K_GGM_R` | `derive_key("twinpeaks-v2 ggm-right", "")` | `seed(32) \|\| seq_id(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 57 |

Leaf messages and the statement take two BLAKE3 compressions; every other
message is at most 64 octets and takes one. All outputs, including seeds, salts
and pads, are the full 32 octets. The `seq_id` in the leaf, padding, pad and GGM
messages is the sequence ID of section 3.1, binding every seed, salt, pad and
leaf hash to the sequence it belongs to. Every hash of a secret includes it, so
a guess at a secret can be checked against one sequence only.

The default domain uses `app_domain = ""`. Applications that share signing keys
across protocols SHOULD select a distinct non-empty `app_domain` (for example,
`"stockfoil-v1"`) so proofs from one protocol can never verify under another.

---

## 3. Constructions

### 3.1 Writers and sequences

A **writer** is a single process that signs with the author's key. Each writer
has one **sequence**: a list of leaf digests `d_0, d_1, …` (with leaf count
`n <= 2^63`), a fresh, uniformly random 16-octet **sequence ID** `seq_id`, and a
fresh, uniformly random 32-octet root seed `K_root`.

The sequence ID is public; `K_root` is secret to the writer and is never
shared, persisted, derived deterministically from the signing key, or reused
(section 6.4). The two MUST be drawn independently. In particular `seq_id` MUST
NOT be computed from `K_root`: whoever collected many sequence IDs could then
check one guess at a root seed against all of them at once.

A sequence ID MUST NOT be reused for another sequence, including one that the
same writer starts later.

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

A verifier cannot check these rules; they are obligations on the writer, and
the guarantees of section 9 assume that honest writers keep them. What each
one is for:

- S1 is what lets a verifier read "revealed in a proof under key `A`" as
  "a commit by `A`". Own and adopted leaves look the same in a proof, so an
  adopted digest by anyone else would be attributed to `A`.
- S2 makes forks cut sequences cleanly. Let `D` be an ancestor-closed set
  of commits and let leaf `j` be an own leaf whose commit is in `D`. Every
  earlier leaf is an ancestor of that commit, so every leaf `i <= j` is in `D`
  as well. Two consequences follow:
  - The part of a sequence kept by a fork is a prefix ending at the last kept
    own leaf, plus possibly some adopted leaves after it. What is excised is
    therefore (almost) a suffix, so a redacted proof needs few hidden runs
    and the excised leaves coalesce with the padding (section 8.1).
  - A loose proof for an own leaf at index `k` discloses the seed of
    `step_block(k + 1)`, which covers only leaves `<= k`. Those are all in
    any fork that keeps leaf `k`, so the loose proof of a kept commit never
    discloses the salt of a discarded one and can be kept in the fork as is.

  If a writer breaks S2, slicing and verification still work, but a loose
  proof kept in a fork may disclose salts of discarded leaves.
- S3 keeps commits and leaf positions in one-to-one correspondence within
  a sequence, so that selecting leaves by commit, as forking does, is
  unambiguous. (For own leaves it already follows from S2, since no commit is
  its own strict ancestor.)

### 3.2 GGM salt tree and streaming block derivation

Each sequence has a binary seed tree rooted at height 64, position 0 with seed
`K_root`. Every derivation in the tree includes the sequence's `seq_id`
(section 3.1). For any node `(h, p)` with `h > 0`, let `c = h − 1` and
`mid = p + 2^c`. Its children are:

```text
seed(c, p)   = BLAKE3_KEYED(K_GGM_L, seed(h, p) || seq_id || BE1(c) || BE8(p))
seed(c, mid) = BLAKE3_KEYED(K_GGM_R, seed(h, p) || seq_id || BE1(c) || BE8(mid))
```

The salt of leaf `i` is `salt[i] = seed(0, i)`.

For a block `(h_sub, p_sub)` contained in a block `(h_anc, p_anc)` whose seed
`s_anc` is known (`0 <= h_sub <= h_anc <= 64`) in the sequence `seq_id`,
`derive_subseed` walks down the tree in `h_anc − h_sub` hashes:

```text
derive_subseed(seq_id, (h_anc, p_anc), s_anc, (h_sub, p_sub)):
    (h, p, s) = (h_anc, p_anc, s_anc)
    while h > h_sub:
        c   = h − 1
        mid = p + 2^c
        if p_sub < mid:
            s = BLAKE3_KEYED(K_GGM_L, s || seq_id || BE1(c) || BE8(p))
        else:
            s = BLAKE3_KEYED(K_GGM_R, s || seq_id || BE1(c) || BE8(mid))
            p = mid
        h = c
    return s
```

so `seed(h_sub, p_sub) = derive_subseed(seq_id, (h_anc, p_anc), seed(h_anc, p_anc), (h_sub, p_sub))`.
The **leaf salts** of a block `(h, p)` with seed `s_b` are
`derive_subseed(seq_id, (h, p), s_b, (0, i))` for `i = p, …, p + 2^h − 1`, in
that order.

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
`unwritten = 2^H − n`), if `unwritten > 0` the writer derives a 32-octet
**pad** directly from its root seed:

```text
pad_n = BLAKE3_KEYED(K_PAD, K_root || seq_id || BE8(n))
```

`pad_n` is per-`n`, not per-sequence: every signature in a sequence blinds its
padding with a different pad. It is not a node of the GGM tree, so no disclosed
GGM seed (section 4.1) reveals it.

```text
H(0, i)  = BLAKE3_KEYED(K_LEAF, d_i || salt[i] || seq_id)          for 0 <= i < n
H(h, p)  = U(pad_n, h, p)                                          for (h, p) in cover(n, unwritten)
H(h, p)  = BLAKE3_KEYED(K_NODE, H(h − 1, p) || H(h − 1, p + 2^(h−1)))  for other nodes (h > 0)
                                                                   not inside a padding block
U(pad, h, p) = BLAKE3_KEYED(K_UNWRITTEN, pad || seq_id || BE1(h) || BE8(p))
```

Padding is defined only on the blocks of `cover(n, unwritten)`: these tile
`[n, 2^H)`, and no hash is assigned to unwritten leaves or sub-blocks below
them. `U` is not recursively consistent (`U(pad, h, p)` is not the node hash of
two padding children), and need not be, since every party folds padding at
exactly the blocks of `cover(n, unwritten)`.

### 3.4 Tree root and statement

After `n` leaves (`1 <= n <= 2^63`), let `H = tree_height(n)` and
`R_n = H(H, 0)`. The writer signs one message, the **statement**:

```text
M(D, A, seq_id, H) = BLAKE3_KEYED(K_SIGN(D), R_n || seq_id || BE1(H) || A)
σ_n                = Sign(sk_A, M(D, A, seq_id, H))
```

Binding `D`, `seq_id`, and `H` prevents cross-protocol replay, height
confusion, subtree substitution, and cross-sequence replay. Binding the author
ID `A` stops a signature from being claimed for another author, whether or not
the signature scheme prevents that itself. The message
deliberately does not bind `n`: when a proof is redacted for a fork, excised commits
`[r + 1, n)` and unwritten padding `[n, 2^H)` coalesce into a single hidden run
`[r + 1, 2^H)` (`unwritten = 0`) and the pad is dropped, hiding the exact
pre-fork leaf count `n` (section 9). Only the padding contribution to `R_n`
depends on `pad_n`; the signed message layout is unchanged. Domain separation
between `K_LEAF`, `K_NODE`, and `K_UNWRITTEN` prevents forging a real leaf in
`[n, 2^H)` or substituting a padding hash for a written leaf or node.

### 3.5 Folding blocks into a root

Every party computes a root the same way: by feeding block hashes, in
left-to-right leaf order, into a stack of `(height, hash)` entries that merges
equal-height neighbours.

```text
push(stack, h, x):
    while stack is non-empty and top(stack).height == h:
        require h < 63
        (_, left) = pop(stack)
        x = BLAKE3_KEYED(K_NODE, left || x)
        h = h + 1
    require stack holds fewer than 64 entries
    append (h, x) to stack
```

A failed `require` rejects the input. A sequence of blocks **folds to** `R` at
height `H` when, starting from the empty stack and calling `push` for each
block in order, the stack ends holding exactly the one entry `(H, R)`. When
the blocks tile `[0, 2^H)` and carry the hashes of section 3.3, `R = H(H, 0)`.

Note (non-normative): an implementation need not stop at a failed `require`.
It may instead carry on, leaving two height-63 entries unmerged or appending
to a stack of 64 entries: once a `require` has failed, the stack never again
reduces to a single entry, so the sequence does not fold to any root. The
formal specifications in this repository are written that way.

---

## 4. Proof structure

### 4.1 `PeakProof` and `SeedMode`

A `PeakProof` authenticates a non-empty subset of the leaves of one signed
tree of height `H`. Its **span** is `s = 2^H − unwritten >= 1`, and `[0, s)` is
partitioned left to right into alternating hidden and revealed runs.

The span is a property of the proof; `n` remains the writer's leaf count. On
every proof that has not been through redaction (section 8.1), including a
fallback form, `unwritten = 2^H − n` and so `s = n`. A proof redacted by
section 8.1 has `unwritten = 0` and so `s = 2^H >= n`: its
trailing hidden run covers the excised leaves and the padding together, and
the proof does not reveal `n`.

```text
enum SeedMode {
    Revealed,   // redacted: one seed per block of cover(pos, c) for each revealed run
    Prefix,     // unredacted: cover(0, n) seeds (popcount(n) seeds covering [0, n))
    LooseStep,  // unredacted loose step: one seed for step_block(n) = (ctz(n), n - 2^ctz(n))
}

PeakProof<DigestRef> {
    author:       [u8; 32],       // author ID A
    seq_id:       [u8; 16],
    height:       u8,             // H in 0..63
    unwritten:    u64,            // u in 0..2^H; span s = 2^H - u >= 1
    pad:          Option<[u8; 32]>, // pad_n; present iff unwritten > 0
    first_hidden: bool,           // kind of the first run
    run_lengths:  Vec<u64>,       // each >= 1; kinds alternate; sum = s
    seed_mode:    SeedMode,
    seeds:        Vec<[u8; 32]>,  // per SeedMode
    hashes:       Vec<[u8; 32]>,  // for each hidden run [x, x+c): H(b) for b in cover(x, c)
    entries:      Vec<DigestRef>, // one per revealed leaf, in order
}
```

A `PeakProof` does not contain a signature. It determines a statement, and is
**authenticated** by a signature of its author on that statement. An embedding
stores and transmits the two together. Proofs with the same statement, such as
slices of one proof, can share one copy of the signature. Below, "a proof and
its signature" means such a pair.

No valid `SeedMode` exposes a GGM seed covering any unwritten leaf `>= n`:
`Prefix` exposes only the prefix seeds (`cover(0, n)`, covering `[0, n)`),
`LooseStep` exposes only the step seed (`step_block(n) ⊆ [0, n)`), and
`Revealed` exposes only seeds of blocks inside revealed runs.

`pad` carries `pad_n` exactly when the proof still has unwritten padding
(`unwritten > 0`); a verifier needs it to recompute the padding hashes of
section 3.3. It discloses nothing about any leaf: it is independent of the GGM
tree and only blinds padding. Proofs with `unwritten = 0` (trees with `n` a
power of two, and all redacted proofs produced for a fork) carry
`pad = None`.

### 4.2 Canonical forms

- **Loose proof** (what a writer emits for its own digest at leaf `k`, `n = k + 1`):
  `height = tree_height(n)`, `unwritten = 2^height − n`; one hidden run `[0, k)`
  (absent when `k = 0`) followed by one revealed run `[k, k + 1)`;
  `seed_mode = LooseStep`, `seeds = [seed(step_block(n))]` (32 octets),
  `pad = pad_n` if `unwritten > 0` (32 octets) and `None` otherwise,
  `hashes = [H(b) for b in cover(0, k)]` (`popcount(k)` hashes). An embedding
  MAY omit `height`, `unwritten`, `run_lengths`, and `seed_mode` on this form,
  since `k` determines them.
- **Full-tree proof:** one revealed run covering `[0, n)`; `seed_mode = Prefix`,
  `seeds = [seed(b) for b in cover(0, n)]` (`popcount(n) * 32` octets),
  `pad = pad_n` when `unwritten > 0`, `hashes = []`. This form exists for every `n`, not only powers of two.
- **Boundary slice (non-redacting):** a sliced proof (`hashes` non-empty) in an
  unredacted history whose hidden leaves belong to other items of the same
  snapshot. Keeping `seed_mode = Prefix` (`seeds = cover(0, n)`), `unwritten`,
  and `pad` lets a third-party compactor later reunite split fragments into a
  single full-tree proof (section 8.2).
- **Redacted proof:** any proof produced when excising digests for
  confidentiality (section 8.3), derived from an already-redacted proof, or
  retained as a standalone fallback under section 7.2. Redacted proofs MUST use
  `seed_mode = Revealed`; redacted proofs produced for a fork also set `unwritten = 0` and
  `pad = None`, coalescing excised suffixes with unwritten padding into one
  hidden suffix.

### 4.3 Adoption data

A writer that adopts `m >= 1` digests in a step publishes, alongside the loose
proof for its own digest, the **adoption data**:

```text
adopted:     Vec<[u8; 32]>,   // the m adopted digests, in leaf order
extra_seeds: Vec<[u8; 32]>,   // seed of each newly completed frontier block other than step_block(n)
```

A step is signed once however many digests it adopts, so adoption costs no
extra signatures: only `<= floor_log2(m) + 1` 32-octet seeds. How an embedding
carries `adopted` on the wire is its own concern; it may, for example, refer
to digests the receiver already has instead of repeating them, provided the
receiver recovers the same `m` digests in the same order.

---

## 5. Stateless verification

Given a `Domain` `D`, a `PeakProof`, a resolver for its `entries`, a public key
and a signature, a verifier MUST enforce every rule below; any violation
invalidates the proof. Steps 2 to 8 need no key and yield the statement. A proof
that has passed only those steps is well formed but **unauthenticated**: it says
nothing about what the author signed, and MUST NOT be relied on.
A verifier MUST reject the proof if any revealed entry cannot be resolved to a
digest.

1. Require the author ID of the public key to equal `author` (section 2.1).
2. Require `height < 64` and `unwritten < 2^height`. Let
   `s = 2^height − unwritten` (`1 <= s <= 2^63`) be the span (section 4.1).
   Require `height == tree_height(s)`, in every seed mode. Require `pad` to be
   present if and only if `unwritten > 0`.
3. Require `run_lengths` to be non-empty, every length `>= 1`, and the lengths
   to sum (without overflow) to `s`. Runs alternate in kind, starting hidden
   iff `first_hidden`. Require at least one revealed run and `entries.len()`
   equal to the total revealed length.
4. Validate `seed_mode` and determine the **covering seeds**, a list of
   `(block, seed)` pairs from which revealed salts are derived:
   - `Prefix`: require `seeds.len() == popcount(s)`. The covering seeds are the
     blocks of `cover(0, s)` paired in order with `seeds`.
   - `LooseStep`: require `seeds.len() == 1` and `entries.len() == 1`. If `s == 1`, require `first_hidden == false`,
     `run_lengths == [1]` and `hashes` empty; otherwise require
     `first_hidden == true` and `run_lengths == [s − 1, 1]`. The covering seeds
     are the single pair `(step_block(s), seeds[0])`.
   - `Revealed`: there are no covering seeds; `seeds` is consumed in order,
     one per block of each revealed run.
5. Start with an empty stack (section 3.5) and `pos = 0`. For each run of
   length `c`, in order:
   - Hidden run: for each block `(h, _)` of `cover(pos, c)` in order,
     consume the next element `x` of `hashes` and call `push(stack, h, x)`.
   - Revealed run: for each block `b` of `cover(pos, c)` in order:
     - Obtain its seed `s_b`. With covering seeds, require some pair `(B, s_B)`
       among them with `b` contained in `B`, and let
       `s_b = derive_subseed(seq_id, B, s_B, b)`. Without, consume the next
       element of `seeds`.
     - For each leaf salt of `(b, s_b)` in order (section 3.2, under the
       proof's `seq_id`), consume the next entry `r` of `entries` and call
       `push(stack, 0, BLAKE3_KEYED(K_LEAF, resolve(r) || salt || seq_id))`.
   - Set `pos = pos + c`.
6. Require every element of `hashes`, `seeds` (when `seed_mode == Revealed`),
   and `entries` to have been consumed exactly once.
7. If `unwritten > 0`, for each block `(h, p)` of `cover(s, unwritten)` in
   order, call `push(stack, h, U(pad, h, p))`.
8. Require the stack to hold exactly one entry `(height, root)`; that is, the
   blocks fed in steps 5 and 7 fold to `root` at `height`.
9. Require the signature to be valid under the public key for the statement
   `M(D, author, seq_id, height)` computed from `root`.

Verification is stateless and runs in a single left-to-right pass, with
`O(entries.len() + hashes.len() + height)` hashing work: hidden runs and
padding cost one `push` per cover block, never one per leaf.

*Implementation note (non-normative).* The stack never holds more than 64
entries, and leaf salts of a block can be produced by a depth-first walk
holding at most 63 pending seeds, so a verifier needs no heap allocation. The
reference implementation uses under 8 KiB of working memory, excluding the
signature check. Its `MerkleStack`, `BlockSaltCursor` and `SpineCache` types
implement the stack, the salt walk, and a cache for repeated `derive_subseed`
calls under the same covering seed.

---

## 6. Signing protocol

### 6.1 Writer state

A writer holds, in memory only:
- `domain`, `author`, `K_root` (zeroized on drop), and `seq_id`,
- `n`, the number of leaves appended so far (`0 <= n <= 2^63`), and
- the frontier roots of `cover(0, n)` (`<= 64` entries).

The reference implementation's writer (`Writer`, and `FrontierWriter`, the
same without the digest of every leaf) also keeps the signature of its latest
step, so that it can emit the full-tree form of section 4.2 for its own
sequence.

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
   message `M(D, A, seq_id, H)`.
6. Sign the statement `M(D, A, seq_id, H)` once.
7. Derive GGM seeds for the newly completed frontier blocks `(h, p)` of
   `cover(0, k + 1)` with `p + 2^h > n`. The last is `step_block(k + 1)`
   (`own_seed`); any earlier ones (`m >= 1`) form `extra_seeds`.
8. Emit a canonical loose `PeakProof` (`SeedMode::LooseStep`,
   `seeds = [own_seed]`, `pad = pad_{k+1}` if `unwritten > 0`,
   `hashes = own_left_hashes`, `entries = [d]`) with the signature, plus, if
   `m >= 1`, the adoption data of section 4.3.
9. Set `n = k + 1`.

### 6.3 Sequence rotation and bounding incremental proof size

A writer MUST abandon its current sequence and start a new one with a fresh
`seq_id` and `K_root` whenever its next own digest does not causally follow its previous own
digest, or if `n + m + 1` would exceed `2^63`.

Because loose proofs carry `popcount(k)` hashes (mean `½ log₂ k`), embeddings
with long-lived writer sessions SHOULD additionally rotate sequences at
fragment boundaries once `n` reaches a soft threshold `K_soft` (e.g., rotating
after a fragment-head commit when `n >= 1024`, with a hard cap `K_hard = 4096`).
Fragment-aligned rotation bounds the mean hash overhead of a loose proof to
`O(1)` (about 5 hashes) without splitting fragments across sequences.

### 6.4 Writer state is never persisted or shared

`K_root` and `n` MUST NOT be written to persistent storage, shared across
processes, restored from backups, or derived deterministically from the
long-term `SigningKey` alone. A restarted process starts a fresh sequence at
`n = 0`.

---

## 7. Receiver tracking: step admission, fallback, and advancement

For an active sequence a receiver MAY keep a **tracker** per
`(author, seq_id)`, holding:
- the contiguous verified leaf count `n`,
- the frontier: one `(block, root, seed)` entry per block of `cover(0, n)`
  (at most 64, with no per-block signatures), and
- the single latest signed root `(height, unwritten, pad, root, signature)`.

### 7.1 Admitting a loose step

Given an admitted digest `c` carrying a statelessly verified loose proof at
leaf `k = n_new − 1` and any adoption data (`m >= 0` adopted digests and
`extra_seeds`, section 4.3):

1. Contiguity. If `k < m` or `n != k − m`, fall back via section 7.2
   without blocking `c`.
2. Authorship and causality. Require every adopted digest to be already
   authenticated as a commit by the same author under the same domain (S1),
   and check whatever the embedding can of S2 and S3. If this fails, fall
   back via section 7.2.
3. Frontier update and seed consistency. Take the blocks of
   `cover(0, n_new)` that end after leaf `n − 1`, paired in order with the
   seeds `extra_seeds ++ [own_proof.seeds[0]]` (require the counts to match).
   For each such block `B` with seed `s_B`:
   - For every frontier entry `(b, root_b, seed_b)` with `b` inside `B`,
     require `seed_b == derive_subseed(seq_id, B, s_B, b)` and call
     `push(stack_B, b.height, root_b)`, in order.
   - For each leaf `i` from `max(B.start, n)` to the end of `B`, call
     `push(stack_B, 0, H(0, i))`, using the adopted or own digest for leaf `i`
     and the salt `derive_subseed(seq_id, B, s_B, (0, i))`.
   - Require these to fold to some `root_B` at `B`'s height; the new frontier
     entry is `(B, root_B, s_B)`.
4. Root consistency. Fold the roots of the resulting `cover(0, n_new)` frontier plus
   `U(own_proof.pad, h, p)` over the blocks `(h, p)` of
   `cover(n_new, unwritten)` and require the result to equal `own_root`.
   No further signature verification is required.
5. Commit. Atomically update `n`, `frontier`, and the latest signed root
   (including `own_proof.pad`), which a snapshot exports for the full-tree form
   of section 4.2.

### 7.2 Fallback on sequence-step failure

If any check in section 7.1 fails, admit `c` without mutating tracker state by
converting `own_proof` to its **fallback form**: `seed_mode = Revealed` and
`seeds = [derive_subseed(own_proof.seq_id, step_block(n_new), own_proof.seeds[0], (0, k))]`
(which is `salt[k]`), with every other field unchanged.

### 7.3 Advancing sequences from admitted fragment proofs

When syncing compacted fragments, a tracker MAY advance from `n` to any
`target_n > n` given a verified `SeedMode::Prefix` proof whose `seeds` match
`cover(0, target_n)` and whose digests for `[n, target_n)` are known. It
applies step 3 of section 7.1 to every block of `cover(0, target_n)`, paired
in order with the proof's `seeds` and using those digests as the new leaves,
then steps 4 and 5, and requires the folded root (padding blinded
by the proof's `pad`) to equal the proof's verified root.

---

## 8. Third-party operations (no private key required)

### 8.1 Slicing

Given a verified `PeakProof`, a non-empty subset `T` of its revealed leaves,
and `redact: bool`:

1. Rebuild. Require `pad` to be present iff `unwritten > 0`. With `s` the
   proof's span, fold the proof as in section 5 (the runs over `[0, s)`, then
   the padding blocks `U(pad, h, p)` of `cover(s, unwritten)`), recording the
   hash of every block `(h, p)` that is pushed or produced by a merge.
2. Run-interval partitioning (`O(|entries| + |hashes| + H)`). Walk input
   runs in `[0, s)` left-to-right, partitioning revealed runs by `T` and
   coalescing adjacent segments. When `redact == true` and `unwritten > 0`,
   append a hidden segment of length `unwritten` (coalescing with any trailing
   hidden segment) and set `unwritten' = 0`.
3. Hashes. Emit the hash recorded in step 1 for each block `b` of
   `cover(x, c)` in each output hidden run `[x, x + c)`; reject if any is
   missing.
4. Seeds:
   - `redact == false` (permitted on `SeedMode::Prefix`, or `LooseStep` when
     `s == 1`): set `seed_mode = Prefix`, `unwritten' = unwritten`,
     `pad' = pad`, and keep the input `seeds` (those of `cover(0, s)`).
   - `redact == true`: set `seed_mode = Revealed`, `unwritten' = 0`,
     `pad' = None`, emit `seed(b)` for each block `b` of `cover(x, c)` in
     each output revealed run (derived with `derive_subseed` from the input's
     covering seeds, or from its per-block seeds when it is `Revealed`), and
     omit every wider seed and `pad` from the output. The padding hashes
     survive only inside the hidden-suffix hashes of step 3.

*Implementation note (non-normative).* The reference implementation exposes
the two values of `redact` as separate functions: `slice_proof`
(`redact == false`) and `redact_proof` (`redact == true`). Both take `T` as a
predicate called once per revealed leaf with its index and its entry. Step 1
records blocks in fold order (by increasing end position), and steps 3 and 4
ask for blocks left to right, so it finds each recorded hash with a forward
cursor, and derives the seeds of step 4 with a forward cursor over the
covering (or per-block) seeds that caches the GGM spine below the current one.
Slicing then takes `O(|entries| + |hashes| + H)` hashing work and memory; the
other work is linear in the same quantities, apart from a walk of at most `H`
cached spine levels (without hashing) per seed emitted in step 4.

### 8.2 Compaction (assembling and reuniting trees)

- Reunite: Given any verified `SeedMode::Prefix` proof for `(H, unwritten)`
  (`n = 2^H − unwritten`, its span) and all `n` leaf digests `[0, n)`, emit one
  full-tree proof (`hashes = []`, `seeds = cover(0, n)`, the same
  `pad`, 1 signature) and retire all earlier signatures from the same sequence.
- Boundary slice: For a fragment covering a subset `F ⊂ [0, n)`, slice the
  `SeedMode::Prefix` proof to `F` with `redact = false`, preserving
  `cover(0, n)` so later super-fragment compaction can reunite it cleanly.

A full-tree proof built from a tracker's snapshot (section 7.1, step 5) or by
reuniting is a new proof assembled from digests the compacting party supplies;
nothing in its construction checks that they are the signed leaves in order.
A party that replaces loose proofs or slices with a compacted proof SHOULD
verify the compacted proof (section 5) before discarding them.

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
   outside `D`: the source proofs, loose proofs of commits outside `D`, and
   any tracker state for the affected sequences.
   Redaction gives no protection against a party that retains such a copy, or
   that received one before the fork.

---

## 9. Security and privacy

What has been machine-checked about the claims in this section, and under
which formal assumptions, is set out in [`VERIFICATION.md`](../VERIFICATION.md).

### 9.1 Parties and assumptions

- An **author** holds a signing key. Each of the author's
  **writers** also holds the root seed `K_root` of its own sequence.
- **Holders** are everyone else who possesses proofs: peers, storage servers,
  compactors. They verify, slice, reunite and redact without any secret.
- The **adversary** may be any holder, sees every proof it is given, and may
  construct arbitrary proofs.

The guarantees below assume:

- The signature scheme has the properties of section 2.1, and author IDs are
  collision resistant.
- Keyed BLAKE3 is collision resistant under each domain key.
- The output of keyed BLAKE3 on an input containing a secret, uniformly random
  256-bit value (a seed, salt or pad) is indistinguishable from random and
  reveals nothing about that value. The domain keys are public and the secret
  sits in the message, so this is a random-oracle-style assumption, not the
  standard keyed-PRF one.
- Each `K_root` is uniformly random, independent of its `seq_id`, known only to
  its writer, and used for one sequence only (section 6.4).
- Honest writers keep S1–S3 (section 3.1).

### 9.2 Authenticity

If a verifier accepts a proof under domain `D` with author `A`, then `A`
signed, under `D`, a tree with that `seq_id` and height in which every revealed
digest is the leaf at the position the proof states. With S1, every revealed
digest is therefore a commit by `A`.

This rests on unforgeability of the signature scheme and on collision resistance
of the author ID and of the leaf, node, padding and signing hashes, whose
distinct keys (`K_LEAF`, `K_NODE`, `K_UNWRITTEN`, `K_SIGN(D)`) prevent one kind of hash from being passed off as
another, and one application's signatures from verifying in another. It does
not depend on any seed being secret: slicing, reuniting and redacting cannot
create a proof for a digest the author did not sign.

Authenticity says nothing about:

- Hidden leaves. A proof commits to them but tells the verifier nothing
  about their content.
- Freshness. Every signature a writer ever made stays valid. A proof
  against an old root is as acceptable as one against the latest.
- Equivocation. A dishonest author can sign two trees with the same
  `seq_id` and different leaves at the same position. Stateless verification
  accepts both. A tracker (section 7) notices only that a step does not extend
  its frontier, and falls back; it does not raise an alarm.
- Uniqueness of `seq_id`. It is 128 uniformly random bits, so honest
  sequences collide with negligible probability, but a dishonest author can
  choose it.
- Minimal height of proofs without padding. Section 5 requires
  `height == tree_height(s)` of every proof, but a proof with
  `unwritten = 0`, such as a redacted proof, has `s = 2^height`, so the check
  always passes. A dishonest author who signs a tree larger than its leaf
  count needs, and shows it only in such proofs, is indistinguishable from an
  honest writer of a longer sequence whose later leaves are hidden. A proof
  that keeps such a tree's padding (`unwritten > 0`) fails verification.

### 9.3 Redaction confidentiality

Consider a party that holds a redacted proof and has never held any other
material covering the excised leaves (step 4 of section 8.3). That party
cannot test a guess for an excised digest.

Each excised leaf contributes to the proof only through
`BLAKE3_KEYED(K_LEAF, d_i || salt[i] || seq_id)`, inside a hidden hash. The salt can be
derived only from a seed on the path from `K_root` to leaf `i`, and a redacted
proof carries seeds only for blocks made up entirely of revealed leaves.
Deriving a seed from its sibling or its children would contradict the second
hashing assumption of section 9.1. Testing a guess therefore requires guessing a 256-bit salt.

- Strength. A salt has 256 bits. Every seed derivation, pad and leaf
  hash includes the sequence's `seq_id` as well as its position or count, and
  `seq_id` is independent of `K_root`, so a guessed root seed, seed or salt can
  be checked against one sequence only: collecting proofs from
  many sequences does not let an attacker test one guess against all of them
  at once.
- Quantum attackers. Grover's algorithm finds a 256-bit value in about `2^128`
  steps, so this rests on 128-bit quantum security, assuming that BLAKE3 has no
  weakness that a generic search does not.
- When it matters. The salt protects digests an attacker could otherwise
  guess, such as hashes of predictable content. It adds nothing for a digest
  the attacker already knows by other means.
- **Root-seed reuse breaks it.** If a `K_root` is used for two histories that
  differ at leaf `i`, both digests are blinded by the same `salt[i]`. Revealing
  one of them reveals the salt of the other. The same applies to the pad.
  Section 6.4 exists to prevent this.

### 9.4 Count hiding

Consider the same party. From a redacted proof of height `H` it learns that
the writer's leaf count `n` at the time of the signature satisfied
`2^(H−1) < n <= 2^H`, and that `n` exceeds the position of the last kept
leaf. Under the assumptions of section 9.1 the proof gives it no further
information about `n`.

Redaction sets `unwritten = 0` and drops the pad, so the excised leaves and
the padding form one hidden suffix. For every candidate `n` of the same height
that exceeds the last kept leaf, the redacted proof has the same shape:
height, run lengths, and numbers of hashes and seeds. Its hidden hashes depend
on `n` only through values blinded by an excised salt or by the dropped pad
`pad_n`.

The pad is what makes this hold. Some blocks of the hidden suffix's cover can
lie wholly inside the padding. If the padding hash were a public function of
`(h, p)`, anyone could recognise those blocks and bound `n`: with `H = 10`,
`n = 600` and kept leaves `0..=520`, the blocks `(7, 640)` and `(8, 768)` would
be recognisable, giving `576 < n <= 640`. Because `pad_n` is derived from
`K_root` under its own key, is different for every `n`, and is not derivable
from any GGM seed, those hashes look like any other hidden hash.

This holds for trees of minimal height, which is all an honest writer signs.
A dishonest author's oversized tree can still be shown in a redacted proof
(section 9.2), and then the range above does not bound its leaf count.

### 9.5 What a redacted proof still reveals

- The author ID and the `seq_id`. Proofs from the same writer session are
  linkable, including across forks.
- The tree height, and so the range of `n` given in section 9.4.
- The position of every kept leaf, and so the exact number of hidden leaves
  before the last kept leaf.
- The signed root and statement, which are identical in every proof derived
  from the same signature, and the signature that accompanies them.
- That it carries no prefix seeds (`seed_mode = Revealed`), which is true of
  redacted and fallback proofs alike.

Other items kept in the same fork reveal what they reveal. In particular a
proof from an earlier signature of the same sequence shows a lower bound on
`n`, never more than the fork already implies.

### 9.6 What is out of scope

- Parties who saw the unredacted material. Redaction cannot recall
  anything. A holder of an unredacted proof for the same signature knows the
  excised digests' salts, `unwritten`, and the pad, and so can test guesses and
  knows `n`. Step 4 of section 8.3 is the only defence.
- Indexes outside the proof. Any host Bloom or fuse filter, or database
  index, keyed by unsalted digests MUST be rebuilt from the kept commits alone
  on a redacted fork, or it leaks the discarded digests by itself.
- Detecting equivocation, establishing freshness, or ordering sequences
  against each other. These belong to the embedding.
- Memory hygiene of holders. Seeds inside proofs and trackers are ordinary
  data. Only a writer's `K_root` is a long-lived secret.

---

## 10. Overheads summary

Sizes count seeds, pad and hashes. `σ` is the size of one signature, which
accompanies each proof or group of proofs with the same statement: 3,309 octets
for the scheme of Appendix B. Entries and the header fields (`author`, `height`,
`unwritten`, `run_lengths`, and so on) are left out.

| Quantity | Bound |
| --- | --- |
| Statement / author ID / seed / hash / `seq_id` | 32 / 32 / 32 / 32 / 16 octets |
| Full-tree proof for any leaf count `n` | `σ + 32 · popcount(n)` octets (1 signature, 0 hashes), plus 32 octets of `pad` when `n` is not a power of two |
| Own loose proof at leaf `k` (`m = 0`, `n = k + 1`) | `σ + 32 + 32 · popcount(k)` octets when `n` is a power of two, `σ + 64 + 32 · popcount(k)` octets otherwise; the mean stays `O(1)` under fragment-aligned rotation (section 6.3) |
| Proof with `unwritten > 0` (a `Prefix` or `LooseStep` proof or a fallback form, for `n` not a power of two) | 32 octets of `pad` on top of its seeds and hashes; redacted proofs produced for a fork carry none |
| Adoption step (`m >= 1`) | 1 signature + `<= 32 · (floor_log2(m) + 1)` octets of `extra_seeds` |
| Stateless verifier working memory (reference implementation) | under 8 KiB, excluding the signature check; no heap allocation |
| Writer / active tracker state | `<= 64` frontier entries; in the reference implementation about 3 KiB per `FrontierWriter` and about 4 KiB per `FrontierTracker` (a `Writer` or `Tracker` adds 32 octets per leaf) |
| Slicing time & memory | `O(entries.len() + hashes.len() + H)` hashing and memory; other work linear too, apart from at most `H` cached-spine steps per seed a redaction emits (section 8.1) |

---

## Appendix A. Test vectors

[`test-vectors.txt`](test-vectors.txt) holds known-answer values for one
fixed sequence, as `name = value` lines with byte strings in lowercase hex:

- the six fixed domain keys of section 2.2;
- the inputs: `app_domain = "twinpeaks-test-vectors"`, `seq_id` of octets
  `e0..ef`, `K_root` of octets `c0..df`, six digests `d[i]` of 32 octets
  `a0 + i`, and an Ed25519 signing key with secret seed `00..1f`. Ed25519 is
  the example scheme of this file, with the public key as the author ID;
- every derived value for `n = 6` (`H = 3`, `unwritten = 2`): `K_SIGN`,
  the six leaf salts and leaf hashes, `pad_6`, the padding hash
  `U(pad_6, 1, 6)`, every internal node, the root `R_6`, the statement `M` and the
  signature;
- four complete proofs over that tree, field by field: the loose proof for
  `d[5]`, the full-tree proof, the boundary slice keeping leaves `3..6`, and
  the redacted fork keeping leaves `0..3`.

The derived values are computed straight from the definitions in sections 2
and 3, independently of the signing code, and the file is checked against the
reference implementation by `tests/vectors.rs` on every test run. The vectors
do not cover adoption steps or any wire encoding.

---

## Appendix B. Recommended signature scheme

| Item | Value |
| --- | --- |
| Scheme | ML-DSA-65 (FIPS 204), pure mode |
| Context string | the octets of `twinpeaks-v2` |
| Message | the 32-octet statement `M` of section 3.4 |
| Author ID | `derive_key("twinpeaks-v2 author ML-DSA-65", public_key)` |
| Public key / signature | 1,952 / 3,309 octets |

[`post-quantum.md`](post-quantum.md) explains this choice and compares the
alternatives.
