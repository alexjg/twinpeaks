# Twin Peaks Signatures

**Status:** Draft specification, v1 (standalone).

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
leaves of two parallel binary trees—a **Merkle digest forest** and a matching
**GGM blinding-salt tree**. When a writer appends a digest, it signs **only the
perfect binary trees ("peaks") that leaf just completed**. Older peaks are never
re-signed or bagged together. The result:

- **Incremental signing.** Normally one Ed25519 signature per digest; a loose
  proof carries on average one sibling hash and verifies statelessly in
  `O(log N)` hashes and `O(1)` memory.
- **Keyless compaction.** Each new signature retires the smaller signatures
  beneath it, so a sequence of `N` leaves holds exactly `popcount(N)` active
  peaks. Non-redacting boundary slices keep their peak root seed so third
  parties can reunite split peaks into single 80-octet proofs.
- **Keyless slicing and redaction.** Any party can cut a signed peak down to
  any non-empty subset of its leaves in time proportional to the revealed
  entries and proof size (never `O(2^h)`). Excised digests are hidden by
  128-bit salts whose parent and sibling seeds are erased, so even low-entropy
  digests cannot be brute-forced.
- **Concurrency without coordination or persisted writer state.** Several
  processes may sign with the same key at once (browser tabs, workers, or
  restarted servers). Each keeps its own in-memory sequence and shares no
  mutable state. A writer may **adopt** same-author digests made by other
  writers into its own sequence, after which the other writers' signatures for
  those digests become redundant.

## Informal overview

Write `ctz(x)` for the number of trailing zero bits of `x`. When a leaf is
appended at index `k`, `k + 1` ends in `h = ctz(k + 1)` zero bits, and the `h`
peaks immediately to the left of leaf `k` merge with it into one new peak of
height `h` covering `[k + 1 − 2^h, k]`: a carry in a binary counter.

```text
                        [0..7] σ7  (h=3; retires σ3, σ5, σ6)
                       /            \
            [0..3] σ3                [4..7]
           /          \             /      \
      [0..1] σ1     [2..3]     [4..5] σ5   [6..7]
       /    \        /    \      /    \     /    \
     L0      L1    L2      L3  L4      L5  L6      L7
     σ0            σ2          σ4          σ6
```

| Leaf `k` | `k+1` | `h` | Peak signed | Sibling hashes shipped | Active after | Retired |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | `0001` | 0 | `[0..0]` | — | σ0 | — |
| 1 | `0010` | 1 | `[0..1]` | `H(0)` | σ1 | σ0 |
| 2 | `0011` | 0 | `[2..2]` | — | σ1, σ2 | — |
| 3 | `0100` | 2 | `[0..3]` | `H(0..1), H(2)` | σ3 | σ1, σ2 |
| 4 | `0101` | 0 | `[4..4]` | — | σ3, σ4 | — |
| 5 | `0110` | 1 | `[4..5]` | `H(4)` | σ3, σ5 | σ4 |
| 6 | `0111` | 0 | `[6..6]` | — | σ3, σ5, σ6 | — |
| 7 | `1000` | 3 | `[0..7]` | `H(0..3), H(4..5), H(6)` | σ7 | σ3, σ5, σ6 |

Every proof has the same shape: **one signed peak, partitioned left to right
into revealed runs (digests plus salt seeds) and hidden runs (subtree hashes).**
A loose proof, a compacted fragment proof, and a redacted fork proof differ only
in how the peak is partitioned. One stateless single-pass verification loop
handles all of them using under 4 KiB of stack memory and zero heap allocation.

**Adoption.** All writers for one author sign with the same key, so any of them
can vouch for any of the author's digests. When a writer commits, it may first
append to its own sequence the digests of same-author commits in its causal
ancestry that other writers made, hashing them with its own salts. Those
digests are then covered by its peaks, and once a super-fragment's covering
peak includes every leaf of an older peak, that older peak's signature can be
dropped. Adoption introduces no new proof kind: an adopted leaf is an ordinary
leaf.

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
- Leaf indices `i` are unsigned 64-bit integers in `0 .. 2^64 − 2` (`i < 2^64 − 1`).
- Sequence leaf counts `n` are unsigned 64-bit integers in `0 .. 2^64 − 1` (`n < 2^64`).
- `popcount(x)` is the number of `1` bits in `x`.
- `ctz(x)` for `x > 0` is the number of trailing zero bits in `x`.
- `floor_log2(x)` for `x > 0` is $\lfloor \log_2 x \rfloor \in 0..63$.
- A **peak** (or aligned dyadic **block**) `(h, p)` with `0 <= h < 64`,
  `2^h` dividing `p`, and `p + 2^h < 2^64` is the aligned leaf interval
  `[p, p + 2^h − 1]`. Its inclusive end is `E(h, p) = p + 2^h − 1 < 2^64 − 1`,
  and its exclusive upper bound `p + 2^h` always fits in an unsigned 64-bit
  integer (`p.checked_add(1u64 << h).is_some()`).
- `peaks(n)` (for `0 <= n < 2^64`) is the list of blocks given by the set bits
  of `n`, tallest first, which together tile `[0, n − 1]`.

---

## 2. Cryptographic primitives and domain separation

### 2.1 Ed25519

Signatures are 64 octets; public keys are 32 octets. Verification MUST enforce
strict Ed25519 verification: canonical `S < ℓ`, canonical `R`, and rejection of
small-order `A` and `R` (as implemented by `ed25519-dalek`'s `verify_strict`).
The signed message is always the 32-octet peak message of section 3.4.

### 2.2 BLAKE3 keyed domain separation

All hashes use BLAKE3 in keyed mode, `BLAKE3_KEYED(key, msg)`, producing 32
octets. Five internal domain keys are fixed 32-octet constants derived once
with BLAKE3's `derive_key(context, "")`, and the peak-signing key `K_SIGN(D)`
binds an application-specific domain `app_domain`:

| Key | Derivation | Message layout | Bytes |
| --- | --- | --- | ---: |
| `K_LEAF` | `derive_key("twinpeaks-v1 leaf", "")` | `digest(32) \|\| salt(16)` | 48 |
| `K_NODE` | `derive_key("twinpeaks-v1 node", "")` | `left(32) \|\| right(32)` | 64 |
| `K_SIGN(D)` | `derive_key("twinpeaks-v1 peak", app_domain)` | `root(32) \|\| seq_id(16) \|\| BE1(h) \|\| BE8(p)` | 57 |
| `K_SEQ` | `derive_key("twinpeaks-v1 seq", "")` | `k_root(16)` | 16 |
| `K_GGM_L` | `derive_key("twinpeaks-v1 ggm-left", "")` | `seed(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 25 |
| `K_GGM_R` | `derive_key("twinpeaks-v1 ggm-right", "")` | `seed(16) \|\| BE1(child_h) \|\| BE8(child_p)` | 25 |

Every message is at most 64 octets, so every hash is a single BLAKE3
compression. Salts, seeds, and sequence IDs are the first 16 octets of the
32-octet output (written `[0..16]`).

The default domain uses `app_domain = ""`. Applications that share Ed25519 keys
across protocols SHOULD select a distinct non-empty `app_domain` (for example,
`"stockfoil-v1"`) so proofs from one protocol can never verify under another.

---

## 3. Constructions

### 3.1 Writers and sequences

A **writer** is a single process that signs with the author's key. Each writer
has one **sequence**: a list of leaf digests `d_0, d_1, …` (with leaf count
`n <= 2^64 − 1`) and a fresh, uniformly random 16-octet root seed `K_root`. Its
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
  Equivalently: the writer's previous own commit is a causal ancestor of `c`,
  and every leaf adopted alongside `c` is a causal ancestor of `c`.
- **S3 (no duplicates).** A digest appears at most once in a sequence.

S2 keeps slices small: for any ancestor-closed set `D` of commits, the leaves
of a sequence that lie in `D` are a contiguous prefix ending at the last own
leaf in `D`, plus possibly some leaves adopted after it.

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
sub-block `(h_sub, p_sub)` (`0 <= h_sub <= h_anc`), descending to
`seed(h_sub, p_sub)` takes `h_anc − h_sub` hashes and `O(1)` space without
expanding sibling subtrees:

```text
derive_subseed(h_anc, p_anc, s_anc, h_sub, p_sub):
    cur_h = h_anc
    cur_p = p_anc
    cur_s = s_anc
    while cur_h > h_sub:
        c   = cur_h − 1
        mid = cur_p + 2^c
        if p_sub < mid:
            cur_s = BLAKE3_KEYED(K_GGM_L, cur_s || BE1(c) || BE8(cur_p))[0..16]
        else:
            cur_p = mid
            cur_s = BLAKE3_KEYED(K_GGM_R, cur_s || BE1(c) || BE8(mid))[0..16]
        cur_h = c
    return cur_s
```

Streaming all `2^h` leaf salts of a block `(h, p)` left-to-right uses an
iterative depth-first stack of at most `h` pending right-child frames
`(child_h, mid, right_seed)` (`<= 63` frames, `< 2 KiB`), yielding `salt[i]`
one leaf at a time in `< 2` BLAKE3 compressions per leaf with zero heap
allocation.

The **minimal aligned cover** `cover(x, rem)` of a half-open interval
`[x, x + rem)` (`x + rem < 2^64`) is the unique sequence of blocks produced
greedily left to right:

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

Inside a peak of height `H`, `cover(x, rem)` has at most `H` blocks when
`[x, x + rem)` touches either end of the peak, at most `2(H − 1)` blocks
otherwise, and exactly one block when `[x, x + rem)` is itself an aligned
block.

### 3.3 Merkle nodes

```text
H(0, i) = BLAKE3_KEYED(K_LEAF, d_i || salt[i])
H(h, p) = BLAKE3_KEYED(K_NODE, H(h − 1, p) || H(h − 1, p + 2^(h−1)))     for h > 0
```

### 3.4 Peaks and signatures

After `n` leaves, the **active peaks** of a sequence are `peaks(n) = cover(0, n)`.
The writer holds a signature for each over the **peak message**

```text
M(D, seq_id, h, p) = BLAKE3_KEYED(K_SIGN(D), H(h, p) || seq_id || BE1(h) || BE8(p))
σ(h, p)            = Ed25519_Sign(sk_A, M(D, seq_id, h, p))
```

Binding `D`, `seq_id`, `h`, and `p` fixes the application domain, sequence,
height, and position of the signed root, preventing cross-protocol replay,
height confusion, subtree substitution, and cross-sequence replay.

---

## 4. Proof structure

### 4.1 `PeakProof`

A `PeakProof` authenticates a non-empty subset of the leaves of one signed peak
`(H_m, P_m)`. The peak is partitioned left to right into **runs** that
alternate between *hidden* and *revealed*.

```text
PeakProof<DigestRef> {
    author:       [u8; 32],       // Ed25519 public key A
    seq_id:       [u8; 16],
    height:       u8,             // H_m, 0..63
    start:        u64,            // P_m, multiple of 2^H_m, with P_m + 2^H_m < 2^64
    first_hidden: bool,           // kind of the first run
    run_lengths:  Vec<u64>,       // each >= 1; kinds alternate; sum = 2^H_m
    wide_seeds:   bool,
    seeds:        Vec<[u8; 16]>,  // see below
    hashes:       Vec<[u8; 32]>,  // for each hidden run [x, x+c) in order: H(b) for b in cover(x, c)
    entries:      Vec<DigestRef>, // one per revealed leaf, in order
    signature:    [u8; 64],       // σ(H_m, P_m)
}
```

- If `wide_seeds` is `true`, `seeds` holds the single 16-octet root seed
  `seed(H_m, P_m)` of the peak.
- If `wide_seeds` is `false`, `seeds` holds, for each revealed run `[x, x + c)`
  in order, `seed(b)` for each block `b` of `cover(x, c)`.

Block heights are never transmitted; they follow from `cover`. This is the
logical structure: an embedding chooses its own wire framing and how a
`DigestRef` resolves to a 32-octet digest.

### 4.2 Canonical forms

- **Loose form** (what a writer emits for its own digest at leaf `k`): peak
  `(h, P) = (ctz(k + 1), k + 1 − 2^h)`; one hidden run `[P, k)` (absent when
  `h = 0`) followed by one revealed run `[k, k + 1)`; `wide_seeds = true`. It
  carries `h` hashes and one seed. Carrying `seed(h, P)` exposes only the salts
  of `[P, k)` (earlier leaves of the same sequence), allowing receivers to
  verify GGM seed consistency in `2h` hashes at step admission (section 7.1).
  An embedding MAY omit `height`, `start`, and `run_lengths` on this form,
  since `k` determines them.
- **Full peak:** one revealed run covering `[P_m, P_m + 2^H_m)`;
  `wide_seeds = true`, one seed `seed(H_m, P_m)`, no hashes. 80 octets plus
  header, regardless of the peak's leaf count.
- **Boundary slice (non-redacting):** a sliced proof (`hashes` non-empty) in an
  un-redacted history whose hidden leaves belong to other items of the same
  snapshot. Keeping `wide_seeds = true` (`seeds = [seed(H_m, P_m)]`, 16 octets)
  lets a third-party compactor later reunite split fragments into a single
  80-octet full-peak proof (section 8.2).
- **Redacted slice:** any proof produced when excising digests for
  confidentiality (section 8.3), derived from a proof that already had
  `wide_seeds = false`, or retained as a standalone fallback under section 7.2.
  Redacted slices MUST use `wide_seeds = false` so that no seed covering any
  hidden leaf is transmitted.

### 4.3 `AdoptionRecord`

A writer that adopts `m >= 1` leaves when making a step attaches:

```text
AdoptionRecord {
    adopted: Vec<AdoptedRun>,              // the m adopted digests, in leaf order
    extra:   Vec<([u8; 16], [u8; 64])>,    // (seed, signature) per new peak other than the own one
}

AdoptedRun =
    | Digests(Vec<[u8; 32]>)
    | SeqRun { seq_id: [u8; 16], start: u64, count: u64 }
```

The record is absent when nothing is adopted (`m = 0`). Section 6.2 defines
which peaks `extra` refers to.

---

## 5. Stateless verification

Given a `Domain` `D`, a `PeakProof`, and a resolver for its `entries`, a
verifier MUST enforce every rule below; any violation invalidates the proof.

1. Require `author` to decode as a valid Ed25519 public key (section 2.1).
2. Require `height < 64`, `2^height` divides `start`, and
   `start + 2^height < 2^64` (so `E = start + 2^height − 1 < 2^64 − 1`).
3. Require `run_lengths` to be non-empty, every length `>= 1`, and the lengths
   to sum (without overflow) to `2^height`. Runs alternate in kind, starting
   hidden iff `first_hidden`. Require at least one revealed run and
   `entries.len()` equal to the total revealed length.
4. If `wide_seeds` is `true`, require `seeds.len() == 1` (let
   `s_root = seeds[0]`). Do **not** expand `s_root` over hidden runs.
5. Initialize an empty Merkle stack of `(height, hash)` pairs (capacity 64), an
   optional ancestor-spine cache storing `(pos_at_height[64], seed_at_height[64], valid_mask: u64)`
   seeded at `(height, start) -> s_root` when `wide_seeds` is `true`, and
   `pos = start`. For each run of length `c`:
   - **Hidden run:** for each block `(h, _)` of `cover(pos, c)` in order,
     consume the next element `x` of `hashes` and call
     `push_and_merge(stack, h, x)`. *(No GGM derivations are performed for
     hidden runs, even when `wide_seeds` is `true`.)*
   - **Revealed run:** for each block `(h_b, p_b)` of `cover(pos, c)` in order:
     - Obtain `s_b`: if `wide_seeds` is `true`, compute
       `derive_subseed(height, start, s_root, h_b, p_b)` using the spine cache
       (matching **both** height `c` and aligned block position `child_p` before
       reusing a cached seed); otherwise consume the next element of `seeds`.
     - Stream the `2^h_b` leaf salts of `(h_b, p_b, s_b)` left-to-right using
       the `<= h_b`-frame GGM DFS cursor (section 3.2). For each yielded
       `salt`, consume the next entry `r` of `entries` and call
       `push_and_merge(stack, 0, BLAKE3_KEYED(K_LEAF, resolve(r) || salt))`.
   - Set `pos = pos + c`.
6. Require every element of `hashes`, `seeds` (when `wide_seeds` is `false`),
   and `entries` to have been consumed exactly once.
7. Require the Merkle stack to hold exactly one entry, `(height, root)`.
8. Require strict Ed25519 verification of `signature` under `author` over
   `M(D, seq_id, height, start)` computed from `root`.

```text
push_and_merge(stack, h, x):
    while stack is non-empty and stack.top().height == h:
        (_, left) = stack.pop()
        x = BLAKE3_KEYED(K_NODE, left || x)
        h = h + 1
    stack.push((h, x))
```

Verification is stateless, runs in a single left-to-right pass, and obeys:
- **Working memory:** `<= 64` Merkle stack frames + `<= 63` GGM DFS frames +
  `<= 64` spine-cache entries (`< 4 KiB` total, zero heap allocation).
- **Hashing work:** strictly `O(entries.len() + hashes.len() + height)`.

---

## 6. Signing protocol

### 6.1 Writer state

A `Writer` holds, **in memory only**:

- `domain`, `author`, `K_root` (zeroized on drop), and `seq_id`,
- `n`, the number of leaves appended so far (`n <= 2^64 − 1`),
- the roots and signatures of `peaks(n)` (`<= 64` entries), and
- the GGM frontier along the path to leaf `n` (`<= 64` `(pos, seed)` entries,
  zeroized on drop).

### 6.2 A step: adopt, append, sign

To append own digest `d` while adopting digests `x_0 … x_{m−1}` (`m >= 0`,
requiring `n + m + 1 < 2^64`; otherwise start a new sequence per section 6.3):

1. The embedding verifies S1–S3 locally.
2. Append `x_i` as leaf `n + i` for each `i`, then `d` as leaf `k = n + m`,
   deriving salts from the GGM frontier and merging equal-height peaks.
3. The **new peaks** are the blocks `(h, p)` of `peaks(k + 1)` with
   `p + 2^h > n`, left to right. There is exactly one when `m = 0`, and at most
   `floor_log2(m) + 2` when `m >= 1`. The last one is always
   `(ctz(k + 1), k + 1 − 2^ctz(k+1))`, the **own peak**.
4. Sign `M(D, seq_id, h, p)` for every new peak. (A `Writer` MAY split steps
   2–3 into a keyless `prepare_step` returning the `1 .. floor_log2(m) + 2`
   32-octet messages and a `complete_step` accepting the resulting signatures.)
5. Emit a loose-form `PeakProof` for the own peak (section 4.2). If `m >= 1`,
   also emit an `AdoptionRecord` whose `adopted` lists `x_0 … x_{m−1}` in order
   and whose `extra` holds `(seed(h, p), σ(h, p))` for each new peak other than
   the own one, left to right.
6. Set `n = k + 1`.

### 6.3 When to start a new sequence

A writer starts one sequence when the process starts. It MUST abandon that
sequence and start a new one, with a fresh random `K_root` (or a ratcheted
ephemeral in-memory session seed), whenever its next own digest does not
causally follow its previous own digest, or if `n + m + 1` would reach `2^64`.

### 6.4 Writer state is never persisted or shared

`K_root`, `n`, and the GGM frontier MUST NOT be written to persistent storage,
shared across processes, restored from backups or snapshots, or derived
deterministically from the long-term `SigningKey` alone. Two processes MUST NOT
use the same `K_root`. A restarted process starts a fresh sequence at `n = 0`.

### 6.5 Adoption policy (non-normative)

Any adoption satisfying S1–S3 is valid. A **tiered** policy with height cap
`τ` (e.g., 8–10) selects, for `j = τ, τ − 1, …, 1`, the largest `j` whose set
`low(j)` of uncompacted same-author causal ancestors with tallest known peak
height `< j` satisfies `|low(j)| >= 2^j − 1`, and adopts `low(j)` in causal
order. Restricting adoption to uncompacted tail commits avoids creating
interior holes in proofs for later fragments.

---

## 7. Receiver tracking: step admission, fallback, and advancement

All tracker operations below assume the incoming proof has already passed
stateless verification (section 5) and that all causal dependencies are already
admitted in the embedding.

For active sequences, a `SequenceTracker` tracks per `(author, seq_id)`:
- the contiguous verified leaf count `n`, and
- a stack of at most 64 `PeakState { peak, root, seed, signature }` entries
  matching `peaks(n)`.

### 7.1 Admitting a loose step

Given an admitted digest `c` carrying a statelessly verified loose-form proof
at leaf `k` (`height = ctz(k + 1)`, `start = k + 1 − 2^height`) and an optional
`AdoptionRecord` adopting `m` digests (`m = 0` if absent):

1. **Contiguity.** Let `n` be the tracked leaf count (`0` if unseen). If
   `k < m` or `n != k − m` (or `k + 1 == 2^64`), go directly to section 7.2—**never
   block `c`**.
2. **Causality and uniqueness.** The embedding checks S1–S3 and resolves any
   `SeqRun`s (treating an unresolvable `SeqRun` as a failure under 7.2) to `m`
   distinct digests not yet in `seq_id`.
3. **New peaks.** Compute the new peaks of `peaks(k + 1)` with `p + 2^h > n`,
   left to right. Require `extra.len()` to equal their count minus one. Pair
   each with `(seed, signature)`: `extra` in order, followed by
   `(seeds[0], signature)` from the own proof.
4. **Recompute and check seed consistency.** For each new peak `(h, p)` with
   `(s, σ)`, left to right:
   - *Consistency.* For every stored `PeakState` inside `[p, n)` (only the
     first new peak can contain any), require
     `entry.seed == derive_subseed(h, p, s, entry.height, entry.start)`.
   - *Root.* Initialize an empty Merkle stack, push `(entry.height, entry.root)`
     for each merged entry left to right, then stream leaf salts for
     `[max(p, n), p + 2^h)` from `s` and push each leaf hash to obtain
     `(h, root)`.
   - *Signature.* For an `extra` peak, require strict Ed25519 verification of
     `σ` under `author` over `M(D, seq_id, h, p)`. For the own peak, require
     `root` to equal the root verified for the own proof.
5. **Commit.** Pop the merged `PeakState` entries, push the new ones, and set
   `n = k + 1`.

### 7.2 Fallback on sequence-step failure

If any check in section 7.1 fails:

1. The embedding MUST still admit digest `c` and MUST NOT mutate `seq_id`'s
   tracked `(n, PeakState)` state, ignoring any `AdoptionRecord`.
2. Convert the own proof from `wide_seeds = true` to a self-contained 1-leaf
   sliced proof (`wide_seeds = false`, `seeds = [salt[k]]`, retaining its `h`
   left hashes and `signature`) and store it as `c`'s covering proof.
3. If a different digest was already recorded at `(seq_id, k)` (or an earlier
   leaf of the step), record `(author, seq_id)` as having **equivocated**
   (section 9.3).

### 7.3 Advancing sequences from admitted fragment proofs

When a peer syncs compacted fragments rather than loose commits from genesis,
`SequenceTracker` MAY advance `(n, PeakState)` across a fragment's
`wide_seeds = true` proofs for `(author, seq_id)` (in ascending `start` order):
for peak `(H_m, P_m)` (`E = P_m + 2^H_m − 1`) with `s = seeds[0]`, if
`P_m <= n <= E`, every leaf in `[n, E]` lies in a single revealed run of the
proof, every revealed digest in `[n, E]` is distinct and not yet in `seq_id`,
and every stored `PeakState` with `start >= P_m` satisfies seed consistency
with `s` and folds with `[n, E]` to the proof's verified root, pop those
entries, push `PeakState` for `(H_m, P_m)`, and set `n = E + 1`.

### 7.4 Retirement, standalone export inventory, and sealed fragments

- **Keep uncompacted loose proofs for standalone export.** Although
  `SequenceTracker` immediately collapses its internal `<= 64`-entry peak stack,
  an embedding that exports uncompacted commits individually (`N = 1`) SHOULD
  keep each standalone commit's original canonical loose proof until a fragment
  supersedes it, rather than re-slicing the collapsed peak into non-loose
  1-leaf proofs.
- **Do not rewrite sealed fragments.** When a later commit adopts digests from
  an already-sealed fragment `F_old`, keep `F_old`'s proofs unchanged until a
  deeper compaction merges `F_old` and the adopting range into a super-fragment.

### 7.5 Retaining signatures at fragment boundaries

An embedding whose fragment boundaries do not coincide with peak ends SHOULD
retain, at each fragment-boundary commit recorded at leaf `b`, the
`popcount(b + 1)` `PeakState` entries active at count `b + 1`. A fragment
ending at `b` needs no hidden run on its right, while the next fragment
starting at `b + 1` can emit a `wide_seeds = true` boundary slice that reunites
cleanly during deeper compaction (section 8.2).

---

## 8. Third-party operations (no private key required)

### 8.1 Slicing

Given a verified `PeakProof`, a non-empty subset `T` of its revealed leaves,
and a mode `redact: bool` (`redact` MUST be `true` whenever hiding excised
digests for confidentiality or when the input proof already has
`wide_seeds == false`):

1. **Rebuild.** Replay section 5 and record `(block, hash)` for every block
   pushed onto or produced by a merge on the Merkle stack.
2. **Run-interval partitioning (`O(entries.len() + hashes.len() + height)`).**
   Walk the input proof's runs left-to-right (never iterating leaf-by-leaf over
   hidden runs):
   - An existing hidden run of length `c` emits a hidden segment of length `c`.
   - An existing revealed run of length `c` consumes `c` entries, emitting
     hidden/revealed segments according to membership in `T`.
   - Coalesce adjacent segments of the same kind by summing their `u64`
     lengths to obtain maximal alternating `run_lengths` and `first_hidden`.
3. **Hashes.** For each output hidden run `[x, x + c)`, emit the recorded hash
   of each block of `cover(x, c)`. Every such block is guaranteed to have been
   recorded in step 1 because every previously hidden block lies wholly inside
   one output hidden run.
4. **Seeds:**
   - If `redact == false` (permitted only when input `wide_seeds == true` and
     every hidden leaf belongs to the same un-redacted history): set
     `wide_seeds = true` and `seeds = [seeds[0]]`.
   - If `redact == true`: set `wide_seeds = false`. For each output revealed
     run `[x, x + c)` and each block `b` of `cover(x, c)`, derive `seed(b)` via
     `derive_subseed` from the unique input covering block seed and append it
     to `seeds`. The slicer MUST then **zeroize/erase every input and
     intermediate seed not present in the output `seeds`**.
5. Keep `author`, `seq_id`, `height`, `start`, and `signature` unchanged, and
   filter `entries` to the leaves in `T`.

Slicing an already-sliced proof (nested forks) preserves both `cover` size
bounds and `O(entries.len() + hashes.len() + height)` complexity.

### 8.2 Compaction (assembling and reuniting peaks)

To authenticate a set `F` of one author's digests (such as a fragment's
members):

1. **Reunite split peaks when complete.** If the compactor holds a verified
   `PeakProof` or `PeakState` for `(H_m, P_m)` with `wide_seeds == true` **and**
   knows the digest at every leaf index in `[P_m, E(H_m, P_m)]` (from
   constituent proofs or local sequence tracking) with all `2^H_m` digests
   belonging to `F`, emit the single 80-octet **full-peak** proof
   (`wide_seeds = true`, `seeds = [seed(H_m, P_m)]`, `hashes = []`) and drop
   all constituent sub-peak proofs.
2. **Cover remaining members.** Choose retained peaks from any of the author's
   sequences whose revealed leaves together cover the remaining digests in `F`.
   Emit full-peak proofs where complete, otherwise slice via section 8.1
   (`redact = false` in un-redacted compaction when `wide_seeds == true`,
   `redact = true` if the source proof already had `wide_seeds == false`).

### 8.3 Forking and redaction

To fork an admitted history, keeping only an ancestor-closed commit set `D` and
discarding all commits outside `D`:

1. Retain verbatim every fragment whose members and proof leaves lie wholly
   inside `D` (if a retained fragment carries a `wide_seeds = true` proof for a
   peak extending outside `D`, re-slice that proof with `redact = true`).
2. Drop every peak with no leaf in `D`.
3. Decompose any straddling fragment into lower-depth fragments and standalone
   commits inside `D`, covering each item via section 8.2 with **`redact = true`**
   on every peak extending outside `D` so `wide_seeds = false` and all seeds
   covering leaves outside `D` are permanently erased.

---

## 9. Security and privacy

Under Ed25519 existential unforgeability and the collision resistance, preimage
resistance, and PRF security of keyed BLAKE3:

### 9.1 Authenticity

Accepting a `PeakProof` under domain `D` establishes that `author`'s private
key signed a peak root committing to every revealed digest. Distinct domain
keys separate leaves, internal nodes, peak messages, sequence IDs, and GGM
left/right derivations; binding `(D, seq_id, height, start)` into `K_SIGN(D)`
prevents cross-protocol replay, subtree substitution, height confusion, and
cross-sequence replay.

### 9.2 Redaction confidentiality and auxiliary indexes

After slicing with `redact = true`, every hidden leaf—including a lone hidden
sibling leaf whose `H(0, i)` appears directly in `hashes`—is blinded by an
independent 128-bit salt whose every ancestor GGM seed has been erased. By the
PRF security of `K_GGM_L` and `K_GGM_R`, retained seeds reveal nothing about
excised salts, preventing offline brute-force testing of low-entropy excised
digests.

**Warning on unsalted auxiliary host indexes:** Any host Bloom/Fuse filter or
database index keyed by unsalted digests that previously observed excised
commits MUST be discarded and rebuilt solely from retained commits `D` when
creating or exporting a redacted fork.

### 9.3 Salt reuse and equivocation

If two processes ever share the same `K_root` (violating section 6.4),
authenticity is unaffected, redaction hiding is weakened only at colliding
indices, and receivers detect distinct digests at `(seq_id, i)`, keeping both
authenticated via section 7.2 (`wide_seeds = false`) and flagging equivocation.

### 9.4 Residual metadata

A `PeakProof` reveals `author`, `seq_id`, `(height, start)`, and `run_lengths`
(the peak's aligned range and hidden run gaps within it), but nothing about
leaves beyond `E(height, start)`, other authors, or whether leaves were own or
adopted.

---

## 10. Overheads summary

| Quantity | Bound |
| --- | --- |
| Signature / seed / hash / `seq_id` | 64 / 16 / 32 / 16 octets |
| Full-peak proof (any leaf count `2^h`) | 80 octets |
| Own loose proof at leaf `k` (`m = 0`) | `80 + 32 · ctz(k + 1)` octets; exact mean **112 octets** |
| Boundary-sliced left-prefix proof (`wide_seeds = true`) | `80 + 32 · popcount(a − P_m)` octets |
| Stateless verifier working memory | `<= 64` Merkle frames + `<= 63` GGM frames + `<= 64` spine entries (`< 4 KiB`, zero heap) |
| Writer in-memory state | `<= 64` peaks + `<= 64` GGM frontier entries (`< 8 KiB`) |
| Active sequence tracker state | `<= 64` `PeakState` entries (~7.7 KiB max) per active `seq_id` |
| Slicing time & memory | `O(entries.len() + hashes.len() + height)` |
