# Twin Peaks, informally

Part 1 of this page says what the scheme promises, without saying how it
works. It is written to be read just before
[`lean/TwinPeaks/Spec.lean`](../lean/TwinPeaks/Spec.lean): the promises below
are numbered 1 to 10 exactly as the laws are numbered there, and each names
the Lean fields that state it.

Part 2 says how the scheme works: the tree, the seeds, the proof format and
the verifier. It is written to be read just before the formal verifier
specifications.

## Part 1. The problem and the promises

### The problem

Peers collaborate on a graph of commits. Every commit has an author, and a
peer that receives a commit wants to know the author really made it.

Signing every commit separately works, but costs one 64-byte signature per
commit, forever. Signing commits in bundles costs one signature per bundle,
but then the bundle is all or nothing. A peer that wants to keep only part of
a bundle, because it is forking the history at an earlier point or storing
the bundle in two pieces, cannot produce a valid signature for the part. It
does not have the author's key.

Twin Peaks gives one signature for any number of commits by one author, and
lets anyone, without the key, cut that signature down to a subset of the
commits.

### The cast

- An **author** holds a signing key. The matching public key is the author's
  identity.
- A **writer** is one signing session of an author: one browser tab, one
  process. It starts from a fresh random seed and signs commits one at a
  time, in order. An author may run many writers at once; they share nothing
  but the key.
- A **proof** is the transferable evidence. Verifying a proof either fails or
  yields an author and an ordered list of commits.
- A **tracker** is a peer's record of one writer's session. It takes that
  writer's proofs as they arrive and folds them together.
- A **domain** names the application. A proof made in one domain does not
  verify in another.
- A **batch** is everything a writer's session contained at the moment it
  signed. Each signing step signs the whole session so far, so a session of
  five commits has signed five batches, each a prefix of the next.

A proof has three properties that the promises refer to:

- **compact**: it carries no extra hashes, however many commits it covers;
- **redacted**: the secrets of the commits it leaves out have been erased;
- **splittable**: it can be cut into pieces that can later be joined again.

### A running example

Alice opens a session and signs commits `c0` to `c4`. Bob runs a tracker for
that session. Carol later forks the history, keeping `c0` to `c2`. A storage
server splits the session across two files.

### The promises

**1. Nobody can forge a proof.** If a proof verifies in a domain, for an
author, with some list of commits, then that list is not empty and the
author really signed a batch, in that domain, that contains those commits in
that order. The proof may show fewer commits than the batch held, never
others. *(`unforgeable`)*

**2. A writer signs one commit at a time.** A new writer has signed nothing.
Signing commit `c` adds `c` to the end of the session and gives a proof for
`c` alone. A session holds up to 2^63 commits. *(`newWriter_empty`,
`sign_complete`)*

> Alice signs `c0`, then `c1`, and so on. Each step gives one proof, for one
> commit.

**3. A tracker follows a session, and never gets stuck.** A new tracker is
empty. If a writer's proofs arrive in order, the tracker folds in every one.
If a proof for one commit arrives out of order, or from another session, the
tracker does not fail: it hands back a standalone redacted proof for that
commit, which still verifies. *(`newTracker_empty`, `in_order_compacts`,
`ingest_nonblocking`)*

> Bob receives Alice's five proofs in order. His tracker now holds `c0` to
> `c4`.

**4. A tracker can produce one small proof for everything it holds.** With
no key, at any time, a non-empty tracker gives exactly one proof for all its
commits in order. That proof is compact, not redacted, and splittable.
*(`compact_single`)*

> Bob replaces five proofs with one. It contains one signature and no extra
> hashes.

**5. Anyone can cut a proof down to a subset.** With no key, given a proof
and a choice of which commits to keep, slicing gives a proof for exactly the
kept commits, in order. If nothing is kept, there is no proof. Slicing comes
in two kinds: *redacting* (promise 6), which works on any proof, and
*non-redacting* (promise 7), which works on splittable proofs.
*(`slice_empty`, `slice_complete`)*

**6. Redaction cannot be undone.** A redacting slice gives a redacted proof.
Slicing a redacted proof again gives a redacted proof. A redacted proof can
never be joined with another. *(`slice_redact_marks_redacted`,
`redaction_preserved`, `redacted_cannot_reunite`)*

> Carol redacts Bob's proof to `c0`, `c1`, `c2`. Her proof verifies for
> those three and can never be widened again.

**7. A split proof can be joined again.** If a compact, unredacted proof is
cut in two by non-redacting slices, one keeping some commits and the other
keeping the rest, then anyone holding both pieces can join them, with no
key, into a compact unredacted proof for all the commits.
*(`boundary_split_reunites`)*

> The storage server keeps `c0`, `c1` in one file and `c2` to `c4` in
> another. Whoever loads both files gets Bob's proof back.

**8. A redacted proof's layout does not give away the session's size.** Take
two sessions whose sizes fall in the same bucket between powers of two (more
than 2^k / 2 commits, at most 2^k). Compact each and redact each to the same
positions. The two redacted proofs have the same layout: the same counts and
lengths of everything, differing only in the values of hashes, secrets,
commits and signature. *(`redaction_hides_count_shape`)*

> A session of five commits and a session of eight, both redacted to their
> first three commits, give proofs of identical layout. Carol's proof does
> not show whether Alice had signed five commits or eight.

**9. A redacted proof keeps the removed commits secret.** Each commit in a
batch is hashed together with its own random-looking secret. Without that, a
holder of a redacted proof could guess a removed commit and check the guess
against a hash in the proof. The promise is that, from the secrets a
redacted proof contains, the secret of any commit it leaves out cannot be
derived. *(`redaction_confidential`; `canDerive_mem` says the notion of
"derive" is not empty)*

**10. The hidden hashes do not give away the session's size either.** A
batch may have unused positions after its last commit, and these are filled
using one more secret, the padding secret. The promise is that every hidden
hash in a redacted proof depends on at least one secret that cannot be
derived from the proof: the secret of a removed commit, or the padding
secret. So nobody can recompute a hidden hash to test a guess about where
the commits end. *(`redaction_hides_count_opaque`)*

Promises 8 and 10 together are **count hiding**. Promises 1 to 8 are
`SatisfiesAuthSpec` in the Lean file; 9 and 10 are `SatisfiesSecrecySpec`.

### Forking a whole history

The promises above are about one author's proofs. Two consequences are
stated for a whole commit graph with many authors.

- **Forking keeps authenticity** *(`ForkAuthenticated`)*. Start with a set
  of proofs that authenticates a history. Choose a fork: a set of commits
  that contains every ancestor of each of its members. Redact every proof to
  the fork and drop the proofs left with nothing. The result authenticates
  exactly the commits of the history that are in the fork, and every proof
  in it is redacted for good. This follows from promises 1 to 8 alone,
  chiefly 5 and 6.
- **Forking keeps the discarded commits secret** *(`ForkRedactionSafe`)*.
  In addition, no proof in the result gives away the secret of a discarded
  commit. This needs promise 9 as well.

One fact about commit graphs explains why these operations fit real
histories *(`ForkCutsChainCleanly`)*. A writer's session is a chain: each
commit is an ancestor of the next. A fork always keeps a prefix of a chain,
and the difference between two forks is always one unbroken stretch of it.
So forking and splitting only ever ask for prefixes and contiguous slices of
a session.

### What is not promised

- **Secrecy is not stated in terms of probability.** Promises 9 and 10 say
  that certain secrets cannot be reached by the scheme's own derivation
  steps. They do not say that a hidden hash looks random.
- **A redacted proof still shows some things**: which positions its kept
  commits had in the session, and the session's size bucket.
- **Erasure is not enforced.** A party that kept the unredacted proof still
  has every secret. The promises concern what a redacted proof contains.
- **Promise 1 does not say a proof is complete or current.** It may show
  only some of the commits of a batch, and the batch may be an old one.
- **Nothing relates different sessions.** Order between two writers'
  commits comes from the commit graph, not from the proofs.
- **Promise 8 is about honest sessions**, compacted by a tracker.

### From here

Read [`lean/TwinPeaks/Spec.lean`](../lean/TwinPeaks/Spec.lean) next. Its
section 1 is the commit-graph fact, section 2 is the cast as a list of
operations, section 3 is promises 1 to 10, and section 4 is forking.
[`verification/CLAIMS.md`](../verification/CLAIMS.md) says how each promise
reaches the Rust crate.

## Part 2. How it works

Part 2 describes the construction in just enough detail to read the verifier.
It is written to be read just before
[`verification/TRANSCRIPTION.md`](../verification/TRANSCRIPTION.md), which
shows the verifier specification in Verus and in Lean. The
exact byte layouts and rules are in [`spec.md`](spec.md); section numbers
below refer to it.

The example is Alice's session of five commits, `c0` to `c4`.

### One tree per signature

Each time a writer signs, it builds a binary hash tree over its whole session
and signs the root. With five commits the tree has eight leaf positions:

```text
                       root   (signed)
                 /                        \
           [0,4)                           [4,8)
          /      \                        /      \
      [0,2)      [2,4)                [4,6)      pad(1,6)
      /   \      /   \                /   \
    L0    L1   L2    L3             L4    pad(0,5)
```

- **Leaves.** `L0` to `L4` are the written leaves. Leaf `i` is the hash of
  commit `ci` together with a secret 16-byte **salt** for position `i`.
- **Padding.** The tree is padded to the next power of two. Positions 5 to 7
  are filled by two **padding hashes**, each computed from a secret **pad**
  and its position. The pad is different for every signature.
- **Nodes.** Every other node is the hash of its two children.
- **Signature.** The writer signs a message made from the root, the
  session's public ID, the tree height (3 here) and the domain. The number
  of commits is not signed. Promise 8 depends on this.

The **height** of the tree for `n` commits is the smallest `H` with
`n <= 2^H`. The count of padded positions, `2^H - n`, is called
**unwritten**. (Sections 3.3 and 3.4.)

### Blocks and covers

This is the only arithmetic in the scheme, and every part of the verifier
uses it.

A **block** is a node of the tree, named by its height and the position of
its first leaf. Block `(2, 0)` is the node over leaves 0 to 3; block
`(0, 4)` is leaf 4. A block of height `h` covers `2^h` leaves and starts at
a multiple of `2^h`.

The **cover** of a range of leaves is the shortest list of blocks that
tiles the range exactly, left to right. There is exactly one.

| Range | Cover |
| --- | --- |
| leaves 0 to 4, the written leaves | `(2, 0)`, `(0, 4)` |
| leaves 5 to 7, the padding | `(0, 5)`, `(1, 6)` |
| leaves 0 to 2 | `(1, 0)`, `(0, 2)` |
| leaves 3 to 7 | `(0, 3)`, `(2, 4)` |

Two covers have names. The cover of all `n` written leaves is `peaks(n)`;
this is where the scheme's name comes from. Its last block, the one that the
newest leaf completed, is the **step block**. (Section 3.2.)

### One seed gives every salt

The salts are not independent. The writer picks one random **root seed**
per session. From it, a second binary tree of **seeds** is derived, with the
same shape as the hash tree: each block has a seed, and a block's seed gives
the seeds of its two children by hashing. The salt of leaf `i` is the seed
of block `(0, i)`.

Derivation runs downward only. Whoever knows the seed of a block can compute
the salt of every leaf in that block, and learns nothing about any leaf
outside it. This is what makes redaction possible without the author:
handing over the seeds of chosen blocks reveals exactly the salts of the
leaves in those blocks.

The pad is derived from the root seed separately and is not in the seed
tree, so no block seed gives it. The session's public ID is a hash of the
root seed. (Sections 3.1 and 3.2.)

### What a proof contains

Every proof, whatever it is for, has the same form. It describes one signed
tree and says, for each written position, whether that leaf is **revealed**
or **hidden**. Consecutive leaves of the same kind form a **run**.

| Field | Meaning |
| --- | --- |
| `author`, `seq_id` | The public key and the session's public ID. |
| `height`, `unwritten` | The tree's shape. The runs cover positions 0 up to `2^height - unwritten`, the proof's **span**. |
| `pad` | The pad, present exactly when `unwritten > 0`, so the verifier can recompute the padding hashes. |
| `first_hidden`, `run_lengths` | The runs, as alternating lengths. |
| `entries` | One commit for each revealed leaf, in order. |
| `hashes` | For each hidden run, the node hash of each block of its cover. |
| `seeds` | Seeds from which the salt of every revealed leaf can be derived. |
| `seed_mode` | Which seeds are given (below). |
| `signature` | The signature on the root. |

A hidden run costs one hash per block of its cover, not one per leaf.

The three **seed modes** differ only in which seeds the proof carries:

| Mode | Seeds carried | Salts they give |
| --- | --- | --- |
| `Prefix` | The seed of each block of `peaks(span)`. | Every written leaf. |
| `LooseStep` | The seed of the step block only. | The newest leaf (and the few before it in that block). |
| `Revealed` | The seed of each block in the cover of each revealed run. | The revealed leaves and no others. |

(Section 4.1.)

### The proofs in the example

| Proof | Runs | Mode, seeds | Hashes | Pad |
| --- | --- | --- | --- | --- |
| Alice's proof for `c4` alone (a **loose proof**) | hidden 0–3, revealed 4 | `LooseStep`: seed of `(0, 4)` | `(2, 0)` | yes |
| Bob's compacted proof (a **full-tree proof**) | revealed 0–4 | `Prefix`: seeds of `(2, 0)`, `(0, 4)` | none | yes |
| The server's first piece (a **boundary slice**) | revealed 0–1, hidden 2–4 | `Prefix`: the same two seeds | `(1, 2)`, `(0, 4)` | yes |
| Carol's fork (a **redacted proof**) | revealed 0–2, hidden 3–7 | `Revealed`: seeds of `(1, 0)`, `(0, 2)` | `(0, 3)`, `(2, 4)` | no |

Three things to see in this table:

- The full-tree proof has no hashes at all: one signature, two seeds and a
  pad for five commits. It never has more seeds than the binary digits of
  the count. This is promise 4.
- The boundary slice still holds the `Prefix` seeds, which give every salt.
  It hides commits to save space, not to keep them secret, and that is why
  two pieces can be joined again (promise 7).
- Carol's proof holds seeds for blocks `(1, 0)` and `(0, 2)` only. These
  give the salts of leaves 0, 1 and 2. The salts of leaves 3 and 4 would
  need a seed from higher in the seed tree, and the proof has none
  (promise 9).

Redaction also changes the tree's description: it sets `unwritten` to 0,
drops the pad, and extends the last hidden run to the end of the tree. In
Carol's proof the hash for block `(2, 4)` stands for leaf 4 and all the
padding together. A session of eight commits redacted to its first three
gives the same runs, the same blocks and the same counts (promise 8), and
nobody can recompute that hash without the salt of leaf 4 or the pad
(promise 10).

One more form appears in promise 3. When a tracker cannot fold in a loose
proof, it converts it to a **fallback**: the same proof in `Revealed` mode,
with the step seed replaced by the one salt of its leaf. (Sections 4.2, 7.2
and 8.1.)

### Verification

The verifier recomputes the root from the proof and checks the signature on
it. It does this in one pass, left to right. (Section 5; the numbers below
are the steps there.)

1. **Check the header** (steps 1 to 4). The key is valid; the height is
   under 64 and is the smallest that fits the span; the pad is present
   exactly when there is padding; the runs are non-empty, positive, and sum
   to the span; the number of entries matches the revealed runs; the number
   of seeds is right for the seed mode.
2. **Walk the runs** (steps 5 and 6). Keep a position, starting at 0.
   - For a hidden run, take the cover of the run and feed the next hash
     from `hashes` for each block.
   - For a revealed run, take the cover of the run. For each block, obtain
     its seed: in `Revealed` mode it is the next of `seeds`; otherwise it is
     derived from the carried seed of a block that contains it. From the
     block's seed derive the salt of each leaf, take the next commit from
     `entries`, and feed the leaf hash.
   - At the end, every hash, seed and entry must have been used.
3. **Add the padding** (step 7). If `unwritten > 0`, feed the padding hash
   of each block of the cover of the unwritten positions.
4. **Fold to a root** (step 8). "Feeding" means pushing onto a stack of
   `(height, hash)` pairs. Whenever the top two have the same height, they
   are replaced by their parent. At the end the stack must hold exactly one
   pair, at the proof's height. Its hash is the root.
5. **Check the signature** (step 9) on the message made from that root, the
   session ID, the height and the domain.

For Carol's proof the stack goes: leaf 0; leaf 1 merges with it into
`[0,2)`; leaf 2; the hash for `(0, 3)` merges with leaf 2 into `[2,4)`,
which merges with `[0,2)` into `[0,4)`; the hash for `(2, 4)` merges with
that into the root at height 3.

### Why the promises hold

| Promise | Reason, in one line |
| --- | --- |
| 1 | A proof that verifies recomputes a root the author signed. Changing a revealed commit changes the root unless a hash collides. The domain is part of the signed message. |
| 2 | Each step extends the tree by one leaf and signs the new root. The loose proof needs only the hashes of the blocks to the left. |
| 3 | A tracker keeps the hash and seed of each block of `peaks(n)`. The next loose proof, in order, lets it compute `peaks(n + 1)` and check the new root. Out of order, it converts to a fallback. |
| 4 | The tracker's seeds are exactly the `Prefix` seeds, and a full-tree proof needs no hashes. |
| 5 | Verifying a proof computes the hash of every block along the way, so the hashes for any new hidden run are available. The seed of any smaller block can be derived from a carried seed above it. |
| 6 | `Revealed` mode has only the seeds of revealed blocks. The `Prefix` seeds cannot be recovered from them. |
| 7 | Non-redacting slices keep the `Prefix` seeds and the pad. With all the commits back, that is the full-tree proof. |
| 8 | The signed message does not contain the count. Redaction removes the pad and `unwritten` and merges the tail into one hidden run. |
| 9 | Seed derivation runs downward only, and the redacted proof carries no seed above a hidden leaf. |
| 10 | Every hidden hash includes a hidden leaf's salt or a padding hash made with the pad. |

These are reasons, not proofs. The proofs are the Lean theorems listed in
[`lean/README.md`](../lean/README.md), and
[`verification/CLAIMS.md`](../verification/CLAIMS.md) says what each one
rests on.

### The same things under three names

The specification, the Lean model and the Verus specification name the same
objects differently. The Verus names are the headings of
`TRANSCRIPTION.md`. Lean proves that the two formal verifiers agree
(`CORRESPONDENCE.md` §2).

| Here | Lean (`lean/TwinPeaks/Impl/Verifier.lean`) | Verus (`src/spec.rs` and the modules it uses) |
| --- | --- | --- |
| block | `Peak` | `Block` |
| cover | `cover` | `spec_cover` |
| `peaks(n)` | `peaks` | `spec_peaks` |
| tree height | `treeHeight` | `spec_tree_height` |
| step block | `stepBlock` | `spec_step_block` |
| the hash functions | fields of `CryptoOps` | `spec_hash_leaf`, `spec_hash_node`, … |
| seed of a block inside a block | `deriveSubseed` | `spec_derive_subseed` |
| salts of a block's leaves | `streamBlockSalts` | `spec_stream_block_salts` |
| push onto the stack | `pushAndMerge` | `spec_push_and_merge` |
| fold | `feedBlocks` | `spec_feed_blocks` |
| proof, seed mode | `PeakProof`, `SeedMode` | `AbstractPeakProof`, `SeedMode` |
| header check | `headerChecksOk` | `spec_header_valid` |
| seed of a block from the carried seeds | `deriveFromCover` | `spec_derive_from_cover` |
| walk the runs | `parseRuns` | `spec_parse_runs` |
| padding hashes | `unwrittenBlocks` | `spec_unwritten_blocks` |
| verify | `verifyProofDetail` | `spec_verify_proof` |
| commit, as the scheme sees it | `Digest`, or `DigestRef` with a `resolve` function | `Digest`; `entries` resolved by a resolver |
| session, session ID | sequence, `seqId` | sequence, `seq_id` |
| batch | `SignedTree` | no counterpart |
