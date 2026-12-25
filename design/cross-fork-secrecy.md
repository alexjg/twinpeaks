# Cross-fork secrecy

A peer that holds every fork witness for one branch `A` of a forked
history learns nothing about the _contents_ of the other branch `B`. Commit
contents often have low entropy (short text edits, small counters), so we
assume the adversary can enumerate every candidate digest. The 128-bit leaf
salt is the only thing that protects a `B` leaf `H(0, i) = BLAKE3_KEYED(K_LEAF,
d_i || salt[i])`.

> [!IMPORTANT]
> `B`'s _shape_ is public: its leaf positions, the run lengths, the tree height
> and the witnesses themselves. Only salts, and the GGM seeds that derive them,
> are secret. See ADR-012. The leaf count is part of the shape, and today it
> leaks: see [TODO: hiding the leaf count](#todo-hiding-the-leaf-count).

This note has two parts:

- A symbolic proof, machine-checked in Lean (`lean/TwinPeaks/Impl/CrossFork.lean`).
- A computational argument in the random-oracle model that builds on the
  symbolic proof.

## The game

`CFS` is played between a challenger, who runs every honest writer, and an
adversary `𝒜`.

1. `𝒜` chooses a history forked into `A` and `B`: the sequences, which leaf
   positions belong to each branch, and the digests of `A`'s leaves. `𝒜` also
   chooses _two_ digest assignments `B⁰` and `B¹` for `B`'s leaf positions.
   Both assignments have the same shape.
2. The challenger flips a bit `b`. For each sequence it samples a fresh
   uniform `K_root` (§3.1). It builds every tree with `B`'s leaves set by `Bᵇ`
   and signs each root.
3. `𝒜` adaptively asks for fork witnesses for sets of leaves inside `A`. It also
   gets every `seq_id` and verifying key. A fork witness is one of:
   - a redacted proof (§8.3 step 3);
   - an unredacted proof kept verbatim (§8.3 step 1), if every leaf in its
     `[0, n)` is inside `A`, hidden leaves included.
4. `𝒜` outputs a guess `b'`. Its advantage is `|Pr[b' = b] − 1/2|`.

Writers are honest and never leak `K_root` (§6.4). `𝒜` is passive: it chooses
the history and the queries, but it never corrupts a writer. Verbatim witnesses
carry the seeds their writer produced.

## Symbolic result (Lean)

The model treats hashes as free constructors and GGM children as free terms.
Signatures verify only on messages that an honest writer signed. Under that
model, EUF-CMA is _proved_ (`msgOps_eufCma`), not assumed.

| Theorem                                        | Statement                                                                                                                                                                                                                                                    |
|------------------------------------------------|--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `redacted_seeds_structure`                     | Each seed in a redacted witness is the GGM node of an aligned block, and the witness reveals every leaf of that block.                                                                                                                                       |
| `VerbatimInside.seedInside`                    | Each seed in a verbatim `Prefix` or `LooseStep` witness is the GGM node of an aligned block of written `A` leaves.                                                                                                                                           |
| `crossFork_salt_not_derivable`                 | The seeds of _all_ `A` witnesses, redacted or verbatim, from any number of sequences, derive no salt of any leaf outside `A`.                                                                                                                                |
| `crossFork_secrecy`                            | Every equality test the adversary can compute from the witnesses has the same outcome when the contents of every leaf outside `A` are relabelled by any injective `π`.                                                                                       |
| `crossFork_relabelled_world`                   | The relabelled frame is exactly the frame of honest `A` witnesses in the world `W'` where `B` holds the `π`-relabelled contents. `W'` differs from `W` only in `B`'s contents, and each relabelled witness verifies in `W'` and reveals the same `A` leaves. |
| `crossFork_worlds_indistinguishable`           | The adversary's views in `W` and `W'` pass exactly the same equality tests.                                                                                                                                                                                  |
| `CrossForkExample.crossFork_nonvacuous`        | A concrete fork with one witness of each seed mode satisfies every hypothesis and has a hidden `B` leaf. Checked by the kernel.                                                                                                                              |
| `CrossForkExample.prefix_seed_unauthenticated` | Counterexample: without the honest-seeds hypothesis below, a verifying `Prefix` witness can carry a `B` salt. Checked by the kernel.                                                                                                                         |
| `CountLeak.forks_padding`                      | Counterexample to hiding the count: redacted forks with the same header still reveal `n`. Checked by the kernel. See the TODO below.                                                                                                                         |

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The `CountLeak` theorems need only `propext` and `Quot.sound`.

The honest-writer hypotheses are:

- Salts come from a per-sequence root: `salt[i] = seed(0, i)` under that
  sequence's `K_root`.
- Trees of the same sequence agree on the digest at every index. A sequence is
  append-only, so its trees are prefixes of each other.
- Every height is at most 64.
- A verbatim witness carries its writer's own cover seeds. Verification cannot
  check this: a `Prefix` proof may hide a whole cover block, and then nothing
  binds that block's seed. The seeds of redacted witnesses need no such
  hypothesis, because each one derives a revealed leaf's salt.

## Computational argument

### Model

The seven keys of §2.2 are fixed public constants, and every secret (`K_root`,
GGM seeds, salts) is part of a hash _message_, not a key. A standard PRF
assumption therefore does not apply. We model each `BLAKE3_KEYED(K_x, ·)` as an
independent random oracle `O_x`, for `x ∈ {LEAF, NODE, UNWRITTEN, SIGN(D), SEQ,
GGM_L, GGM_R}`. Each oracle returns 32 octets, truncated to 16 where §2.2 says
`[0..16]`. Ed25519 is used as a black box: a signature is a function of the
signing key and the 32-octet message `M`.

Define:

- `L`: the total number of leaves the honest writers write.
- `Hid`: the set of GGM nodes that are an ancestor-or-self of some `B` salt.
  Each root-to-leaf path has 65 nodes, so `N = |Hid| ≤ 65 · |B|`.
- `q`: the number of oracle queries `𝒜` makes.

### Theorem

```text
Adv_CFS(𝒜) ≤ q · N / 2^128  +  (65 · L)^2 / 2^129
```

### Proof

The proof has two games and one identical-until-bad step.

#### Step 1: the held seeds (symbolic core)

`Hid` is ancestor-closed: an
ancestor of an ancestor of a `B` salt is itself an ancestor of that salt. By
`crossFork_salt_not_derivable`, no held seed derives a `B` salt, so no held
seed is in `Hid`. Because `Hid` is ancestor-closed, no descendant of a held
seed is in `Hid` either. This uses only the shape of the GGM tree, so it holds
in the computational model unchanged.

#### Step 2: private inputs

Call an oracle input _private_ if its secret field
holds the value of a node in `Hid`:

| Oracle | Input | Secret field |
| --- | --- | --- |
| `O_GGM_L`, `O_GGM_R` | `seed(16) ‖ BE1(c) ‖ BE8(p)` | `seed` |
| `O_LEAF` | `digest(32) ‖ salt(16)` | `salt` |
| `O_SEQ` | `k_root(16)` | `k_root` |

`O_NODE`, `O_UNWRITTEN` and `O_SIGN(D)` have no secret field, so their inputs
are never private. The challenger makes exactly these private queries:

- the children of each `Hid` node, `Hid` or not;
- the leaf hash of each `B` leaf;
- `seq_id` of each sequence that has a `B` leaf, since its `K_root` is in `Hid`.

#### Step 3: the games

- `G_b` is the real game with challenge bit `b`. All oracles are sampled
  lazily from one table.
- `G'_b` is the same, except:
  - each `Hid` value is sampled directly as a uniform 16-octet string;
  - each private query is answered from a second table that is indexed by the
    _node_ it belongs to, not by its input bytes. This covers a `Hid` node's
    child, a `B` leaf's hash, and a sequence's `seq_id`. So two trees of the
    same sequence share an entry, and distinct nodes never do;
  - the adversary's queries always go to the public table.

In `G'_b`, no computation that `𝒜` can observe uses a `Hid` value. The
outputs of private queries are fresh, uniform and indexed by node, so they do
not depend on any digest. The `B` digests appear only in private `O_LEAF`
queries. Every other value the challenger computes is the same function of
these outputs and of `A`'s data for `b = 0` and `b = 1`: other GGM nodes, node
hashes, roots, signing messages, Ed25519 signatures and witnesses. The game
fixes the shape, so `𝒜`'s view in `G'_b` does not depend on `b`, and
`Pr[b' = b] = 1/2`.

#### Step 4: identical until bad

Define two events:

- `Bad_q`: `𝒜` queries a private input.
- `Coll`: two distinct GGM nodes that the challenger computes have the same
  value. The nodes include each `K_root`, and may belong to different
  sequences.

Suppose neither event happens. Then private inputs belong to distinct nodes,
so they are distinct. In `G_b` each private input gets a fresh entry in the
shared table, and `𝒜` never reads that entry. The same entry is fresh in
`G'_b`. Both games then run identically under the obvious coupling. By the
fundamental lemma of game playing,

```text
Adv_CFS(𝒜) = |Pr_G[b' = b] − 1/2| ≤ Pr_G'[Bad_q] + Pr_G'[Coll].
```

#### Step 5: `Bad_q`

In `G'_b`, `𝒜`'s view is independent of the `N` values
in `Hid`, by step 3. So each query `𝒜` makes is independent of those values
too. One query has one secret field, and that field equals one given `Hid`
value with probability `2^-128`. A union bound over the `N` values and the `q`
queries gives

```text
Pr_G'[Bad_q] ≤ q · N / 2^128.
```

Step 1 is what makes this bound hold. If `𝒜` held a seed in `Hid`, or an
ancestor of a `Hid` node, it could compute a private input without guessing.

#### Step 6: `Coll`

Order the challenger's GGM nodes top-down. When a node is
reached, its value is one of two things:

- a fresh uniform 16-octet string: a root, a `Hid` node, or a private child;
- the truncated output of a public oracle on `parent ‖ BE1(c) ‖ BE8(p)`.

In the second case the output is fresh unless an earlier node in the same
position `(c, p)` has an equal parent value. That would already be a
collision. So until the first collision, every value is uniform and
independent of the earlier ones. The challenger computes at most `M ≤ 65 · L`
nodes, since every node lies on the 65-node path to a written leaf. A birthday
bound gives

```text
Pr_G'[Coll] ≤ M(M − 1) / 2^129 ≤ (65 · L)^2 / 2^129.
```

Steps 4–6 together give the theorem. ∎

> [!NOTE]
> `𝒜` may query public inputs that the challenger later uses, for example a
> child of an `A` seed. This changes nothing: in both games the answer comes
> from the same public table. The coupling only has to separate private
> inputs.

### Reading the bound

The first term is the cost of a multi-target attack. An adversary with `q`
hash evaluations that sees `N` hidden nodes recovers some `B` salt with
probability about `q · N / 2^128`. For example, `N = 2^30` hidden nodes and
`q = 2^70` queries give `2^-28`. This limit is set by the 128-bit salt and seed
width. It is not a weakness of the GGM tree.

## TODO: hiding the leaf count

> [!WARNING]
> A redacted fork proof does not hide the pre-fork leaf count `n`. Spec §9
> ("Leaf count is not hidden") states this. Every related note in the repo is
> tagged `TODO(count-hiding)`, so `rg 'count-hiding'` finds them all.

### The leak

The hidden run `[r, 2^H)` is emitted as one hash per aligned block (§8.1 step
3). A block that is all padding hashes to the public constant `UNWRITTEN[h]`,
so anyone can tell which hidden blocks are empty. `n` stays hidden only within
the one block that holds the boundary between written leaves and padding.
`H = tree_height(n)` reveals `n ∈ (2^(H-1), 2^H]` in all cases.

`CountLeak` in `CrossFork.lean` forks height-3 trees to their first five
leaves:

| `n` | Hidden blocks    | Attacker learns |
|-----|------------------|-----------------|
| 5   | padding, padding | `n = 5`         |
| 6   | leaf, padding    | `n = 6`         |
| 7   | leaf, mixed      | `n ∈ {7, 8}`    |
| 8   | leaf, leaf-only  | `n ∈ {7, 8}`    |

All four proofs have the same header (`forks_same_header`). The CFS result
does not depend on the count, because it treats the shape as public.

### Planned fix

This change needs a new wire-format version, so it will go on its own branch.

1. **Fixed height.** Every tree of a sequence has the same height `H`, for
   example `12 = log₂ K_hard`. `2^H` caps a sequence, so rotation becomes
   required. This removes the factor-of-2 leak.
2. **Per-tree chaff for padding.** Replace `UNWRITTEN[h]` with
   `KEYED(K_UNWRITTEN, c_n ‖ BE1(h) ‖ BE8(p))`, where
   `c_n = KEYED(K_PAD, K_root ‖ BE8(n))` is one chaff seed for each signed tree:
   - unredacted proofs carry `c_n` (16 octets), so verifiers can still check
     that `[n, 2^H)` is empty;
   - redacted proofs drop `c_n`, so padding blocks look like any other
     hidden hash.
3. **One tree per sequence when forking.** Slice every fork witness of a
   sequence from the same tree, the reunited proof of §8.2.

Three traps to avoid:

- **Chaff must differ per tree, so `c_n` binds `n`.** With fixed per-block
  chaff, an older tree of the same sequence would show which blocks are still
  padding.
- **Chaff must not be derived from GGM nodes.** Seeds to the right of `n`
  derive the salts of future leaves.
- **Two straddling trees can be compared.** Blocks that are fully written are
  equal in both, which is why rule 3 exists.

The symbolic proof would add an opaque `chaff` term that cannot be derived
without `c_n`. It would show that worlds with the same `r` and different `n`
are statically equivalent.

## What this does not cover

- **Writer compromise.** If `𝒜` learns a writer's `K_root`, every salt of that
  sequence is exposed. This protocol has no post-compromise healing. In
  practice the writer's device also holds `B`'s commits in plaintext, so the
  salts matter only after `B` is discarded. §6.3 drops the old `K_root` only
  when the next own digest is written, so §8.3 also requires a fork to retire
  every writer whose sequence has leaves outside `D`, and to erase its `K_root`.
- **The standard model.** A proof without random oracles would need a secret
  value in the _key_ position. One option is `BLAKE3_KEYED(seed, tag || BE1(c)
  || BE8(p))` for the GGM children, which turns the GGM theorem into a PRF
  reduction. The leaf hash would also need to hide its digest without a random
  oracle, for example by keying the leaf hash with the salt. That is a change
  to the wire format, so it is listed here but not proposed.
- **Unredacted proofs that reach into `B`.** These break CFS outright: their
  `cover(0, n)` seeds derive every salt. §8.3 forbids sharing one. A proof
  reaches into `B` if _any_ leaf in its `[0, n)` is in `B`, even when every leaf
  it reveals is in `A`.
- **Side channels.** Proof sizes, timing and host indexes (§9) are out of
  scope.
