# Cross-fork secrecy

A peer that holds every redacted witness for one branch `A` of a forked
history learns nothing about the _contents_ of the other branch `B`. Commit
contents often have low entropy (short text edits, small counters), so we
assume the adversary can enumerate every candidate digest. The 128-bit leaf
salt is the only thing that protects a `B` leaf `H(0, i) = BLAKE3_KEYED(K_LEAF,
d_i || salt[i])`.

> [!IMPORTANT]
> `B`'s _shape_ is public: its leaf positions, the run lengths, the tree height
> and the witnesses themselves. Only salts, and the GGM seeds that derive them,
> are secret. See ADR-012.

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
3. `𝒜` adaptively asks for redacted witnesses (§8.3 step 3) for sets of leaves
   inside `A`. It also gets every `seq_id` and verifying key.
4. `𝒜` outputs a guess `b'`. Its advantage is `|Pr[b' = b] − 1/2|`.

Writers are honest and never leak `K_root` (§6.4). `𝒜` is passive: it chooses
the history and the queries, but it never corrupts a writer.

## Symbolic result (Lean)

The model treats hashes as free constructors and GGM children as free terms.
Signatures verify only on messages that an honest writer signed. Under that
model, EUF-CMA is _proved_ (`msgOps_eufCma`), not assumed.

| Theorem                                 | Statement                                                                                                                                                                                                                                                    |
|-----------------------------------------|--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `redacted_seeds_structure`              | Each seed in a redacted witness is the GGM node of an aligned block, and the witness reveals every leaf of that block.                                                                                                                                       |
| `crossFork_salt_not_derivable`          | The seeds of _all_ `A` witnesses, from any number of sequences, derive no salt of any leaf outside `A`.                                                                                                                                                      |
| `crossFork_secrecy`                     | Every equality test the adversary can compute from the witnesses has the same outcome when the contents of every leaf outside `A` are relabelled by any injective `π`.                                                                                       |
| `crossFork_relabelled_world`            | The relabelled frame is exactly the frame of honest `A` witnesses in the world `W'` where `B` holds the `π`-relabelled contents. `W'` differs from `W` only in `B`'s contents, and each relabelled witness verifies in `W'` and reveals the same `A` leaves. |
| `crossFork_worlds_indistinguishable`    | The adversary's views in `W` and `W'` pass exactly the same equality tests.                                                                                                                                                                                  |
| `CrossForkExample.crossFork_nonvacuous` | A concrete fork satisfies every hypothesis and has a hidden `B` leaf. Checked by the kernel.                                                                                                                                                                 |

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The honest-writer hypotheses are:

- Salts come from a per-sequence root: `salt[i] = seed(0, i)` under that
  sequence's `K_root`.
- Trees of the same sequence agree on the digest at every index. A sequence is
  append-only, so its trees are prefixes of each other.
- Every height is at most 64.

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

The proof is an identical-until-bad argument over lazily sampled oracles.

1. **Seeds held (symbolic core).** By `redacted_seeds_structure` and
   `crossFork_salt_not_derivable`, every seed in an `A` witness is the GGM node
   of a block that lies wholly inside `A`. So no node of `Hid` is held, and
   none is a descendant of a held seed. Hashing held values with `O_GGM_L` and
   `O_GGM_R` reaches only nodes outside `Hid`. The proof uses only the tree
   structure, so it carries over unchanged from the symbolic model.

2. **Bad event.** Let `Bad` be the event that either:
   - `𝒜` queries some oracle on a message whose seed or salt field equals the
     value of a node in `Hid`; or
   - two of the at most `65 · L` GGM nodes the honest writers compute have the
     same value.

3. **Identical until bad.** While `Bad` has not happened, each value in `Hid`
   is used only inside the challenger's own oracle queries. Each output of
   those queries is a fresh uniform string, so:
   - every `B` leaf hash `O_LEAF(d || salt)` is uniform and independent of
     `d`, whether `d` comes from `B⁰` or `B¹`;
   - every node hash above a `B` leaf, every root and every signing message
     `M` is then a fixed function of values with the same distribution for
     `b = 0` and `b = 1`, and so is every signature;
   - `seq_id = O_SEQ(K_root)` is uniform and independent of `K_root`'s value.

   The shape is the same for both values of `b` by the rules of the game. So,
   conditioned on `¬Bad`, `𝒜`'s view has the same distribution for `b = 0` and
   `b = 1`. This is the computational version of
   `crossFork_worlds_indistinguishable`.

4. **Bounding `Bad`.**
   - _Queries:_ until `Bad` happens, each node in `Hid` is uniform over at
     least `2^128 − 65 · L` values given `𝒜`'s view. One query can name one
     seed or salt value, so it hits some node in `Hid` with probability at most
     about `N / 2^128`. Over `q` queries, this term is `q · N / 2^128`.
   - _Collisions:_ the birthday bound over the honest nodes gives
     `(65 · L)^2 / 2^129`.

   By the fundamental lemma of game playing, `Adv_CFS(𝒜) ≤ Pr[Bad]`. ∎

### Reading the bound

The first term is the cost of a multi-target attack. An adversary with `q`
hash evaluations that sees `N` hidden nodes recovers some `B` salt with
probability about `q · N / 2^128`. For example, `N = 2^30` hidden nodes and
`q = 2^70` queries give `2^-28`. This limit is set by the 128-bit salt and seed
width. It is not a weakness of the GGM tree.

## What this does not cover

- **Writer compromise.** If `𝒜` learns a writer's `K_root`, every salt of that
  sequence is exposed. This protocol has no post-compromise healing.
- **The standard model.** A proof without random oracles would need a secret
  value in the _key_ position. One option is `BLAKE3_KEYED(seed, tag || BE1(c)
  || BE8(p))` for the GGM children, which turns the GGM theorem into a PRF
  reduction. The leaf hash would also need to hide its digest without a random
  oracle, for example by keying the leaf hash with the salt. That is a change
  to the wire format, so it is listed here but not proposed.
- **Proofs that are not redacted.** §8.3 step 1 keeps a fragment verbatim only
  when it lies wholly inside `D`. The Lean theorems assume
  `seed_mode = Revealed`, as step 3 produces.
- **Side channels.** Proof sizes, timing and host indexes (§9) are out of
  scope.
