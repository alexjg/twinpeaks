# Cross-Fork Secrecy

A peer that holds every fork witness for one branch `A` of a forked history learns nothing about the _contents_ of the other branch `B`. The content of commits frequently have low entropy (English text, small counters, etc), so we assume the adversary can brute force contents and compare to digests unless they are sufficiently salted. The 128-bit leaf salt is the only thing that protects a `B` leaf `H(0, i) = BLAKE3_KEYED(K_LEAF, d_i || salt[i] || seq_id)`.

> [!IMPORTANT]
> This note treats `B`'s _shape_ as public: its leaf positions, the run lengths, the tree height and the leaf counts. Only salts, and the GGM seeds that derive them, are secret. Hiding the pre-fork leaf count is a separate property: see [Relation to count hiding](#relation-to-count-hiding).

This note has two parts:

- A symbolic proof, machine-checked in Lean ([`lean/TwinPeaks/Impl/CrossFork.lean`](../lean/TwinPeaks/Impl/CrossFork.lean)).
- A computational argument in the random-oracle model that builds on the symbolic proof.

## The Game

### In plain terms

A history forks into two branches, `A` and `B`. The adversary writes two versions of `B`, for example "we accept the offer" and "we reject the offer". The challenger flips a secret coin to pick one, and builds the real history with it. The adversary then gets the proofs for everything in `A`, including the history from before the fork, and has to say which version of `B` was picked.

The adversary does not have to reconstruct `B`: it already knows both versions word for word. This matches the real threat, because commit contents are often guessable, and the danger is that someone _confirms_ a guess. If the adversary cannot tell two versions apart that it wrote itself, it cannot confirm a guess about `B` either.

Blind guessing is right half the time, so what counts is how much better than that the adversary does. Both versions must have the same number of commits in the same positions, because this note does not claim to hide the shape of `B`.

### Formally

`CFS` is played between a challenger, who runs every honest writer, and an adversary `𝒜`.

1. `𝒜` chooses a history forked into `A` and `B`: the sequences, which leaf positions belong to each branch, and the digests of `A`'s leaves. `𝒜` also chooses _two_ digest assignments `B⁰` and `B¹` for `B`'s leaf positions. Both assignments have the same shape.
2. The challenger flips a bit `b`. For each sequence it samples a fresh uniform `K_root` ([§3.1](spec.md#31-writers-and-sequences)). It builds every tree with `B`'s leaves set by `Bᵇ` and signs each root.
3. `𝒜` adaptively asks for fork witnesses for sets of leaves inside `A`. It also gets every `seq_id` and verifying key. A fork witness is one of:
   - a redacted proof ([§8.3 step 3](spec.md#83-forking-and-redaction));
   - an unredacted proof kept verbatim ([§8.3 step 1](spec.md#83-forking-and-redaction)), if every leaf in its `[0, n)` is inside `A`, hidden leaves included.
4. `𝒜` outputs a guess `b'`. Its advantage is `|Pr[b' = b] − 1/2|`.

For example, `𝒜` might choose one sequence of five leaves that forks after leaf 2. History runs left to right, and the tree holds only one of the two `B` assignments:

```mermaid
flowchart LR
    subgraph A["Branch A"]
        a0["leaf 0<br/>a₀"] --> a1["leaf 1<br/>a₁"] --> a2["leaf 2<br/>a₂"]
    end
    subgraph B1["Branch B, assignment B¹"]
        y3["leaf 3<br/>y₃"] --> y4["leaf 4<br/>y₄"]
    end
    subgraph B0["Branch B, assignment B⁰"]
        x3["leaf 3<br/>x₃"] --> x4["leaf 4<br/>x₄"]
    end
    a2 -.-> y3
    a2 -.-> x3

    classDef inA fill:#d5e8f7,stroke:#2b6ca3,color:#10222f
    classDef inB fill:#fbe3cf,stroke:#b8621b,color:#2f1c0c
    class a0,a1,a2 inA
    class x3,x4,y3,y4 inB
```

Writers are honest and never leak `K_root` ([§6.4](spec.md#64-writer-state-is-never-persisted-or-shared)). `𝒜` is passive: it chooses the history and the queries, but it never corrupts a writer. Verbatim witnesses carry the seeds their writer produced.

## Symbolic result (Lean)

The model treats hashes as free constructors and GGM children as free terms. Signatures verify only on messages that an honest writer signed. Under that model, EUF-CMA is _proved_ (`msgOps_eufCma`), not assumed.

| Theorem                                        | Statement                                                                                                                                                                                                                                                    |
|------------------------------------------------|--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------|
| `redacted_seeds_structure`                     | Each seed in a redacted witness is the GGM node of an aligned block, and the witness reveals every leaf of that block.                                                                                                                                       |
| `VerbatimInside.seedInside`                    | Each seed in a verbatim `Prefix` or `LooseStep` witness is the GGM node of an aligned block of written `A` leaves.                                                                                                                                           |
| `crossFork_salt_not_derivable`                 | The seeds and pads of _all_ `A` witnesses, redacted or verbatim, from any number of sequences, derive no salt of any leaf outside `A`.                                                                                                                       |
| `crossFork_secrecy`                            | Every equality test the adversary can compute from the witnesses has the same outcome when the contents of every leaf outside `A` are relabelled by any injective `π`.                                                                                       |
| `crossFork_relabelled_world`                   | The relabelled frame is exactly the frame of honest `A` witnesses in the world `W'` where `B` holds the `π`-relabelled contents. `W'` differs from `W` only in `B`'s contents, and each relabelled witness verifies in `W'` and reveals the same `A` leaves. |
| `crossFork_worlds_indistinguishable`           | The adversary's views in `W` and `W'` pass exactly the same equality tests.                                                                                                                                                                                  |
| `CrossForkExample.crossFork_nonvacuous`        | A concrete fork with one witness of each seed mode satisfies every hypothesis and has a hidden `B` leaf. Checked by the kernel.                                                                                                                              |
| `CrossForkExample.prefix_seed_unauthenticated` | Counterexample: without the honest-seeds hypothesis below, a verifying `Prefix` witness can carry a `B` salt. Checked by the kernel.                                                                                                                         |

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The honest-writer hypotheses are:

- Salts come from a per-sequence root: `salt[i] = seed(0, i)` under that sequence's `K_root`.
- Trees of the same sequence agree on the digest at every index. A sequence is append-only, so its trees are prefixes of each other.
- Every height is at most 64.
- A verbatim witness carries its writer's own cover seeds. Verification cannot check this: a `Prefix` proof may hide a whole cover block, and then nothing binds that block's seed. The seeds of redacted witnesses need no such hypothesis, because each one derives a revealed leaf's salt.
- Pads come from the same root: `pad = hashPad(K_root, n)`. A witness that still carries a pad carries its writer's own. Redacted fork proofs carry none.

## Computational argument

### Model

The keys of [§2.2](spec.md#22-blake3-keyed-domain-separation) are fixed public constants, and every secret (`K_root`, GGM seeds, salts, pads) is part of a hash _message_, not a key. A standard PRF assumption therefore does not apply. We model each `BLAKE3_KEYED(K_x, ·)` as an independent random oracle `O_x`, for `x ∈ {LEAF, NODE, UNWRITTEN, PAD, SIGN(D), SEQ, GGM_L, GGM_R}`. Each oracle returns 32 octets, truncated to 16 where [§2.2](spec.md#22-blake3-keyed-domain-separation) says `[0..16]`. Ed25519 is used as a black box: a signature is a function of the signing key and the 32-octet message `M`.

Define:

- `L`: the total number of leaves the honest writers write.
- `Hid`: the set of GGM nodes that are an ancestor-or-self of some `B` salt. Each root-to-leaf path has 65 nodes, so `N = |Hid| ≤ 65 · |B|`.
- `q`: the number of oracle queries `𝒜` makes.

### Theorem

```text
Adv_CFS(𝒜) ≤ q · N / 2^128  +  (65 · L)^2 / 2^129
```

### Proof

The proof has two games and one identical-until-bad step.

#### Step 1: the held seeds (symbolic core)

`Hid` is ancestor-closed: an ancestor of an ancestor of a `B` salt is itself an ancestor of that salt. By `crossFork_salt_not_derivable`, no held seed derives a `B` salt, so no held seed is in `Hid`. Because `Hid` is ancestor-closed, no descendant of a held seed is in `Hid` either. This uses only the shape of the GGM tree, so it holds in the computational model unchanged.

#### Step 2: private inputs

Call an oracle input _private_ if its secret field holds the value of a node in `Hid`:

| Oracle               | Input                                     | Secret field |
|----------------------|-------------------------------------------|--------------|
| `O_GGM_L`, `O_GGM_R` | `seed(16) ‖ seq_id(16) ‖ BE1(c) ‖ BE8(p)` | `seed`       |
| `O_LEAF`             | `digest(32) ‖ salt(16) ‖ seq_id(16)`      | `salt`       |
| `O_SEQ`              | `k_root(16)`                              | `k_root`     |
| `O_PAD`              | `k_root(16) ‖ BE8(n)`                     | `k_root`     |

`O_NODE`, `O_UNWRITTEN` and `O_SIGN(D)` inputs are never private: they hold no `Hid` value. A pad is an input of `O_UNWRITTEN`, but it is not in `Hid`, because it derives no salt and no digest depends on it. `𝒜` may even hold it. The challenger makes exactly these private queries:

- the children of each `Hid` node, `Hid` or not;
- the leaf hash of each `B` leaf;
- `seq_id` and every `pad_n` of each sequence that has a `B` leaf, since its `K_root` is in `Hid`.

#### Step 3: the games

- `G_b` is the real game with challenge bit `b`. All oracles are sampled lazily from one table.
- `G'_b` is the same, except:
  - each `Hid` value is sampled directly as a uniform 16-octet string;
  - each private query is answered from a second table that is indexed by the _node_ it belongs to, not by its input bytes. This covers a `Hid` node's child, a `B` leaf's hash, a sequence's `seq_id`, and its pad at each `n`. So two trees of the same sequence share an entry, and distinct nodes never do;
  - the adversary's queries always go to the public table.

In `G'_b`, no computation that `𝒜` can observe uses a `Hid` value. The outputs of private queries are fresh, uniform and indexed by node, so they do not depend on any digest. The `B` digests appear only in private `O_LEAF` queries. Every other value the challenger computes is the same function of these outputs and of `A`'s data for `b = 0` and `b = 1`: other GGM nodes, node hashes, roots, signing messages, Ed25519 signatures and witnesses. The game fixes the shape, so `𝒜`'s view in `G'_b` does not depend on `b`, and `Pr[b' = b] = 1/2`.

#### Step 4: identical until bad

Define two events:

- `Bad_q`: `𝒜` queries a private input.
- `Coll`: two distinct GGM nodes that the challenger computes have the same value. The nodes include each `K_root`, and may belong to different sequences.

Suppose neither event happens. Then private inputs belong to distinct nodes, so they are distinct. In `G_b` each private input gets a fresh entry in the shared table, and `𝒜` never reads that entry. The same entry is fresh in `G'_b`. Both games then run identically under the obvious coupling. By the fundamental lemma of game playing,

```text
Adv_CFS(𝒜) = |Pr_G[b' = b] − 1/2| ≤ Pr_G'[Bad_q] + Pr_G'[Coll].
```

#### Step 5: `Bad_q`

In `G'_b`, `𝒜`'s view is independent of the `N` values in `Hid`, by [step 3](#step-3-the-games). So each query `𝒜` makes is independent of those values too. One query has one secret field, and that field equals one given `Hid` value with probability `2^-128`. A union bound over the `N` values and the `q` queries gives

```text
Pr_G'[Bad_q] ≤ q · N / 2^128.
```

[Step 1](#step-1-the-held-seeds-symbolic-core) is what makes this bound hold. If `𝒜` held a seed in `Hid`, or an ancestor of a `Hid` node, it could compute a private input without guessing.

#### Step 6: `Coll`

Order the challenger's GGM nodes top-down. When a node is reached, its value is one of two things:

- a fresh uniform 16-octet string: a root, a `Hid` node, or a private child;
- the truncated output of a public oracle on `parent ‖ seq_id ‖ BE1(c) ‖ BE8(p)`.

In the second case the output is fresh unless an earlier node with the same `seq_id` and position `(c, p)` has an equal parent value. That would already be a collision. So until the first collision, every value is uniform and independent of the earlier ones. The challenger computes at most `M ≤ 65 · L` nodes, since every node lies on the 65-node path to a written leaf. A birthday bound gives

```text
Pr_G'[Coll] ≤ M(M − 1) / 2^129 ≤ (65 · L)^2 / 2^129.
```

Steps [4](#step-4-identical-until-bad)–[6](#step-6-coll) together give the theorem. ∎

> [!NOTE]
> `𝒜` may query public inputs that the challenger later uses, for example a child of an `A` seed. This changes nothing: in both games the answer comes from the same public table. The coupling only has to separate private inputs.

### Reading the bound

The first term is a union bound over all `N` hidden nodes, and it is loose. Every GGM and leaf input binds the `seq_id` and a position, so one such query can match only one hidden node, however many sequences `𝒜` has collected. Only `O_SEQ` and `O_PAD` inputs lack a `seq_id`, and those can match any hidden `K_root`. Even the loose bound is small: `N = 2^30` hidden nodes and `q = 2^70` queries give at most `2^-28`. The 128-bit salt and seed width sets this limit, not the GGM tree.

## Relation to count hiding

The CFS game fixes the shape, so both worlds have the same leaf counts. Hiding the pre-fork leaf count `n` is a separate property, which the spec provides with a per-signature pad ([§3.3](spec.md#33-merkle-nodes-and-unwritten-padding), [§9.4](spec.md#94-count-hiding)). [`CountHiding.lean`](../lean/TwinPeaks/Impl/CountHiding.lean) proves that redacted proofs of the same height have the same shape. `redacted_hidden_blocks_blinded` in [`Refinement.lean`](../lean/TwinPeaks/Impl/Refinement.lean) proves that every hidden hash has an input the holder cannot derive.

Two things remain open.

- **Equivalence for different counts.** No theorem yet states that worlds with different `n` are statically equivalent, the way `crossFork_secrecy` does for different contents.
- **Several trees of one sequence.** [§9.4](spec.md#94-count-hiding) covers a holder of _one_ redacted proof. Redacted proofs cut from two signatures of the same sequence can be compared: a block that was fully written at both has the same hash in both, and any other block does not. For height-3 trees that keep the first five leaves, the holder compares a proof cut at `n` with one cut at `8`:

  | `n` | Block `[5, 6)` | Block `[6, 8)` | Holder learns   |
  |-----|----------------|----------------|-----------------|
  | 5   | differs        | differs        | `n = 5`         |
  | 6   | equal          | differs        | `n ∈ {6, 7}`    |
  | 7   | equal          | differs        | `n ∈ {6, 7}`    |

  Slicing every redacted fork witness of a sequence from one tree avoids this.

## What this does not cover

- **Writer compromise.** If `𝒜` learns a writer's `K_root`, every salt of that sequence is exposed. This protocol has no post-compromise healing. In practice the writer's device also holds `B`'s commits in plaintext, so the salts matter only after `B` is discarded. [§6.3](spec.md#63-sequence-rotation-and-bounding-incremental-proof-size) drops the old `K_root` only when the next own digest is written, so [§8.3](spec.md#83-forking-and-redaction) also requires a fork to retire every writer whose sequence has leaves outside `D`, and to erase its `K_root`.
- **The standard model.** A proof without random oracles would need a secret value in the _key_ position. One option is `BLAKE3_KEYED(seed, tag || BE1(c) || BE8(p))` for the GGM children, which turns the GGM theorem into a PRF reduction. The leaf hash would also need to hide its digest without a random oracle, for example by keying the leaf hash with the salt. That is a change to the wire format, so it is listed here but not proposed.
- **Unredacted proofs that reach into `B`.** These break CFS outright: their `cover(0, n)` seeds derive every salt. [§8.3](spec.md#83-forking-and-redaction) forbids sharing one. A proof reaches into `B` if _any_ leaf in its `[0, n)` is in `B`, even when every leaf it reveals is in `A`.
- **Side channels.** Proof sizes, timing and host indexes ([§9](spec.md#9-security-and-privacy)) are out of scope.
