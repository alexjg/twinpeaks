# Post-quantum Twin Peaks

_Status: proposal. Nothing here is implemented, and [`spec.md`](spec.md) still describes the current format._

Twin Peaks was designed around Ed25519, which a large quantum computer would break. The post-quantum replacements have signatures 40 to 120 times larger. This note says what has to change.

## Summary

1. **The core stops checking signatures.** It checks a proof and outputs a 32-octet _statement_. A layer above checks that the author authorized that statement.
2. **There is no algorithm field.** Each protocol that embeds Twin Peaks fixes one signature scheme. We define one recommended profile, ML-DSA-65.
3. **Proofs name the author by a 32-octet ID**, not by a public key, and the statement binds that ID.
4. **One signature can cover many sequences.** A batch is itself a Twin Peaks sequence whose leaves are statements.
5. **`seq_id` becomes random** instead of being derived from `K_root`.

Items 1, 2, 3 and 5 change the format, so they belong in one version bump. Item 4 can follow separately.

## Does the design survive large signatures?

Yes. The purpose of Twin Peaks is to replace many signatures with few, so it saves more as signatures grow. What changes is where the remaining cost sits.

This is the cost of 10,000 commits written in sessions of 50. It counts signatures, seeds and pads, and leaves out digests and header fields.

| Scheme | Public key | Signature | One signature per commit | One per sequence (today) | One per batch |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ed25519 | 32 B | 64 B | 640 KB | 25.6 KB | 12.9 KB |
| ML-DSA-44 | 1,312 B | 2,420 B | 24.2 MB | 497 KB | 15.3 KB |
| ML-DSA-65 | 1,952 B | 3,309 B | 33.1 MB | 675 KB | 16.2 KB |
| ML-DSA-87 | 2,592 B | 4,627 B | 46.3 MB | 938 KB | 17.5 KB |
| SLH-DSA-128s | 32 B | 7,856 B | 78.6 MB | 1.58 MB | 20.7 KB |

"One signature per commit" counts signatures only. The other columns include 64 octets per sequence (three seeds and a pad), and the last also includes 64 octets for the batch.

Two costs remain:

- **Short sessions.** `K_root` is never persisted (§6.4), so every restart begins a new sequence, and every sequence keeps a signature. [Batching](#batching) fixes this.
- **Live edits.** Every step carries a signature until it is compacted. [Signing once per flush](#signing-once-per-flush) reduces this.

## The core outputs a statement

Today, `verify_proof` recomputes the root, hashes it into the signed message and checks the signature. Only the last step depends on the signature scheme, so we cut there:

```text
             ┌──────────────── core ────────────────┐      ┌──── layer above ────┐
 PeakProof ─▶│ check runs, seeds, hashes ─▶ root ─▶ M │ ───▶ │ did `author`        │ ─▶ Verified
 (no σ)      └──────────────────────────────────────┘      │ authorize M?        │
                                                           └─────────────────────┘
                                                             directly, or by batch
```

The statement extends the message of §3.4 with the author ID:

```text
M(D, author, seq_id, H) = BLAKE3_KEYED(K_SIGN(D), R_n || seq_id || BE1(H) || author)
```

This is 81 octets, so it is the one hash that needs two BLAKE3 compressions instead of one. It is computed once per signature.

### Why the core does not name a scheme

Cryptographic agility means that a _protocol_ carries an algorithm identifier and lets its peers choose. That invites downgrade attacks, and it keeps weak algorithms alive.

Twin Peaks is a building block, not a protocol. It requires "a signature scheme" in the same way that it requires "a digest". An embedding protocol picks exactly one scheme, and changes it only by releasing a new version of itself. The Twin Peaks format has no field in which to express a choice.

### What the scheme must provide

- It MUST be unforgeable under chosen-message attack (EUF-CMA) for 32-octet messages.
- Verification MUST be a deterministic function of the key, message and signature, so that all peers agree on what is valid.
- A key MUST be used with one scheme only, and MUST NOT sign other data that could be mistaken for a statement.

Strong unforgeability is not required: a second valid signature on the same statement authorizes nothing new. Embeddings therefore MUST NOT use signature bytes as an identifier.

### Author IDs

`author` becomes a 32-octet ID that the core does not interpret. A profile defines how to compute it from the public key. There are two reasons for this:

- **Size.** An ML-DSA-65 key is 1,952 octets, and every proof carries the author.
- **Binding.** Ed25519 and ML-DSA hash the public key while signing, so a signature cannot be claimed for another key. Not every scheme does this. With the ID inside `M`, it no longer matters which scheme is used.

The cost is that a verifier must get the public key from somewhere else, once per author. It MUST check that the key matches the ID.

### Making the check hard to forget

A core that returns success without checking a signature is easy to misuse, so the types must prevent that:

```rust
/// A well-formed proof. Nobody has checked who authorized it.
pub struct Unauthenticated<'a, R> { /* private */ }

pub trait Authorizer {
    type Error;

    /// Check that `author` authorized `statement`.
    fn authorize(&self, author: &AuthorId, statement: &Statement) -> Result<(), Self::Error>;
}

impl<'a, R> Unauthenticated<'a, R> {
    /// The only way to obtain a `Verified`.
    pub fn authenticate<A: Authorizer>(self, authorizer: &A) -> Result<Verified<'a, R>, A::Error>;
}
```

`Unauthenticated` exposes the author ID and the statement, but not the revealed entries. Trackers keep accepting only `Verified`.

The writer still checks each new signature before it updates its state, so `complete_step` takes an `Authorizer` too.

### Signatures travel next to proofs

`PeakProof` loses its `signature` field. Slicing, redaction and reunification never look at the signature, so they no longer need to copy it. Several proofs that share an authorization can also carry it once.

An embedding that pairs a proof with the wrong signature gets a verification failure, not a wrong acceptance.

## Recommended profile: ML-DSA-65

| Item | Value |
| --- | --- |
| Scheme | ML-DSA-65 (FIPS 204), pure mode |
| Context string | `twinpeaks-v2` |
| Message | the 32-octet statement |
| Author ID | `BLAKE3::derive_key("twinpeaks-v2 author ML-DSA-65", public_key)` |

- **Why not ML-DSA-44?** It is 27% smaller, and it already matches the strength of our 256-bit hashes. We prefer ML-DSA-65 as a margin against better attacks on lattices. With batching, the difference is about 900 octets per batch.
- **Why not SLH-DSA?** Its security rests only on hash functions, which makes it the conservative choice. But the smallest signature is 7,856 octets, and that variant is slow to sign, while Twin Peaks signs on every step. It suits a protocol that signs rarely.
- **Why not CNSA 2.0?** That suite requires ML-DSA-87 and SHA-384 or SHA-512, so it rules out BLAKE3 as well. It would be a different design.
- **Hybrids.** A protocol that wants a classical signature next to ML-DSA can define "both must verify" as its one scheme. The core does not change.

The profile lives in its own crate, so that the core depends on no signature library.

## Batching

### A batch is a sequence of statements

To cover many sequences with one signature, the author builds a Twin Peaks sequence whose leaf digests are statements:

```text
                     σ
                     │ signs
              batch statement
                     │
              ┌── batch tree ──┐
              M₀     M₁     M₂      leaves are statements
              │      │      │
             seq 0  seq 1  seq 2    ordinary sequences
```

It has its own `K_root` and `seq_id`, and it follows the ordinary rules for salts, pads, slicing and redaction. It differs in one way: its statement is computed under a separate key, so a batch can never be mistaken for a sequence of commits.

```text
K_SIGN_BATCH(D) = BLAKE3::derive_key("twinpeaks-v2 batch root", app_domain)
```

An ordinary Merkle tree over the statements would also work, but it would need new answers for hiding the neighbouring leaves and for hiding how many there are. The Twin Peaks tree already has those answers.

### Checking a batched proof

A sequence's statement `M` is authorized by a batch if:

1. the batch proof is well formed under the batch key of the same domain `D`, and names the same `author`;
2. `M` is one of the batch proof's revealed entries; and
3. the author's signature on the batch statement is valid.

Batches do not nest: step 3 requires a signature, not another batch.

### Size

- **Everything together.** A bundle that contains every sequence of a batch needs one signature, at most `16 · popcount(m)` octets of seeds and one pad, for `m` sequences. The verifier recomputes the statements, so they are not sent.
- **One sequence alone.** Its proof needs the signature, one seed and `H` hashes, where `H` is the height of the batch tree. For 200 sequences that is 272 octets on top of the signature and header fields.

### Rules for the author

- The author MUST check the existing authorization of a statement before adding it to a batch. This is rule S1 (§3.1) applied to statements. Without it, a peer could get its own content signed by offering it for batching.
- A batch SHOULD contain the latest statement of each sequence. The older signatures can be dropped once the batch has been verified.
- When forking, all openings SHOULD come from the same batch tree. Openings from different trees of one batch sequence can be compared, which can reveal how many statements each tree held.

### What batching costs

- **It needs the signing key.** Anyone can slice and compact, but only the author can batch. Nobody else can merge two batches into one.
- **Concurrent batches are harmless but redundant.** If two devices batch at the same time, both results are valid.
- **It can reveal other sequences.** A redacted opening shows that the batch has a certain height, and the position of the opened leaf. It hides the other statements and the exact count.

### What still has to be proved

- **Unforgeability.** If the signature scheme is unforgeable and the hashes are collision resistant, then a batch authorizes only statements that the author put in it. This should follow from applying the existing soundness theorem to the batch tree.
- **Cross-fork secrecy.** The existing theorem does not cover batches directly. It treats leaf digests on the kept branch as the same in both worlds. The statement of a sequence that straddles the fork depends on the hidden branch, so it differs. A nested version of the theorem is needed.

## Signing once per flush

A step can already cover several digests with one signature, but all except the last must be _adopted_, and S1 lets a writer adopt only digests that are already authenticated. A writer therefore cannot collect ten of its own new commits and sign them together.

The change is to let a writer append several of its own unsigned commits in one step, and to sign when it sends rather than when it commits. Two rules need care:

- **Admission.** §7.1 tells a tracker to reject adopted digests that are not yet authenticated. For a contiguous step this check can come after the root check, because a matching signed root authenticates every new leaf.
- **Fallback.** §7.2 yields a proof for the last digest only. A receiver that has missed a step would be left with unauthenticated commits. The step must instead carry a proof that reveals every new commit.

This is independent of the signature scheme, and can be a separate change.

## Hash strength against quantum attacks

Grover's algorithm searches `2^k` candidates in about `2^(k/2)` sequential steps.

| Value | Size | Attack | Verdict |
| --- | ---: | --- | --- |
| Node, leaf and statement hashes | 256 bits | collision | keep |
| Seeds, salts and pads | 128 bits | Grover, about `2^64` sequential steps | keep |
| `K_root`, through `seq_id` | 128 bits | Grover against many targets at once | **fix** |

A `2^64` search is comparable to breaking AES-128, which is NIST's category 1. It must run mostly in sequence, because Grover gains little from parallel hardware.

### `seq_id` must not be a hash of `K_root`

Seeds, salts and leaf hashes all bind `seq_id`, so a guess can be checked against only one sequence. There is one exception:

```text
seq_id = BLAKE3_KEYED(K_SEQ, K_root)[0..16]
```

`seq_id` is public, and nothing else goes into this hash. An attacker who collects `S` sequence IDs can check one guess for `K_root` against all of them. Finding _some_ `K_root` then takes about `2^128 / S` classical steps, or about `2^64 / √S` quantum steps. For a billion sequences that is about `2^98` and `2^49`. A recovered `K_root` exposes every salt of its sequence.

§9.3 currently says that collecting proofs from many sequences does not help an attacker. That is true of seeds and salts, but not of `K_root`.

The fix is to choose `seq_id` at random, independently of `K_root`, and to bind it into the pad, which is the only other hash of `K_root` that lacks it:

```text
seq_id = 16 uniformly random octets
pad_n  = BLAKE3_KEYED(K_PAD, K_root || seq_id || BE8(n))[0..16]
```

`K_SEQ` is no longer needed. A writer still draws both values fresh, and never persists `K_root`.

### The random-oracle bound

The cross-fork secrecy bound counts classical queries. A quantum adversary can query the hash in superposition, so the bound must be redone in the quantum random-oracle model, and it will be weaker. The symbolic Lean proof is not affected.

## Alternatives considered

- **One log per author.** A single tree for all of an author's commits needs only one signature. But two writers cannot append at the same time without a lock, and in our measurements proofs for older commits were 35–75% larger. Batching gets most of the saving and keeps writers independent.
- **Certified session keys.** The long-term key signs a short-lived key for each session. This does not help: every session then stores a key _and_ a signature.
- **Aggregate signatures.** We know of no standardized way to aggregate ML-DSA signatures. Proof systems that could do it are large and complex.
- **Persisting `K_root`**, to get fewer and longer sequences. §6.4 forbids this, because a restored backup would reuse salts.

## Effect on the existing proofs

- **Lean.** The key and signature types are already abstract, so an author ID and an authorization fit in their place. The signing hash gains an argument, the sequence ID becomes a free value instead of a hash, and the pad binds it.
- **Verus.** The Ed25519 contracts leave the trusted base. `verify_proof` is proved to return the right statement, and `Verified` means that the `Authorizer` accepted it. Each `Authorizer` becomes something its own author has to justify.
- **Test vectors.** All of them change.

## Order of work

1. Update `spec.md`: statements, author IDs, random `seq_id`, and `v2` context strings throughout.
2. Update the Lean model, then the Rust core and its Verus proofs.
3. Add the ML-DSA-65 profile crate and new test vectors.
4. Add batching: spec, Lean unforgeability proof, Rust.
5. After the cross-fork secrecy work is merged, extend it to batches.
6. Separately, allow signing once per flush.

## Open questions

- **How do verifiers get public keys?** The core leaves this to the embedding. The profile could recommend sending a key once per connection or bundle.
- **Should the core keep an Ed25519 profile** for existing users? This note assumes that there are none, and drops it.
- **Which ML-DSA library?** RustCrypto's `ml-dsa` is `no_std`, but its README says that it has never been independently audited.
