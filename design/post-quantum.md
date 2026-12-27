# Post-quantum Twin Peaks

_Status: proposal. [`spec.md`](spec.md) already describes the version 2 hashes, author IDs, random sequence IDs and 256-bit seeds. The type changes, the ML-DSA-65 profile, batching and signing once per flush are not implemented._

Twin Peaks was designed around Ed25519, which a large quantum computer would break. The post-quantum replacements have signatures 40 to 120 times larger. This note says what has to change.

## Summary

1. **The core stops checking signatures.** It checks a proof and outputs a 32-octet _statement_. A layer above checks that the author authorized that statement.
2. **There is no algorithm field.** Each protocol that embeds Twin Peaks fixes one signature scheme. We define one recommended profile, ML-DSA-65.
3. **Proofs name the author by a 32-octet ID**, not by a public key, and the statement binds that ID.
4. **One signature can cover many sequences.** A batch is itself a Twin Peaks sequence whose leaves are statements.
5. **`seq_id` becomes random** instead of being derived from `K_root`.
6. **Seeds, salts and pads grow to 256 bits.** The hash function stays BLAKE3.

Items 1, 2, 3, 5 and 6 change the format, so they belong in one version bump. Item 4 can follow separately.

## Does the design survive large signatures?

Yes. The purpose of Twin Peaks is to replace many signatures with few, so it saves more as signatures grow. What changes is where the remaining cost sits.

This is the cost of 10,000 commits written in sessions of 50. It counts signatures, seeds and pads, and leaves out digests and header fields.

| Scheme | Public key | Signature | One signature per commit | One per sequence (today) | One per batch |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ed25519 | 32 B | 64 B | 640 KB | 38.4 KB | 25.8 KB |
| ML-DSA-44 | 1,312 B | 2,420 B | 24.2 MB | 510 KB | 28.1 KB |
| ML-DSA-65 | 1,952 B | 3,309 B | 33.1 MB | 687 KB | 29.0 KB |
| ML-DSA-87 | 2,592 B | 4,627 B | 46.3 MB | 951 KB | 30.4 KB |
| SLH-DSA-128s | 32 B | 7,856 B | 78.6 MB | 1.60 MB | 33.6 KB |

"One signature per commit" counts signatures only. The other columns include 128 octets per sequence (three seeds and a pad), and the last also includes 128 octets for the batch.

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

This is 81 octets, so it needs two BLAKE3 compressions. It is computed once per signature.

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

### Origins

A proof has to say whose sequence it comes from. We call that pair its _origin_:

```rust
pub struct Origin { pub author: AuthorId, pub seq_id: SequenceId }

pub struct PeakProof<R = Digest, I = Origin> { origin: I, entries: Vec<R>, /* … */ }

pub trait OriginResolver<I> {
    fn resolve(&self, reference: &I) -> Option<Origin>;
}
```

`I` works for origins as `R` already does for entries: it is whatever reference the embedding finds convenient, and a resolver turns it into the exact octets. The hashes and the statement use only the resolved octets, so every peer computes the same values whatever its `I` is.

Two references could resolve to the same origin, or a table could change. Results therefore report the resolved `Origin`, and comparisons use it, never the reference.

#### In Automerge

Automerge already refers to actors and authors by index, so it can use a small index for `I`. It should be an index into a table of _sequences_, not Automerge's actor index:

- **An actor is not a sequence.** An actor can continue after a restart, but a sequence cannot, because `K_root` is never persisted. Rotation (§6.3) also starts a new sequence for the same actor. So one actor can own many sequences.
- **Actor indexes move.** The actor table is sorted, so adding an actor renumbers the ones after it. A sequence table can be append-only, and then its indexes never change.
- **Actor IDs have no fixed length.** A `SequenceId` is always 16 octets, so every hash that binds it has a fixed layout.

Each entry of the sequence table holds a `seq_id` and an author. Automerge already collects all unsigned local changes into one set of signing requests, which is a natural place to [sign once per flush](#signing-once-per-flush).

One thing in Automerge would have to change: each signature carries a scheme tag.

### The scheme is a type parameter

An embedding describes its one scheme by implementing a trait:

```rust
pub trait Scheme {
    type VerifyingKey;
    type Signature;

    fn author_id(key: &Self::VerifyingKey) -> AuthorId;
    fn verify(key: &Self::VerifyingKey, statement: &Statement, sig: &Self::Signature) -> bool;
}
```

The parameter appears only on types that have something to do with signatures:

| Type | Has `S: Scheme` | Reason |
| --- | :---: | --- |
| `PeakProof<R, I>`, `Unauthenticated<R, I>` | no | They mean the same thing whoever signed |
| `Verified<R, I, S>`, `VerifiedBatch<S>` | yes | They record the scheme that was checked |
| `Writer<S>`, `Tracker<S>` | yes | A tracker cannot accept a proof that was checked under another scheme |
| `Origin`, `Statement` | no | They are hashed or signed, so every peer must agree on their octets |

This is not agility. The scheme is fixed when the program is compiled, and never appears on the wire. An embedding writes `type Tracker = twinpeaks::Tracker<MlDsa65>` once.

Signing is not part of the trait. A writer already prepares a step, hands out the statement, and completes the step with the signature, so the key can live in an HSM or behind an asynchronous API.

### Making the check hard to forget

A core that returns success without checking a signature is easy to misuse, so the types must prevent that:

```rust
/// A well-formed proof. Nobody has checked who signed it.
pub struct Unauthenticated<R, I> { /* private */ }

impl<R, I> Unauthenticated<R, I> {
    /// Check a signature made directly on this proof's statement.
    pub fn authenticate<S: Scheme>(
        self,
        key: &S::VerifyingKey,
        sig: S::Signature,
    ) -> Result<Verified<R, I, S>, AuthError>;

    /// Look this proof's statement up in a batch that has already been verified.
    pub fn authenticate_in<S: Scheme>(
        self,
        batch: &Arc<VerifiedBatch<S>>,
    ) -> Result<Verified<R, I, S>, AuthError>;
}
```

- These two methods are the only ways to obtain a `Verified`, and `Writer` and `Tracker` accept nothing else.
- `Unauthenticated` exposes the resolved origin and the statement, but not the revealed entries. Subduction's `Signed<T>` withholds its payload in the same way.
- `authenticate` checks that `author_id(key)` equals the proof's author, so a scheme's implementer cannot forget to.
- A batch is verified once, however many proofs use it. `authenticate_in` does no signature check.

### Verified proofs keep their signature

`PeakProof` loses its `signature` field. Slicing, redaction and reunification never look at the signature, so they no longer need to copy it.

A peer still has to store the signature and pass it on, so `Verified` owns the proof together with the evidence for it:

```rust
pub enum Evidence<S: Scheme> {
    Direct(S::Signature),
    Batched(Arc<VerifiedBatch<S>>),
}
```

Proofs from one batch share one copy. This follows Keyhive's `Verified<T>` and Subduction's `VerifiedSignature<T>`, which both keep the signed original. Today's `Verified<'a, R>` borrows the proof instead.

An embedding that pairs a proof with the wrong signature gets a verification failure, not a wrong acceptance.

ML-DSA signing is randomized by default, so one statement can have many valid signatures. Two proofs are "the same" when their statements and contents are equal, and equality MUST NOT depend on the signature.

## Recommended profile: ML-DSA-65

| Item | Value |
| --- | --- |
| Scheme | ML-DSA-65 (FIPS 204), pure mode |
| Context string | `twinpeaks-v2` |
| Message | the 32-octet statement |
| Author ID | `BLAKE3::derive_key("twinpeaks-v2 author ML-DSA-65", public_key)` |

- **Why not ML-DSA-44?** It is 27% smaller, and it already matches the strength of our 256-bit hashes. We prefer ML-DSA-65 as a margin against better attacks on lattices. With batching, the difference is about 900 octets per batch.
- **Why not SLH-DSA?** See [below](#slh-dsa).
- **Why not CNSA 2.0?** That suite requires ML-DSA-87 and SHA-384 or SHA-512, so it rules out BLAKE3 as well. It would be a different design.
- **Hybrids.** A protocol that wants a classical signature next to ML-DSA can define "both must verify" as its one scheme. The core does not change.

The profile lives in its own crate, so that the core depends on no signature library.

### SLH-DSA

Twin Peaks is itself built from hashes, which makes SLH-DSA a natural candidate.

In its favour:

- **Fewer assumptions.** Twin Peaks already fails if its hash function does. SLH-DSA also relies only on hash functions, so nothing would depend on lattices.
- **Small public keys.** An SLH-DSA-128 public key is 32 octets, so it can serve as the author ID directly, and no separate key distribution is needed.
- **Batching hides its size.** In the table above, the total with batching is 33.6 KB, against 29.0 KB for ML-DSA-65.

Against it:

- **Signing is slow.** Twin Peaks spends tens of hashes on a step. One SLH-DSA signature takes roughly a hundred thousand to two million, depending on the variant, so the hashing that we already do pays for none of it.
- **Live edits are large.** Until it is compacted, each step carries a signature of 7,856 octets (`128s`) or 17,088 octets (`128f`, which signs faster). ML-DSA-65 needs 3,309.
- **The hash function differs.** The standard uses SHA-2 or SHAKE, not BLAKE3. The two share a kind of assumption, but no code.

So it becomes attractive only with both [batching](#batching) and [signing once per flush](#signing-once-per-flush), when signatures are rare. Because the scheme is a parameter, a protocol can make that choice without a change to Twin Peaks.

NIST's draft SP 800-230 (April 2026) adds variants with smaller signatures, limited to `2^24` signatures per key. It is not final, and the draft does not intend them for general use.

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

Batches do not nest: step 3 requires a signature, not another batch. Steps 1 and 3 are the same for every sequence in the batch, so a verifier does them once and keeps the result as a `VerifiedBatch`.

### Size

- **Everything together.** A bundle that contains every sequence of a batch needs one signature, at most `32 · popcount(m)` octets of seeds and one pad, for `m` sequences. The verifier recomputes the statements, so they are not sent.
- **One sequence alone.** Its proof needs the signature, one seed and `H` hashes, where `H` is the height of the batch tree. For 200 sequences that is 288 octets on top of the signature and header fields.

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

With 256-bit seeds, Twin Peaks targets 128-bit security against quantum attackers, assuming BLAKE3 behaves as an ideal hash. Signatures use ML-DSA-65 (NIST level 3).

Grover's algorithm finds a `k`-bit secret in about `2^(k/2)` steps. The steps must run mostly in sequence: `M` machines give a speedup of only `√M`.

| Value | Size | What an attacker must do | Classical | Quantum |
| --- | ---: | --- | ---: | ---: |
| `K_root`, seeds, salts and pads | 256 bits | guess the secret | `2^256` | `2^128` |
| The same, before this change | 128 bits | guess the secret | `2^128` | `2^64` |
| Node, leaf and statement hashes | 256 bits | find a second preimage | `2^256` | `2^128` |
| Node, leaf and statement hashes | 256 bits | find a collision | `2^128` | about `2^128` in practice |

- **Why the seeds grow.** They were the one place where a quantum attacker did clearly better than `2^128`. They protect redacted commits, and an attacker can store a proof today and attack it later. The cost is 16 more octets for each seed and pad, and a second compression for each leaf hash.
- **Collisions.** Quantum algorithms that find a collision in fewer steps exist on paper, but they need very large memories. Once the hardware is counted, none is known to beat the classical attack. A collision also helps only an author who wants to show two histories, which §9.2 already puts out of scope. An outsider who wants to forge a proof needs a second preimage.

### Why BLAKE3 stays

For 256-bit outputs, BLAKE3 and cSHAKE256 have the same generic strength in every row above. BLAKE3 is much faster in software. Keccak has a larger margin (24 rounds against 7) and is a NIST standard, but we know of no attack that makes this matter here.

A longer BLAKE3 output would add nothing: its authors state that outputs beyond 256 bits give no additional security.

### `seq_id` must not be a hash of `K_root`

Seeds, salts and leaf hashes all bind `seq_id`, so a guess can be checked against only one sequence. Version 1 had an exception:

```text
seq_id = BLAKE3_KEYED(K_SEQ, K_root)[0..16]
```

`seq_id` is public, and nothing else goes into this hash. An attacker who collects `S` sequence IDs can check one guess for `K_root` against all of them. With a 128-bit `K_root`, finding _some_ `K_root` takes about `2^128 / S` classical steps, or about `2^64 / √S` quantum steps. For a billion sequences that is about `2^98` and `2^49`. A 256-bit `K_root` puts both out of reach, but the loss is easy to avoid altogether. A recovered `K_root` exposes every salt of its sequence.

The fix is to choose `seq_id` at random, independently of `K_root`, and to bind it into the pad and the padding hashes, which also lacked it:

```text
seq_id = 16 uniformly random octets
pad_n  = BLAKE3_KEYED(K_PAD, K_root || seq_id || BE8(n))
U(pad_n, h, p) = BLAKE3_KEYED(K_UNWRITTEN, pad_n || seq_id || BE1(h) || BE8(p))
```

`K_SEQ` is no longer needed. A writer still draws both values fresh, and never persists `K_root`.

### The random-oracle bound

The cross-fork secrecy bound counts classical queries. A quantum adversary can query the hash in superposition, so the bound must be redone in the quantum random-oracle model, and it will be weaker. The symbolic Lean proof is not affected.

## Alternatives considered

- **The signature as a parameter of `PeakProof`.** It would keep each proof and its signature in one value, but every proof in a batch would need its own copy or reference, and slicing would have to pass it through.
- **Actor IDs as sequence IDs.** They look alike, because Automerge's default actor ID is also 16 random octets. But an actor can own several sequences, and two sequences must never share an ID.
- **One log per author.** A single tree for all of an author's commits needs only one signature. But two writers cannot append at the same time without a lock, and in our measurements proofs for older commits were 35–75% larger. Batching gets most of the saving and keeps writers independent.
- **Certified session keys.** The long-term key signs a short-lived key for each session. This does not help: every session then stores a key _and_ a signature.
- **Aggregate signatures.** We know of no standardized way to aggregate ML-DSA signatures. Proof systems that could do it are large and complex.
- **Persisting `K_root`**, to get fewer and longer sequences. §6.4 forbids this, because a restored backup would reuse salts.

## Effect on the existing proofs

- **Lean.** The key and signature types are already abstract, so an author ID and an authorization fit in their place. The signing hash gains an argument, the sequence ID becomes a free value instead of a hash, and the pad binds it.
- **Verus.** The Ed25519 contracts leave the trusted base. `verify_proof` is proved to return the right statement, and `Verified` means that `S::verify` accepted it, directly or through a batch. Each `Scheme` becomes something its own author has to justify.
- **Test vectors.** All of them change.

## Order of work

1. Update `spec.md`: statements, author IDs, random `seq_id`, and `v2` context strings throughout.
2. Update the Lean model, then the Rust core and its Verus proofs. Since every BLAKE3 context string changes anyway, consider Keyhive's convention: a fixed path with a version and date, and a compile-time check that no two are the same.
3. Add the ML-DSA-65 profile crate and new test vectors.
4. Add batching: spec, Lean unforgeability proof, Rust.
5. After the cross-fork secrecy work is merged, extend it to batches.
6. Separately, allow signing once per flush.

## Open questions

- **How do verifiers get public keys?** The core leaves this to the embedding. The profile could recommend sending a key once per connection or bundle.
- **Should the core keep an Ed25519 profile** for existing users? This note assumes that there are none, and drops it.
- **Which ML-DSA library?** RustCrypto's `ml-dsa` is `no_std`, but its README says that it has never been independently audited.
