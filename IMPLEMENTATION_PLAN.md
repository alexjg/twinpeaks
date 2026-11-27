# Twin Peaks: Extraction, Formal Verification, and Stockfoil Integration Plan

This document captures the architecture, specification refinements, formal
verification strategy (Lean 4 + Verus), and phased implementation plan for:

1. Extracting and renaming *Dyadic Mountain Signatures* (currently in
   `stockfoil/stockfoil/design/dyadic-mountain-signatures.md` and
   `stockfoil/lean/`) into the standalone **`twinpeaks`** crate, and
2. Integrating `twinpeaks`—including Verus proofs and cryptographic history
   forking/redaction—into **`stockfoil`**.

---

## 1. Confirmed Design Decisions

1. **Terminology ("Twin Peaks"):**
   The scheme is named **Twin Peaks**—reflecting both the MMR merge rule
   (combining equal-height twin peaks) and the construction (twin parallel
   Merkle digest and GGM blinding-salt trees). Core types use peak terminology:
   `Peak`, `peaks(n)`, `PeakProof<R>`, `PeakState`, `Writer`, and
   `SequenceTracker`.
2. **Domain separation & replay protection:**
   BLAKE3 `derive_key` context strings use `"twinpeaks-v1 ..."` (`leaf`,
   `node`, `peak`, `seq`, `ggm-left`, `ggm-right`). Peak signing keys bind an
   application namespace via
   `K_SIGN = blake3::derive_key("twinpeaks-v1 peak", app_domain)`:
   - `twinpeaks` defaults to `Domain::DEFAULT` (`app_domain = b""`).
   - `stockfoil` uses `Domain::from_context(b"stockfoil-v1")` (a precomputed
     32-octet constant), preventing cross-protocol signature replay when an
     Ed25519 key is shared across applications while keeping every peak signing
     preimage at 57 octets (a single 64-byte BLAKE3 compression block).
3. **Stockfoil wire format (in-place update):**
   Stockfoil is pre-release (`0.1.0`) with no production deployments, so Twin
   Peaks replaces the legacy transitive-signature header format in-place on wire
   version `01` with no backwards-compatibility shim.
4. **Repository boundaries for specs and proofs:**
   - The standalone protocol specification moves to `twinpeaks/design/spec.md`.
   - The zero-dependency Lean 4 model moves from `stockfoil/lean/` to
     `twinpeaks/lean/` (under namespace `TwinPeaks`).
   - Stockfoil-specific wire column encodings, DAG invariants, and host rules
     live in `stockfoil/stockfoil/design/spec.md` and
     `stockfoil/stockfoil/design/architecture.md`.
5. **History forking & redaction in scope:**
   `fork(heads)` (implementing §8.3 redaction slicing and straddling-fragment
   decomposition) will be implemented and verified across `History`, `Ledger`,
   `Document`, and `Replica` as part of this integration.

---

## 2. Specification Refinements & Subtle Invariants to Enforce

Reviewing the draft specification and Lean 4 proofs against Stockfoil's
architecture surfaced five critical invariants that the implementation and
proofs must enforce:

### 2.1 Run-interval slicing in $O(|entries| + |hashes| + h)$ (avoiding $O(2^h)$ DoS)
A valid `PeakProof` can have `m_height = 62` with `run_lengths = [2^62 - 1, 1]`,
62 hidden sibling hashes, and 1 revealed entry (~2.1 KiB on the wire, verifying
in 62 hashes and $< 4\text{ KiB}$ of stack). The prototype `sliceProof` in Lean
constructed a per-leaf boolean mask of size `2 ^ mHeight`, which would OOM/hang
if ever translated to Rust or invoked on high-height sparse proofs.

- **Requirement:** `slice_proof` MUST iterate over **run intervals and
  `entries`**, never over `[m_start, m_start + 2^m_height)` leaf-by-leaf:
  - Existing *hidden* runs `[pos, pos + c)` remain hidden in $O(1)$ per cover
    block without inspecting individual leaf indices.
  - Existing *revealed* runs `[pos, pos + c)` consume exactly `c` elements from
    `entries`, so scanning them is bounded by `entries.len()`.
  - Adjacent hidden sub-runs (from old hidden runs and newly excised revealed
    leaves) coalesce by summing their `u64` lengths.
  - Total time and working memory for `slice_proof` are strictly
    $O(\text{entries.len()} + \text{hashes.len()} + \text{m\_height})$.

### 2.2 Separating `SequenceTracker` peak collapse from uncompacted `LooseCommit` inventory
In Stockfoil, `Fragment`s only form at commits whose `CommitHash` has at least
one leading zero byte (`depth(h) >= 1`, ~1 in 256 commits). Until then,
uncompacted tail commits are exported to syncing peers as individual `Kind = 00`
(`N = 1`) standalone items.

If `History` discarded standalone loose proofs $\sigma_0 \dots \sigma_6$ the
moment $\sigma_7$ (`Peak { height: 3, start: 0 }`) arrived—before a fragment
bundled $c_0 \dots c_7$ together—exporting $c_0 \dots c_6$ as standalone `N = 1`
items would require emitting non-loose 1-leaf slices of $\sigma_7$. That would
inflate loose items, multiply Ed25519 verifications, and force receiving peers
into §7.2 fallback (`wide_seeds = false`) on every commit, breaking sequence
advancement and preventing later `wide_seeds` peak reunification.

- **Requirement:**
  - `SequenceTracker` immediately collapses its internal peak stack (`<= 64`
    `PeakState`s, `< 8 KiB`) on every step so collapsed peaks are ready for
    fragment assembly.
  - `History::inventory` retains each uncompacted standalone commit's original
    canonical loose proof (`80 + 32 * ctz(k + 1)` octets, mean 112 octets)
    **until a `Fragment` supersedes it**, at which point the fragment emits the
    collapsed `PeakProof`s and retires all covered standalone certificates at
    once.

### 2.3 Cross-fragment adoption vs. keyless peak reunification (§6.5 & §8.2)
By `s2_fragment_own_leaves_convex`, a writer's **own** leaves in a canonical
fragment $F_2 = \mathrm{Anc}(h_2) \setminus \mathrm{Anc}(\mathrm{Bnd})$ are
contiguous. However, if writer $A$ in $F_2$ **adopts** a commit $b_0$ that was
already sealed inside an earlier fragment $F_1$ (under another writer's
sequence $seq_B$), then $b_0 \notin F_2$, so $F_2$'s proof for $seq_A$ hides
$b_0$'s leaf index `i` (carrying `H(0, i)` and no `AdoptionRecord`). A third
party who synced only $F_1$ and $F_2$ and later compacts $F_1 \cup F_2$ has
$b_0$ in $F_1 \cup F_2$, but neither fragment revealed that $b_0$ sat at leaf
index `i` of $seq_A$.

- **Requirements:**
  1. **Normative §8.2 Step 1 rule:** Reunite peak `(H_m, P_m)` into an 80-octet
     full-peak proof iff `wide_seeds == true` **and every leaf index in
     `[P_m, E(H_m, P_m)]` has a known digest in `F`** (revealed by one of the
     constituent proofs or recorded in local `SequenceTracker`). Otherwise keep
     the sliced proof under Step 2.
  2. **Tiered adoption policy (§6.5):** Only adopt uncompacted (or
     shallow-mountain) commits rather than commits already compacted into
     fragments, avoiding interior holes across fragment boundaries.

### 2.4 Exact `u64` arithmetic bounds & spine-cache indexing
- **Leaf bounds:** Every valid peak `(h, p)` satisfies `h < 64`, `2^h | p`, and
  `p + 2^h < 2^64` (in `u64`: `p.checked_add(1u64 << h).is_some()`). Leaf
  indices satisfy `i < 2^64 - 1` (`i <= u64::MAX - 1`), and sequence leaf counts
  satisfy `n <= u64::MAX` (`n.checked_add(m + 1).is_some()` before appending
  `m` adopted leaves plus 1 own leaf).
- **Ancestor-spine cache (§5 Step 5):** When `wide_seeds == true` and a proof
  has multiple revealed blocks, caching derived GGM seeds by height alone would
  return stale seeds from an earlier left subtree. The spine cache MUST store
  `(pos_at_height: [u64; 64], seed_at_height: [Seed; 64], valid_mask: u64)` and
  match both height `c` and aligned block start `child_p`.
- **Memory zeroization (§6.4 & §8.1 Step 4):** Wrap `RootSeed`, `Writer`
  frontier seeds, and temporary slicing seeds in `zeroize` (`Zeroize` /
  `ZeroizeOnDrop`) so secret and excised seeds are wiped on drop.

---

## 3. `twinpeaks` Crate Architecture

`twinpeaks` is a standalone, `no_std + alloc`-compatible crate with zero
knowledge of commit graphs, Sedimentree strata, or Stockfoil wire columns.

### 3.1 Module layout
```text
twinpeaks/
├── Cargo.toml
├── IMPLEMENTATION_PLAN.md
├── design/
│   └── spec.md                 # Standalone Twin Peaks specification
├── lean/
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── TwinPeaks.lean
│   └── TwinPeaks/
│       ├── Blocks.lean         # Peak/Block geometry, cover, peaks, splitting/maximality
│       ├── GGM.lean            # GGM tree, deriveSubseed, salt streaming, redaction secrecy
│       ├── Merkle.lean         # DyadicTree, pushAndMerge <=64 bound, tracked slicing nodes
│       ├── Proof.lean          # PeakProof, Domain, verifyProof, soundness, reunitePeak
│       ├── Slicing.lean        # Run-interval sliceProof, seed-cover totality, completeness
│       ├── Protocol.lean       # ValidSequence (S1-S3), Writer frontier, SequenceTracker
│       └── Examples.lean       # Worked two-tab adoption, collapse, forks & test-vector dump
├── src/
│   ├── lib.rs
│   ├── domain.rs               # Domain([u8; 32]), precomputed K_LEAF..K_GGM_R constants
│   ├── types.rs                # Digest, PublicKey, Signature, SequenceId, Seed, RootSeed
│   ├── block.rs                # Peak { height, start }, CoverIter, peaks(n)
│   ├── ggm.rs                  # derive_subseed, SpineCache, BlockSaltCursor (<=63 frames)
│   ├── merkle.rs               # MerkleStack (<=64 frames), TrackedMerkleStack
│   ├── proof.rs                # PeakProof<R>, AdoptionRecord, AdoptedRun, canonical forms
│   ├── verify.rs               # Stateless ProofVerifier cursor (<4 KiB stack) & verify_proof
│   ├── slice.rs                # O(|entries|+|hashes|+h) run-interval slice_proof + zeroize
│   ├── compact.rs              # reunite_peak & greedy peak-cover selection
│   ├── writer.rs               # Ephemeral Writer (prepare_step / complete_step / step)
│   ├── tracker.rs              # SequenceTracker (admit_step, fallback, advance_from_proof)
│   ├── trusted/                # Minimal Verus TCB (~4 contracts: keyed BLAKE3, Ed25519, zeroize)
│   │   ├── mod.rs
│   │   ├── blake3_boundary.rs
│   │   ├── ed25519_boundary.rs
│   │   └── zeroize_boundary.rs
│   └── verus_proofs/           # Companion #[cfg(verus_keep_ghost)] spec & proof submodules
└── verification/
    ├── main.rs                 # Verus crate harness & exported spec surface
    ├── spec.rs                 # Implementation-independent mathematical specification
    ├── check_trusted.py        # Fail-closed TCB & escape audit
    └── verify.sh               # Runs check_trusted.py + --no-cheating core + full Verus + .vir export
```

### 3.2 Key API surfaces in `twinpeaks`

- **Domain separation (`domain.rs`):**
  ```rust
  #[derive(Clone, Copy, Debug, PartialEq, Eq)]
  pub struct Domain([u8; 32]); // K_SIGN derived via blake3::derive_key("twinpeaks-v1 peak", ctx)

  impl Domain {
      pub const DEFAULT: Self = Self(/* precomputed derive_key("twinpeaks-v1 peak", b"") */);
      pub fn from_context(context: &[u8]) -> Self;
      pub const fn from_raw_key(key: [u8; 32]) -> Self;
  }
  ```
  Fixed internal keys `K_LEAF`, `K_NODE`, `K_SEQ`, `K_GGM_L`, `K_GGM_R` are
  precomputed `[u8; 32]` constants verified against `blake3::derive_key` in unit
  tests.

- **Keyless two-phase `Writer` (`writer.rs`):**
  Because `Writer` needs only its random 16-octet `RootSeed` (never the Ed25519
  secret key) to compute GGM salts and Merkle roots, signing splits cleanly into
  preparation and signature attachment:
  ```rust
  impl Writer {
      pub fn new(domain: Domain, author: PublicKey, root_seed: RootSeed) -> Self;
      pub fn sequence_id(&self) -> SequenceId;
      pub fn len(&self) -> u64;

      /// Compute new peaks and their 32-octet signing messages without mutating `self`
      /// until `complete_step` succeeds. Returns `None` only if `n + adopted.len() + 1 > u64::MAX`.
      pub fn prepare_step(&self, adopted: &[Digest], own: Digest) -> Option<PreparedStep>;

      /// Attach signatures (verified against `self.author`), advance the writer state,
      /// and emit the canonical loose `PeakProof` + optional `AdoptionRecord`.
      pub fn complete_step(
          &mut self,
          prepared: PreparedStep,
          signatures: &[Signature],
      ) -> Result<StepOutput, Error>;

      /// Convenience synchronous step with any `FnMut(&[u8; 32]) -> Signature`.
      pub fn step<F: FnMut(&[u8; 32]) -> Signature>(
          &mut self,
          adopted: &[Digest],
          own: Digest,
          sign: F,
      ) -> Option<StepOutput>;
  }
  ```
  This lets Stockfoil support both 1-call synchronous signing
  (`replica.sign_drafts(&signing_key)`) and external/async hardware or WebCrypto
  signing (`ledger.prepare_sign()` / `ledger.complete_sign(...)`).

- **Budgeted zero-heap `ProofVerifier` (`verify.rs`):**
  `ProofVerifier` holds fixed-capacity stack arrays (`[MerkleFrame; 64]`,
  `[GgmFrame; 64]`, `SpineCache`, `< 4 KiB` total, zero heap allocation). It
  exposes both one-shot `verify_proof(domain, proof, resolve)` and a budgeted
  `step(budget, resolve)` method so Stockfoil's `Admission::next` can enforce
  caller work quanta even on fragments with thousands of members.

---

## 4. Lean 4 Model Migration & Proof Additions (`twinpeaks/lean/`)

Move `stockfoil/lean/` into `twinpeaks/lean/` (renaming `DyadicMountainSignatures`
to `TwinPeaks`) and extend the formalization—keeping **zero `sorry`s and zero
custom axioms**:

1. **Domain-parameterized `hashSign`:** Thread `Domain` into `CryptoOps.hashSign`
   and strengthen `verifyProof_sound` to prove cross-domain non-replay alongside
   height, start, and sequence binding.
2. **Run-interval `sliceProof` & full completeness (`Slicing.lean`):**
   - Replace the `2 ^ mHeight` boolean-mask construction with run-interval
     partitioning over `(firstHidden, runLengths)` and `entries`.
   - Prove `deriveSeedFromCover_always_succeeds`: for any nested slice where
     `wideSeeds = false`, every block in `cover(x_new, c_new)` of a retained
     sub-run lies inside a unique block of the parent revealed run's `cover`
     (by `cover_block_maximal` and `aligned_disjoint_or_subset`).
   - Prove `sliceProof_verifies`: for any verified `PeakProof` and any non-empty
     subset of its revealed indices, `sliceProof` returns `some (sliced, ...)`
     such that `verifyProof ... sliced = true` and `sliced` reveals the exact
     retained `(index, digest)` pairs.
3. **`SequenceTracker` `.advanced` invariant (`Protocol.lean`):**
   Strengthen `StepOutcomeValid` on `.advanced nextState` to prove
   `nextState.stack.map (·.peak) = (peaks (k + 1)).reverse` and that every
   `PeakState` entry holds a valid signature and honest `DyadicTree` root.
4. **Incremental `Writer` frontier equivalence (`Protocol.lean`):**
   Model the `<= 64`-entry incremental writer state (GGM frontier + active peak
   stack) and prove its emitted loose proof and extra peak roots equal
   `buildTree` and pass `verifyProof`.

---

## 5. Verus Verification Strategy (`twinpeaks` + `stockfoil`)

### 5.1 Shared-body architecture & minimal TCB
Both `twinpeaks` and `stockfoil` compile the exact same Rust bodies under Cargo
(`not(verus_keep_ghost)`, zero runtime overhead) and Verus (`verus_keep_ghost`,
with `spec fn` / `proof fn` helpers in `verus_proofs/` child modules).

Instead of wrapping `twinpeaks` as an opaque `#[verifier::external_body]` shim
inside Stockfoil—which would push ~2,000 lines of Merkle, GGM, and slicing code
into Stockfoil's unverified TCB—**`twinpeaks` is verified by Verus directly and
imported into Stockfoil as a verified crate**:

- **`twinpeaks` TCB (`twinpeaks/src/trusted/`, ~4 contracts total):**
  1. `BLAKE3-KEYED-1`: `blake3::keyed_hash(key: &[u8; 32], msg: &[u8]) -> [u8; 32]`
     modeled as `pub uninterp spec fn keyed_digest(key: [u8; 32], msg: Seq<u8>) -> [u8; 32]`.
     *(All §2.2 inputs are $\le 64$ bytes, so streaming `Hasher` is unnecessary,
     and precomputed `[u8; 32]` domain constants avoid any `derive_key` trust
     contract.)*
  2. `ED25519-TYPE-1`, `ED25519-KEY-1`, `ED25519-VERIFY-1`: strict
     `ed25519-dalek` `VerifyingKey::from_bytes` and `verify_strict` (matching
     Stockfoil's existing `ed25519_boundary.rs`).
  3. `ZEROIZE-1`: `zeroize` slice/array wipe (`ensures *final(buf) == [0u8; N]`).
- **Cross-crate Verus build (`verify.sh` & `blake3_args.py`):**
  `twinpeaks/verification/verify.sh` verifies `twinpeaks` (first its pure
  `--no-cheating` core `block`/`ggm`/`merkle`, then the full crate) and emits
  `twinpeaks.vir` + `libtwinpeaks.rlib`. Stockfoil's `verification/verify.sh`
  passes `--import twinpeaks=twinpeaks.vir --extern twinpeaks=libtwinpeaks.rlib`
  to Verus, and `stockfoil/verification/check_trusted.py` audits both crates'
  pinned trust manifests.

### 5.2 What Verus proves in `twinpeaks`
- **Arithmetic & memory bounds (`--no-cheating`):** Overflow-freedom on all
  shifts/adds in `Peak`, `CoverIter`, and `peaks(n)`; `<= 64`-frame bound on
  `MerkleStack::push_and_merge` (`StrictHeightStack`); `<= 63`-frame bound on
  `BlockSaltCursor`; equivalence of `SpineCache` + `BlockSaltCursor` with
  recursive `spec_derive_subseed`; `derive_subseed_trans`.
- **Stateless verification (`verify.rs`):** `ProofVerifier` / `verify_proof`
  accepts iff `spec_verify_proof` holds; plus conditional `proof fn verify_proof_sound`
  (taking hash collision-resistance predicates as explicit `requires` premises,
  with zero global axioms).
- **Writer, Tracker, Slicing & Reunification:**
  - `Writer::prepare_step` / `complete_step` preserves frontier invariants and
    emits proofs satisfying `spec_verify_proof`.
  - `SequenceTracker::admit_step` is total and non-blocking: `.Advanced`
    preserves the `peaks(n)` stack invariant, and `.Fallback` leaves tracker
    state unchanged while `convert_loose_to_fallback` produces a valid
    `wide_seeds == false` proof.
  - `slice_proof` succeeds for any non-empty subset of a valid proof, preserves
    `spec_verify_proof`, forces `wide_seeds == false` when `redact == true`, and
    confines output seeds to blocks disjoint from hidden indices.
  - `reunite_peak` produces a valid 80-octet full-peak proof whenever all
    $2^{H_m}$ digests match a verified `wide_seeds == true` slice.

### 5.3 Updates to Stockfoil's `spec.rs` and `api_contracts.rs`
- `check_trusted.py` allows `twinpeaks::spec` in `SPEC_ALLOWED_CRATE_PREFIXES`
  (pure mathematical spec definitions only; runtime types remain banned from
  `spec.rs`).
- **Chapter 3 (`spec.rs`):** Replace `AbstractSignature` + transitive in-bundle
  parent reachability (`in_bundle_reaches`, `signatures_cover_members`) with
  `AbstractPeakProof` and direct per-member coverage: every member `i` is
  revealed by at least one `spec_verify_proof`-accepted proof whose `author`
  equals `members[i].author`.
- **Chapters 2, 4, 5 (`spec.rs` & `api_contracts.rs`):** Preserve all existing
  top-level graph, queue, causal-ancestry, permission, and cursor-replay
  guarantees (`parent_closed`, `ledger_receive_step`,
  `retained_certificates_replayable`, `fixed_union_agrees`), and add **Chapter 7
  (`fork_history`)**: retained commits equal $\mathrm{Anc}(H_{\text{fork}})$,
  `parent_closed` holds, every retained/decomposed item satisfies
  `bytes_authenticate`, and every straddling proof has `wide_seeds == false`
  with seeds confined to $\mathrm{Anc}(H_{\text{fork}})$.

---

## 6. Stockfoil Integration Design

### 6.1 Wire format (`stockfoil/src/wire/`)
Replace the legacy signature columns at the end of wire v1 `Header`
(`stockfoil/stockfoil/design/spec.md` §4 & §6):

- **Standalone commit (`Kind = 00`, `B = 0`, `N = 1`):**
  - `proof_mode: u8`:
    - `0x00` (*Canonical loose*):
      `seq_id(16) || U64(k) || seed(16) || hashes(ctz(k + 1) * 32) || sig(64) || adoption_flag(1) || [AdoptionRecord]`
      where `AdoptionRecord` encodes `run_count: U32`, tagged `AdoptedRun`s
      (`0x00 = Digests(count, hashes)`, `0x01 = SeqRun { seq_id(16), start: U64, count: U64 }`),
      and `extra_count` `(seed(16), sig(64))` pairs (`extra_count` is determined
      by `(k, m)`).
    - `0x01` (*Sliced standalone*, used after §7.2 fallback or §8.3 fork):
      `seq_id(16) || flags_and_height(1) || U64(m_start) || run_count: U32 || run_lengths: U64[run_count] || seeds || hashes || sig(64)`
      (`entries` is implicit `[0]` since `N = 1`).
- **Fragment (`Kind = 01`, `N >= 1`):**
  - `proof_count: U32` (`P >= 1`, bounded by `Limits::max_signatures`),
  - `seq_id_count: U32` + `seq_id_dict: [u8; 16] * seq_id_count` (strictly
    increasing, deduplicating repeated `seq_id`s across peaks of the same
    sequence),
  - `proof_authors: IntegerColumn(P)` (indices into `Author dictionary`),
  - `proof_seqs: IntegerColumn(P)` (indices into `seq_id_dict`),
  - `flags_and_height: [u8; P]` packing
    `(wide_seeds as u8) << 7 | (first_hidden as u8) << 6 | m_height`
    (`m_height < 64` uses bits `0..=5`; every byte `0x00..=0xff` is valid and
    canonical),
  - `m_starts`: `P` `U64` LEB128 values,
  - `run_counts: IntegerColumn(P)` (each $\ge 1$) followed by `run_lengths`:
    `sum(run_counts)` `U64` LEB128 values (each $\ge 1$),
  - `entries: IntegerColumn(total_revealed)` (member indices `0..N-1`),
  - `seeds: [u8; 16] * total_seeds` (`total_seeds` determined by header),
  - `hashes: [u8; 32] * total_hashes` (`total_hashes` determined by `cover`),
  - `signatures: [u8; 64] * P`.
- **Header DoS invariants:** Because runs alternate and every revealed run has
  length $\ge 1$, every valid proof obeys `run_count <= 2 * entries.len() + 1`,
  `hashes.len() <= 126 * (entries.len() + 1)`, and
  `seeds.len() <= 126 * entries.len()`. Enforcing `total_revealed <= max_entries`
  in `Limits` bounds all variable-length sections and CPU work before body
  decoding begins.

### 6.2 Stateless `Admission` (`stockfoil/src/admission/verify/`)
- Replace signature-row iteration + backward bitset reachability
  (`coverage_bits.rs`, `coverage_index.rs`, `coverage_output.rs`,
  `coverage_run.rs`) with:
  1. Stepping `twinpeaks::ProofVerifier` across each `PeakProof` using the
     configured work quantum (`Next::Continue` when quantum is exhausted),
     resolving each `entry: u32` to `reconstructed_hashes[entry as usize]` and
     requiring `members[entry].author == proof.author`.
  2. Marking `covered[entry] = true` in a `Vec<bool>` of length `members.len()`,
     then checking `covered.iter().all(|&c| c)`.
- `Admission` remains 100% stateless with respect to `History`. Any attached
  `AdoptionRecord` on a loose commit is parsed and carried inside `Verified` for
  `History` publication without affecting `Admission` acceptance.

### 6.3 Local signing & ratcheted `SessionSeed` (`signer.rs`, `ledger/`, `replica.rs`)
- **`SessionSeed`:** `History` stays pure and RNG-free. `Ledger` holds an
  ephemeral 32-octet `SessionSeed` (`ZeroizeOnDrop`, initialized via OS CSPRNG
  in `Ledger::new` / `Replica::new`, or supplied explicitly via
  `Ledger::with_session_seed` in deterministic tests and Verus). Whenever the
  local writer starts its initial sequence or resets per §6.3 (committing on a
  branch where its previous own commit is not a causal ancestor), `Ledger`
  ratchets `(next_session_seed, k_root) = KDF(session_seed)` in memory.
- **`Signer` & external signing:**
  - `pub trait Signer { fn author(&self) -> Author; fn sign_message(&self, message: &[u8; 32]) -> Signature; }`
    (implemented for `ed25519_dalek::SigningKey`).
  - `ledger.sign_drafts(&signer, &mut bind)` / `document.sign_drafts(&signer)` /
    `replica.sign_drafts(&signer)` sign pending local drafts in canonical causal
    order, running tiered adoption (§6.5) against uncompacted same-author
    ancestors in `History`.
  - For async/external keys, `ledger.prepare_sign()` returns a `PreparedSign`
    with the 32-octet peak messages `M(seq_id, h, p)` and
    `ledger.complete_sign(prepared, signatures, &mut bind)` attaches them.

### 6.4 `History` publication, compaction & `fork` (`stockfoil/src/history/`)
- **Loose-step publication (§7.1–§7.2):** After causal dependencies are admitted,
  `History` checks S1–S3 using `is_ancestor` ($O(1)$ chain-clock lookup) and
  resolves any `SeqRun`s against its active sequence leaf map, then calls
  `SequenceTracker::admit_step`. On `.Fallback`, the commit is still admitted
  using the converted `wide_seeds = false` standalone proof without blocking or
  mutating the sequence tracker; equivocations are recorded on `(author, seq_id)`.
- **Fragment assembly & boundary snapshots (§7.3, §7.5, §8.2):**
  - At every nonzero-depth commit recorded at leaf `b`, `History` snapshots the
    `popcount(b + 1)` active `PeakState`s (§7.5).
  - When assembling a canonical fragment $F = \mathrm{Anc}(\text{head}) \setminus \mathrm{Anc}(\mathrm{Bnd})$,
    `History` reunites any `wide_seeds = true` peaks whose $2^{H_m}$ leaf
    digests are all known and in $F$ (§8.2 Step 1), and slices remaining
    covering proofs to $F$ with `redact = false` (`wide_seeds = true` when the
    source allows). Because every admitted commit has a sliceable covering
    proof, canonical fragment assembly over admitted dependencies never fails
    due to out-of-fragment signature targets.
- **History forking & redaction (`fork`):**
  - `History::fork(&self, heads: &[CommitHash]) -> Result<ForkedHistory, Error>`
    (plus `Ledger::fork`, `Document::fork`, and `Replica::fork`):
    1. Compute $D = \mathrm{Anc}(H_{\text{fork}})$ via `Clock`.
    2. Retain verbatim every fragment certificate with $M \subseteq D$ (if any
       header proof has `wide_seeds == true` and extends outside $D$, re-slice
       that header proof with `redact = true` without re-encoding the body).
    3. Drop certificates disjoint from $D$.
    4. Decompose straddling fragments ($M \cap D \neq \emptyset$,
       $M \setminus D \neq \emptyset$) into canonical lower-depth fragments and
       standalone commits inside $D$, slicing all covering proofs with
       `redact = true` (`wide_seeds = false`, zeroizing intermediate seeds).
    5. Start fresh writer sequences (`SessionSeed` ratchet) on the forked
       `Ledger` / `Document` / `Replica`, and document §9.2 host filter rebuild
       requirements on `ForkedHistory`.

---

## 7. Phased Implementation Plan & Check Gates

Each step below should be recorded as self-contained `jj` changes with clear
commit messages.

### Phase 0: Toolchain & Cross-Crate Verus Smoke Test
1. Set up pinned Verus `0.2026.11.02.8bf68ee`, Rust `1.99.1`, and Lean `4.35.0`.
2. Build a minimal 20-line Verus export/import prototype between `twinpeaks`
   (`--export twinpeaks.vir`) and `stockfoil/verification/main.rs`
   (`--import twinpeaks=... --extern twinpeaks=...`), confirming compatibility
   with both `--no-cheating` and `--cfg stockfoil_stdlib`.

### Phase 1: Specification & Lean 4 Formalization in `twinpeaks`
1. Write `twinpeaks/design/spec.md` incorporating the naming, `"twinpeaks-v1"`
   `Domain` construction, `u64` bounds, `SpineCache` keying, and §8.2
   reunification rule.
2. Migrate `stockfoil/lean/` to `twinpeaks/lean/` (`TwinPeaks` namespace),
   replace per-leaf slicing with run-interval slicing, and prove the four new
   theorems in §4 (`deriveSeedFromCover_always_succeeds`, `sliceProof_verifies`,
   `admitStepModel_preserves_stack_inv`, `writerStep_verifies`).
3. **Gate:** `nix shell nixpkgs#lean4 -c lake --dir twinpeaks/lean build` passes
   with zero `sorry`s and zero custom axioms.

### Phase 2: Implement & Verify `twinpeaks` Crate
1. Implement `domain`, `types`, `block`, `ggm`, and `merkle` with `--no-cheating`
   Verus proofs (`CoverIter`, `peaks`, `SpineCache`, `BlockSaltCursor`,
   `MerkleStack`, `TrackedMerkleStack`).
2. Add `trusted/` (`blake3_boundary`, `ed25519_boundary`, `zeroize_boundary`),
   `verification/spec.rs`, `verification/check_trusted.py`, and
   `verification/verify.sh`.
3. Implement and verify `proof`, `verify` (`ProofVerifier` + `verify_proof` +
   `verify_proof_sound`), `slice` (run-interval `slice_proof` + completeness &
   redaction proofs), `compact` (`reunite_peak` + greedy cover), `writer`
   (`prepare_step` / `complete_step`), and `tracker` (`admit_step` + fallback +
   `advance_from_proof`).
4. Cross-check Rust test vectors against `TwinPeaks/Examples.lean` (two-tab
   adoption, height-3 collapse, branch-B fork, nested fork, boundary slice,
   §7.2 gap fallback, and height-62 sparse proof slicing).
5. **Gate:** `bash twinpeaks/verification/verify.sh` and `cargo test` in
   `twinpeaks/` pass cleanly.

### Phase 3: Stockfoil Core Integration, `fork`, and Verus Proofs
1. Wire `twinpeaks` into `stockfoil/Cargo.toml`, `verification/deps/Cargo.toml`,
   `verification/blake3_args.py`, `verification/check_trusted.py`, and remove
   the migrated `stockfoil/lean/` directory and draft spec from `stockfoil`.
2. Update `stockfoil/src/wire/` and `stockfoil/design/spec.md` for Twin Peaks
   standalone and fragment headers; update Verus wire header round-trip proofs.
3. Update `stockfoil/src/admission/verify/` to drive `twinpeaks::ProofVerifier`
   and direct per-member coverage, retiring `coverage_bits`, `coverage_index`,
   `coverage_output`, and `coverage_run`; update `verification/spec.rs`
   Chapter 3.
4. Implement `SessionSeed`, updated `Signer` / `prepare_sign` / `complete_sign`,
   `SequenceTracker` step admission + tiered tail adoption (§6.5), §7.5 boundary
   snapshots, and keyless §8.2 fragment assembly in `history/publish/` and
   `ledger/`; update Chapters 2, 4, and 5 Verus proofs and `api_contracts.rs`.
5. Implement and verify `fork(heads)` across `History`, `Ledger`, `Document`,
   and `Replica` (Chapter 7 of `spec.rs` and `api_contracts.rs`), with
   integration tests covering non-forked sync, boundary-slice reunification,
   concurrent adoption, equivocation fallback, and single/nested redacted forks.
6. **Gate:** `bash verification/verify.sh`,
   `python3 verification/test_trusted_audit.py`, and
   `cargo +1.99.1 test --workspace --locked` pass in `stockfoil/`.

### Phase 4: JS/Wasm Bindings, Examples & Benchmarks
1. Update `stockfoil/javascript/` (`wasm-bindgen` signing & `fork` bindings),
   `examples/mv-register-js/codec.mjs`, `examples/mv-register`, and
   `examples/volume` (including §9.2 SQLite/auxiliary index rebuild handling on
   fork).
2. Update `stockfoil-bench` (`scenarios/signing.rs` and `sync.rs`) to benchmark
   `C1`, `C2`, and `A2` concurrent multi-tab traces across adoption policies
   (`none` vs. tiered $\tau = 8, 10$), wire compaction ratios, and `fork`
   throughput.
3. **Final Gate:** Full `stockfoil` CI (`ci-fmt`, `ci-lint`, `ci-docs`,
   `ci-test-rust`, `ci-test-js`) + `bash verification/verify.sh` +
   `bash twinpeaks/verification/verify.sh`.
