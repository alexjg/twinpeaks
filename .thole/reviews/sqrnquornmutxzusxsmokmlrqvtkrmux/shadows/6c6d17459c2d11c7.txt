# Twin Peaks (`twinpeaks`)

> [!CAUTION]
> This is entirely LLM generated code

`twinpeaks` is a `no_std + alloc` Rust library for signing commits in **compressed commit graphs**—systems where authors create streams of commits, pack older commits into compressed bundles (**fragments**), and need to verify, split, merge, or fork histories without retaining a separate 64-byte signature on every commit forever.

## Why Twin Peaks?

In a versioned or collaborative commit graph (such as a local-first document store or distributed VCS):

1. **Live editing** emits individual **loose commits** that peers must verify immediately.
2. **Compaction** bundles thousands of historical commits into a **fragment**; all commits by the same author session should collapse down to **one** Ed25519 signature.
3. **Fragment splitting & merging** cuts sequences across fragment boundaries and later reunites them—on peers or storage servers that **do not hold the author's private key**.
4. **Forking & redaction** branches a history at an earlier commit and permanently discards later or private commits; anyone holding the fork must still verify the kept commits **without** keeping or leaking the discarded commits (or leaking how many commits came after the fork).
5. **Concurrent sessions** (multiple browser tabs, workers, or restarted servers) sign with the same author key **without** cross-tab coordination or disk-persisted signing state.

## Commit-Graph Concepts to Code

| Concept | Role in your commit graph | In `twinpeaks` |
| --- | --- | --- |
| **Commit** | One edit/node in your DAG, identified by its 32-byte hash. | `Digest` (`[u8; 32]`) |
| **Author** | User/actor Ed25519 identity signing commits. | `PublicKey`, `Signature` (private key stays in your code) |
| **Protocol context** | Isolates your commit-graph signatures from other protocols. | `Domain::from_context(b"my-app-v1")` |
| **Writer & Sequence** | One live in-memory signing session (tab/process) appending commits `0, 1, …`. | `Writer`, secret `RootSeed`, public `SequenceId` |
| **Adoption** | Folding verified commits from another tab of the same author into this writer's sequence under 1 signature. | `adopted` slice in `Writer::step`, `AdoptionRecord` |
| **Loose commit proof** | Proof attached to a newly created individual commit. | `StepOutput::own_proof` (`PeakProof` with `SeedMode::LooseStep`) |
| **Receiver tracker** | Per-`(author, seq_id)` state (about 4 KiB) folding incoming loose commits and retiring old signatures. | `SequenceTracker::admit_step`, `SequenceTracker::snapshot` |
| **Fragment proof** | Single-signature proof authenticating an author sequence's commits inside a bundle (supports `u32` commit-table indices). | `PeakProof::full_peak` (`SeedMode::Prefix`), `PeakProof<u32>` + `SliceResolver` |
| **Boundary slice & Reunite** | Splitting a sequence across fragments (`redact = false`) and merging fragments back to 0 hashes without the private key. | `slice_proof_with(..., false)`, `reunite_peak` |
| **Redacted fork** | Pruning discarded commits (`redact = true`) so neither discarded commit hashes nor the pre-fork commit count leak. | `slice_proof_with(..., true)` (`SeedMode::Revealed`) |

## Quickstart

```rust
use ed25519_dalek::{Signer, SigningKey};
use twinpeaks::{
    Digest, Domain, IdentityResolver, PeakProof, PublicKey, RootSeed,
    SequenceTracker, Signature, StepOutcome, Writer, slice_proof_with, verify_proof,
};

let sk = SigningKey::from_bytes(&[7u8; 32]);
let author = PublicKey(sk.verifying_key().to_bytes());
let domain = Domain::from_context(b"my-commit-graph-v1");

// One in-memory signing session (e.g. one open tab) + a peer's tracker:
let mut writer = Writer::new(domain, author, RootSeed::random().unwrap());
let mut tracker = SequenceTracker::new(domain, author, writer.sequence_id());

let c0 = Digest([0x01; 32]);
let c1 = Digest([0x02; 32]);
for d in [c0, c1] {
    let step = writer
        .step(&[], d, |msg| Signature(sk.sign(msg).to_bytes()))
        .unwrap();
    let vp = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
    if let StepOutcome::Fallback(_) =
        tracker.admit_step(d, &[], &step.extra_seeds, &step.own_proof, vp.root, true)
    {
        unreachable!("in-order steps advance");
    }
}

// Compact both commits into one 0-hash fragment proof, then fork keeping only c0:
let snap = tracker.snapshot().unwrap();
let fragment_proof = PeakProof::full_peak(
    author,
    writer.sequence_id(),
    snap.count,
    snap.seeds,
    snap.pad,
    vec![c0, c1],
    snap.signature,
);
let fork_proof = slice_proof_with(&fragment_proof, |d| *d, |idx| idx == 0, true).unwrap();
assert_eq!(verify_proof(&domain, &fork_proof, &IdentityResolver).unwrap().root, snap.root);
```

Run `cargo doc --no-deps --open` for the full commit-graph guide, multi-tab adoption walkthrough, `PeakProof<u32>` fragment-table embedding, and safety rules.

## Cargo Features

| Feature | Default | Description |
| --- | :---: | --- |
| `std` | Yes | Enables `std` in `blake3`/`ed25519-dalek` and implements `std::error::Error` for `Error`. |
| `rand` | Yes | Enables `RootSeed::random()` via OS entropy (`getrandom`). |

Disable default features (`default-features = false`) for `#![no_std]` environments with `alloc` (`verify_proof` and `ProofVerifier` perform zero heap allocations and use under 8 KiB of fixed working state, excluding the Ed25519 check).

## Repository Layout

- **Crate guide & API reference:** [`src/lib.rs`](src/lib.rs) (`cargo doc --no-deps`)
- **Protocol specification:** [`design/spec.md`](design/spec.md)
- **Lean 4 formal model:** [`lean/`](lean/README.md) (zero `sorry`s, zero custom axioms)
- **Verus formal verification:** [`verification/verify.sh`](verification/verify.sh) (verified proof obligations over the Rust implementation, SHA-256-pinned primitive trust contracts in [`verification/trusted.json`](verification/trusted.json), exporting `twinpeaks.vir` + `libtwinpeaks.rlib`)

## Running Checks

```sh
cargo test
cargo check --no-default-features
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
nix shell nixpkgs#lean4 -c lake --dir lean build
bash verification/verify.sh
```
