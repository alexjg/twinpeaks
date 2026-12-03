# Twin Peaks (`twinpeaks`)

> [!CAUTION]
> This is entirely LLM generated code

`twinpeaks` is a `no_std + alloc` Rust library for **Twin Peaks Signatures** — a signature scheme designed for authenticated, compressed commit graphs. Each writer authenticates an append-only sequence of 32-octet digests using two parallel binary trees (a binary Merkle digest tree with domain-separated `UNWRITTEN` right-padding and a GGM blinding-salt tree), providing:

- **Single-signature incremental steps:** 1 Ed25519 signature per step—even when adopting arbitrarily many concurrent same-author digests.
- **Exact single-proof compaction for arbitrary `n`:** Any sequence prefix `[0, n)` compacts into a single zero-hash proof (`popcount(n)` 16-octet seeds + 1 Ed25519 signature), retiring all earlier signatures.
- **Stateless zero-allocation verification:** Single-pass verification (`verify_proof` and cooperative budgeted `ProofVerifier`) in `< 4 KiB` stack memory and `O(|entries| + |hashes| + height)` BLAKE3 compressions.
- **Keyless slicing, fork redaction, and reunification:** Third parties can slice any proof to a non-empty subset without the private key—preserving `SeedMode::Prefix` on fragment boundaries so split slices reunite back to zero hashes (`reunite_peak`), or switching to `SeedMode::Revealed` on forks to cryptographically redact excised digests and hide the exact pre-fork leaf count.

## Quickstart

```rust
use ed25519_dalek::{Signer, SigningKey};
use twinpeaks::{
    Digest, Domain, IdentityResolver, PublicKey, RootSeed, Signature, Writer,
    slice_proof_with, verify_proof,
};

let sk = SigningKey::from_bytes(&[7u8; 32]);
let author = PublicKey(sk.verifying_key().to_bytes());
let domain = Domain::from_context(b"my-commit-graph-v1");

let mut writer = Writer::new(domain, author, RootSeed::random().unwrap());
let commit = Digest([0x42; 32]);
let step = writer
    .step(&[], commit, |msg| Signature(sk.sign(msg).to_bytes()))
    .unwrap();

let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
assert_eq!(verified.root, step.own_root);
```

See the crate API documentation (`cargo doc --no-deps --open`) for the full lifecycle walkthrough, `SequenceTracker` prefix compaction, `PeakProof<u32>` digest-table embedding, and security requirements.

## Cargo Features

| Feature | Default | Description |
| --- | :---: | --- |
| `std` | Yes | Enables `std` in `blake3`/`ed25519-dalek` and implements `std::error::Error` for `Error`. |
| `rand` | Yes | Enables `RootSeed::random()` via OS entropy (`getrandom`). |

Disable default features (`default-features = false`) for `#![no_std]` environments with `alloc`.

## Repository Layout

- **Protocol specification:** [`design/spec.md`](design/spec.md)
- **Rust crate & API docs:** [`src/lib.rs`](src/lib.rs) (`cargo doc --no-deps`)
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
