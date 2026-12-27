# Twin Peaks (`twinpeaks`)

> [!CAUTION]
> This is entirely LLM generated code

`twinpeaks` is a `no_std + alloc` Rust library for signing commits in compressed commit graphs: systems where authors create streams of commits, pack older commits into bundles (fragments), and need to verify, split, merge or fork histories without keeping a separate 64-byte signature on every commit. Each signing session signs the root of a Merkle tree over its commits, and every leaf is blinded by a salt from a GGM seed tree, so that proofs can be sliced and redacted by anyone without the author's key.

## What it is for

- Verifying each loose commit as it arrives, statelessly.
- Compacting all of a session's commits in a fragment under one signature, for any number of commits.
- Splitting a session's proof across fragments and reuniting it later, on peers or servers that do not hold the author's key.
- Forking a history at an earlier commit and discarding the rest: the fork still verifies, and once every unredacted copy is destroyed it reveals neither the discarded commits nor how many there were.
- Signing from several tabs, workers or restarted processes with the same key, without coordination or persisted signing state.

## Quickstart

A `Writer` is one signing session; a `Tracker` follows one session on a peer. Both keep the session's commit hashes in order, so either can build one compacted proof for the whole session at any time.

```rust
use ed25519_dalek::{Signer, SigningKey};
use twinpeaks::{
    Digest, Domain, IdentityResolver, PublicKey, RootSeed, SequenceId, Signature, StepOutcome, Tracker,
    Writer, redact_proof_with, verify_proof,
};

let sk = SigningKey::from_bytes(&[7u8; 32]);
let author = PublicKey(sk.verifying_key().to_bytes());
let domain = Domain::from_context(b"my-commit-graph-v1");

// One in-memory signing session (for example one open tab), and a peer's tracker for it.
let mut writer = Writer::new(domain, author, SequenceId::random().unwrap(), RootSeed::random().unwrap());
let mut tracker = Tracker::new(domain, author, writer.seq_id());

let c0 = Digest([0x01; 32]);
let c1 = Digest([0x02; 32]);
for d in [c0, c1] {
    let step = writer
        .step(&[], d, |msg| Signature(sk.sign(msg).to_bytes()))
        .unwrap();
    // The writer sends step.own_proof (and step.adopted, step.extra_seeds) to its peers.
    // The tracker accepts only the token returned by verify_proof.
    let verified = verify_proof(&domain, &step.own_proof, &IdentityResolver).unwrap();
    let outcome = tracker.admit_step(&verified, &step.adopted, &step.extra_seeds).unwrap();
    assert!(matches!(outcome, StepOutcome::Advanced { .. }));
}

// Compact both commits into one proof with no hashes and one signature.
let fragment_proof = tracker.full_proof().unwrap();
assert_eq!(writer.full_proof().unwrap(), fragment_proof);
let root = verify_proof(&domain, &fragment_proof, &IdentityResolver).unwrap().root();

// Fork keeping only c0. `keep` sees each revealed commit's index and entry.
let fork_proof =
    redact_proof_with(&fragment_proof, |d| Some(*d), |_, commit| *commit == c0).unwrap();
assert_eq!(verify_proof(&domain, &fork_proof, &IdentityResolver).unwrap().root(), root);
```

This example is the doctest at the top of [`src/writer.rs`](src/writer.rs).

For memory-constrained hosts, `FrontierWriter` and `FrontierTracker` are the layer underneath: they keep a few hashes and seeds per session instead of the commit hashes, and the caller supplies the commits, in order, when it compacts. The crate documentation describes them in "Advanced: memory-constrained hosts".

## Documentation

- The crate documentation (`cargo doc --no-deps --open`, source in [`src/lib.rs`](src/lib.rs)) is the API guide: how commit-graph concepts map to types, an end-to-end walkthrough, what a host stores and does on each commit, bundle and restart, the security rules, and the low-level layer.
- [`design/spec.md`](design/spec.md) is the protocol specification: the construction, proof format, verification, overheads and security analysis.
- [`VERIFICATION.md`](VERIFICATION.md) says what is machine-checked (Lean model and Verus proofs), what is assumed, and what only the tests cover.
- [`lean/README.md`](lean/README.md) guides the Lean 4 model.

## Cargo features

| Feature | Default | Description |
| --- | :---: | --- |
| `std` | Yes | Enables `std` in `blake3`/`ed25519-dalek` and implements `std::error::Error` for `Error`. |
| `rand` | Yes | Enables `RootSeed::random()` via OS entropy (`getrandom`). |

With `default-features = false` the crate is `#![no_std]` and needs `alloc`.

The crate depends on an exact-pinned `verus_builtin_macros` because its source is written inside `verus!` blocks, so the same files are both compiled by Cargo and verified by [Verus](https://github.com/verus-lang/verus). In a normal build the `verus!` macro erases the proof annotations (specifications, `requires`/`ensures` clauses and proof code) and leaves plain Rust. The pin matches the Verus release that `verification/verify.sh` checks against.

## Running the checks

```sh
cargo test
cargo check --no-default-features
cargo clippy --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --no-deps
nix shell nixpkgs#lean4 -c lake --dir lean build
bash verification/verify.sh
```

The toolchain versions that `verification/verify.sh` and the Lean build need are listed in [`VERIFICATION.md`](VERIFICATION.md).
