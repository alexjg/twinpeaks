# Twin Peaks (`twinpeaks`)

> [!CAUTION] 
> This is entirely LLM generated code

`twinpeaks` is a `no_std + alloc` Rust library for **Twin Peaks Signatures** —
compact binary Merkle tree + GGM blinded signatures over digest sequences with
single-signature incremental steps (even with adoption), single-proof compaction
for arbitrary leaf counts, stateless single-pass verification, keyless
reunification, and `O(|entries| + |hashes| + height)` keyless slicing and
cryptographic redaction.

- **Specification:** [`design/spec.md`](design/spec.md)
- **Lean 4 formal model:** [`lean/`](lean/README.md) (zero `sorry`s, zero custom axioms)
- **Verus formal verification:** [`verification/verify.sh`](verification/verify.sh) (266 verified proof obligations, 5 SHA-256-pinned primitive trust contracts, exporting `twinpeaks.vir` + `libtwinpeaks.rlib` for downstream Verus crates)

## Running checks

```sh
cargo test
cargo check --no-default-features
cargo clippy --all-targets -- -D warnings
nix shell nixpkgs#lean4 -c lake --dir lean build
bash verification/verify.sh
```
