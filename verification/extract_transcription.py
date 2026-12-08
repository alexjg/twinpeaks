#!/usr/bin/env python3
"""Generate verification/TRANSCRIPTION.md: each Verus definition the verifier specification
depends on, next to its Lean transcription.

    python3 verification/extract_transcription.py           # rewrite TRANSCRIPTION.md
    python3 verification/extract_transcription.py --check   # fail if it is out of date

Both sides are copied from the source files by name. Nothing is paraphrased. Rust doc comments
(`///`) and Lean doc comments are left out.

The script also checks that the list of definitions is complete:

* every Verus `spec fn` named in the body of a listed Verus definition is itself listed, or is
  one of the primitives that the Lean side takes as a field of `VerusOps`;
* every `def` and `structure` in Part 1 of `VerusSpec.lean` is listed.

The extraction relies on the layout verusfmt produces (an item ends at a `}` alone on a line at
the item's indentation) and on Lean definitions being separated by blank lines.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "verification/TRANSCRIPTION.md"
LEAN = "lean/TwinPeaks/Impl/VerusSpec.lean"
LEAN_VERIFIER = "lean/TwinPeaks/Impl/Verifier.lean"

# Verus spec functions that are fields of the Lean structure `VerusOps`. Their definitions
# (byte layouts over the uninterpreted `keyed_digest`) are not transcribed.
PRIMITIVES = {
    "spec_hash_leaf": "src/domain.rs",
    "spec_hash_node": "src/domain.rs",
    "spec_hash_unwritten": "src/domain.rs",
    "spec_hash_sign": "src/domain.rs",
    "spec_ggm_left": "src/domain.rs",
    "spec_ggm_right": "src/domain.rs",
    "valid_public_key": "src/trusted/ed25519_boundary.rs",
    "valid_signature": "src/trusted/ed25519_boundary.rs",
}

# (name, Verus file, Lean file, note). The name is the same on both sides.
ITEMS = [
    ("Block", "src/block.rs", LEAN, ""),
    ("pow2", "src/verus_proofs/block.rs", LEAN, ""),
    ("block_size", "src/verus_proofs/block.rs", LEAN, ""),
    ("block_end_excl", "src/verus_proofs/block.rs", LEAN, ""),
    ("block_subset", "src/verus_proofs/block.rs", LEAN, ""),
    ("spec_step_height", "src/verus_proofs/block.rs", LEAN, ""),
    ("spec_cover", "src/verus_proofs/block.rs", LEAN,
     "`hstep :` names the condition so that Lean can use it in the termination proof. "
     "`decreasing_by` lines are termination proofs and are not part of the definition."),
    ("spec_peaks", "src/verus_proofs/block.rs", LEAN, ""),
    ("spec_tree_height", "src/verus_proofs/block.rs", LEAN, ""),
    ("spec_step_block", "src/verus_proofs/block.rs", LEAN,
     "Verus computes `n - pow2(h)` in `int` and casts to `u64`. Lean subtracts in `Nat` "
     "(see the note on integer subtraction)."),
    ("spec_tree_bounds", "src/proof.rs", LEAN, ""),
    ("spec_leaf_span", "src/proof.rs", LEAN,
     "Subtraction in `int` cast to `nat` in Verus, in `Nat` in Lean."),
    ("spec_derive_subseed", "src/verus_proofs/ggm.rs", LEAN, ""),
    ("spec_stream_block_salts", "src/verus_proofs/ggm.rs", LEAN, ""),
    ("spec_push_and_merge", "src/verus_proofs/merkle.rs", LEAN, ""),
    ("spec_feed_blocks", "src/verus_proofs/merkle.rs", LEAN, ""),
    ("SeedMode", "src/proof.rs", LEAN_VERIFIER,
     "The Lean transcription uses the Lean verifier's own `SeedMode`."),
    ("AbstractPeakProof", "src/spec.rs", LEAN, ""),
    ("spec_sum_runs", "src/spec.rs", LEAN, ""),
    ("spec_revealed_total", "src/spec.rs", LEAN, ""),
    ("spec_revealed_pairs", "src/spec.rs", LEAN, ""),
    ("spec_header_valid", "src/spec.rs", LEAN,
     "The comparison `run_lengths[0] as nat == n - 1` is made in `int` in Verus, so it is "
     "made in `Int` in Lean. `decide` turns a proposition into a `Bool`."),
    ("spec_derive_from_cover", "src/spec.rs", LEAN, ""),
    ("spec_covering_seeds", "src/spec.rs", LEAN, ""),
    ("spec_block_salts_for_cover", "src/spec.rs", LEAN, ""),
    ("spec_leaf_blocks", "src/spec.rs", LEAN, ""),
    ("spec_hidden_blocks", "src/spec.rs", LEAN, ""),
    ("spec_unwritten_blocks", "src/spec.rs", LEAN, ""),
    ("spec_parse_runs", "src/spec.rs", LEAN, ""),
    ("spec_verify_proof", "src/spec.rs", LEAN, ""),
    ("peak_proof_accepted", "src/spec.rs", LEAN, ""),
]

SPEC_FN = re.compile(r"^\s*(?:pub(?:\([a-z]+\))? )?(?:open |closed |uninterp )?spec fn (\w+)")
_cache: dict[str, list[str]] = {}


def lines_of(path: str) -> list[str]:
    if path not in _cache:
        _cache[path] = (ROOT / path).read_text().split("\n")
    return _cache[path]


def verus_item(path: str, name: str) -> tuple[int, list[str]]:
    """The item `name` of `path`: (1-based line, lines) from its head to its closing brace."""
    lines = lines_of(path)
    head = re.compile(rf"^(\s*)pub (?:(?:open |closed )?spec fn|struct|enum) {name}\b")
    hits = [i for i, l in enumerate(lines) if head.match(l)]
    if len(hits) != 1:
        raise ValueError(f"{path}: expected one definition of `{name}`, found {len(hits)}")
    i = hits[0]
    indent = head.match(lines[i]).group(1)
    j = i
    while lines[j] != indent + "}":
        j += 1
        if j >= len(lines):
            raise ValueError(f"{path}: `{name}` has no closing brace")
    body = [l[len(indent):] for l in lines[i:j + 1] if not l.strip().startswith("///")]
    return i + 1, body


def lean_item(path: str, name: str) -> tuple[int, list[str]]:
    """The definition `name` of `path`: from its head to the next blank line."""
    lines = lines_of(path)
    head = re.compile(rf"^(?:def|structure|inductive) {name}\b")
    hits = [i for i, l in enumerate(lines) if head.match(l)]
    if len(hits) != 1:
        raise ValueError(f"{path}: expected one definition of `{name}`, found {len(hits)}")
    i = hits[0]
    j = i
    while j < len(lines) and lines[j].strip():
        j += 1
    return i + 1, lines[i:j]


def conventions() -> list[str]:
    """The conventions section of the header comment of `VerusSpec.lean`, unindented."""
    lines = lines_of(LEAN)
    try:
        i = lines.index("  ## Transcription conventions") + 1
        j = lines.index("-/", i)
    except ValueError:
        raise ValueError(f"{LEAN}: no `Transcription conventions` section in the header")
    body = [l[2:] if l.startswith("  ") else l for l in lines[i:j]]
    while body and not body[0].strip():
        body.pop(0)
    return body


def all_spec_fns() -> set[str]:
    names = set()
    for path in sorted((ROOT / "src").rglob("*.rs")):
        for line in path.read_text().split("\n"):
            m = SPEC_FN.match(line)
            if m:
                names.add(m.group(1))
    return names


def check_complete(verus: dict[str, list[str]]) -> list[str]:
    errors = []
    listed = {name for name, *_ in ITEMS}
    spec_fns = all_spec_fns()
    for name, body in verus.items():
        used = set(re.findall(r"(?<![.\w])(\w+)\(", "\n".join(body))) & spec_fns
        for u in sorted(used - listed - set(PRIMITIVES)):
            errors.append(f"`{name}` uses the Verus spec fn `{u}`, which is not listed")
    lean = lines_of(LEAN)
    try:
        end = next(i for i, l in enumerate(lean) if l.startswith("/-! ## Part 2"))
    except StopIteration:
        return errors + [f"{LEAN}: no `Part 2` heading"]
    for line in lean[:end]:
        m = re.match(r"^(?:def|structure|inductive) (\w+)", line)
        if m and m.group(1) not in listed and m.group(1) != "VerusOps":
            errors.append(f"{LEAN}: `{m.group(1)}` is in Part 1 but is not listed")
    return errors


def render() -> tuple[str, list[str]]:
    out: list[str] = []
    w = out.append
    w("# The Verus verifier specification and its Lean transcription")
    w("")
    w("Generated by `verification/extract_transcription.py`. Do not edit. "
      "`verification/verify.sh` fails if this file is out of date.")
    w("")
    w("Each section shows one Verus definition and, below it, its transcription in")
    w(f"`{LEAN}`. Both are copied from the source files.")
    w("The check to make is that the two say the same thing. Lean proves the rest:")
    w("see [`CORRESPONDENCE.md`](CORRESPONDENCE.md).")
    w("")
    w("## Notation")
    w("")
    w(f"Copied from the head of [`VerusSpec.lean`](../{LEAN}).")
    w("")
    out.extend(conventions())
    w("")
    w("## Completeness")
    w("")
    w("The list is complete. The script checks that every Verus `spec fn` used by a")
    w("definition below is itself below, or is one of the hash and signature")
    w("functions that the Lean side takes as parameters:")
    w("")
    for p, f in PRIMITIVES.items():
        w(f"- `{p}` (`{f}`)")
    w("")
    w("The script also checks that every definition in Part 1 of `VerusSpec.lean` is below.")
    w("")
    w("## Definitions")
    w("")
    verus: dict[str, list[str]] = {}
    for n, (name, vpath, lpath, note) in enumerate(ITEMS, 1):
        vline, vbody = verus_item(vpath, name)
        lline, lbody = lean_item(lpath, name)
        verus[name] = vbody
        w(f"### {n}. `{name}`")
        w("")
        w(f"Verus, `{vpath}`:")
        w("")
        w("```rust")
        out.extend(vbody)
        w("```")
        w("")
        w(f"Lean, `{lpath}`:")
        w("")
        w("```lean")
        out.extend(lbody)
        w("```")
        w("")
        if note:
            w(f"Note: {note}")
            w("")
    return "\n".join(out), check_complete(verus)


def main() -> int:
    try:
        text, errors = render()
    except ValueError as e:
        print(f"ERROR: {e}", file=sys.stderr)
        return 1
    if errors:
        for e in errors:
            print(f"ERROR: {e}", file=sys.stderr)
        return 1
    if "--check" in sys.argv[1:]:
        if not OUT.is_file() or OUT.read_text() != text:
            print(f"ERROR: {OUT.relative_to(ROOT)} is out of date; run "
                  "python3 verification/extract_transcription.py", file=sys.stderr)
            return 1
        print(f"transcription listing OK: {len(ITEMS)} definitions, closure complete")
        return 0
    OUT.write_text(text)
    print(f"wrote {OUT.relative_to(ROOT)}: {len(ITEMS)} definitions")
    return 0


if __name__ == "__main__":
    sys.exit(main())
