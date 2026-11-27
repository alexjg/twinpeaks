#!/usr/bin/env python3
"""Fail-closed TCB & escape audit for twinpeaks."""
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent

ESCAPE = re.compile(
    r"\b(?:assume|assume_specification)\s*(?:[!(]|<|\[)"
    r"|\badmit\s*(?:!|\(\s*\)|<|\[)"
    r"|\b(?:external_body|external_fn_specification|external_type_specification|"
    r"external_trait_specification|axiom)\b"
    r"|verifier\s*::\s*(?:external|trusted)\b"
    r"|verifier\s*::\s*verify\s*\(\s*false\s*\)"
)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> int:
    manifest = json.loads((ROOT / "verification/trusted.json").read_text())
    trusted_files = set(manifest.keys())

    for rel, info in manifest.items():
        p = ROOT / rel
        if not p.is_file():
            print(f"ERROR: missing trusted file {rel}", file=sys.stderr)
            return 1
        actual = sha256_file(p)
        if actual != info["sha256"]:
            print(f"ERROR: SHA-256 mismatch on {rel}: expected {info['sha256']}, got {actual}", file=sys.stderr)
            return 1
        text = p.read_text()
        for contract in info["contracts"]:
            if f"TRUST {contract}" not in text:
                print(f"ERROR: missing contract marker TRUST {contract} in {rel}", file=sys.stderr)
                return 1

    for base in (ROOT / "src", ROOT / "verification"):
        for rs in sorted(base.rglob("*.rs")):
            rel = rs.relative_to(ROOT).as_posix()
            if rel.startswith("verification/deps/"):
                continue
            if rel in trusted_files:
                continue
            text = rs.read_text()
            m = ESCAPE.search(text)
            if m:
                print(f"ERROR: disallowed Verus escape {m.group(0)!r} in {rel}", file=sys.stderr)
                return 1

    total = sum(len(v["contracts"]) for v in manifest.values())
    print(f"twinpeaks trust audit OK ({total} contracts pinned)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
