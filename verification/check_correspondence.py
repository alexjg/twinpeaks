#!/usr/bin/env python3
"""Fail-closed staleness check for the definition excerpts in verification/CORRESPONDENCE.md.

An excerpt is a fenced code block immediately preceded by a line

    <!-- excerpt: path/relative/to/repo -->

Its text must appear verbatim, as whole consecutive lines, in the named file (trailing whitespace
is ignored). A line consisting only of an elision marker (`-- …` or `// …`) splits the excerpt
into pieces; each piece must appear, in order and without overlap, in the file.
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
DOC = ROOT / "verification/CORRESPONDENCE.md"

MARKER = re.compile(r"^<!--\s*excerpt:\s*(\S+)\s*-->\s*$")
FENCE = re.compile(r"^(`{3,})")
ELISION = {"-- …", "// …"}


def norm_lines(text: str) -> list[str]:
    return [line.rstrip() for line in text.split("\n")]


def find_lines(haystack: list[str], needle: list[str], start: int) -> int:
    """Index of the first occurrence of `needle` as consecutive lines at or after `start`, or -1."""
    n = len(needle)
    for i in range(start, len(haystack) - n + 1):
        if haystack[i:i + n] == needle:
            return i
    return -1


def parse_excerpts(doc_lines: list[str]):
    """Yield (doc_line_no, path, body_lines) for each marked excerpt; raise on malformed markup."""
    i = 0
    while i < len(doc_lines):
        m = MARKER.match(doc_lines[i])
        if not m:
            i += 1
            continue
        marker_line = i + 1
        path = m.group(1)
        if i + 1 >= len(doc_lines):
            raise ValueError(f"line {marker_line}: excerpt marker at end of file")
        f = FENCE.match(doc_lines[i + 1])
        if not f:
            raise ValueError(f"line {marker_line}: excerpt marker not immediately followed by a code fence")
        fence = f.group(1)
        j = i + 2
        while j < len(doc_lines) and doc_lines[j].rstrip() != fence:
            j += 1
        if j >= len(doc_lines):
            raise ValueError(f"line {marker_line}: unterminated code fence")
        yield marker_line, path, doc_lines[i + 2:j]
        i = j + 1


def split_pieces(body: list[str]) -> list[list[str]]:
    pieces: list[list[str]] = [[]]
    for line in body:
        if line.strip() in ELISION:
            pieces.append([])
        else:
            pieces[-1].append(line)
    return pieces


def main() -> int:
    if not DOC.is_file():
        print(f"ERROR: missing {DOC.relative_to(ROOT)}", file=sys.stderr)
        return 1
    doc_lines = norm_lines(DOC.read_text())
    cache: dict[str, list[str]] = {}
    count = 0
    try:
        excerpts = list(parse_excerpts(doc_lines))
    except ValueError as e:
        print(f"ERROR: {DOC.relative_to(ROOT)}: {e}", file=sys.stderr)
        return 1
    for line_no, rel, body in excerpts:
        where = f"{DOC.relative_to(ROOT)}:{line_no}"
        src = ROOT / rel
        if not src.is_file():
            print(f"ERROR: {where}: excerpt source {rel} does not exist", file=sys.stderr)
            return 1
        if rel not in cache:
            cache[rel] = norm_lines(src.read_text())
        file_lines = cache[rel]
        pieces = split_pieces(body)
        if any(not p or all(not l.strip() for l in p) for p in pieces):
            print(f"ERROR: {where}: empty excerpt or empty piece around an elision marker", file=sys.stderr)
            return 1
        pos = 0
        for k, piece in enumerate(pieces, 1):
            at = find_lines(file_lines, piece, pos)
            if at < 0:
                first = piece[0].strip()
                print(
                    f"ERROR: {where}: excerpt piece {k}/{len(pieces)} (starting {first!r}) "
                    f"no longer appears verbatim in {rel}"
                    + (" after the previous piece" if k > 1 else ""),
                    file=sys.stderr,
                )
                return 1
            pos = at + len(piece)
        count += 1
    if count == 0:
        print(f"ERROR: {DOC.relative_to(ROOT)} contains no excerpts", file=sys.stderr)
        return 1
    print(f"twinpeaks correspondence excerpts OK ({count} excerpts current)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
