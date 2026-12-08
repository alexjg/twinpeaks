#!/usr/bin/env python3
"""Generate verification/CONTRACTS.md: the Verus contract of every public function, without bodies.

    python3 verification/extract_contracts.py           # rewrite CONTRACTS.md
    python3 verification/extract_contracts.py --check   # fail if CONTRACTS.md is out of date

A contract is the text from `pub fn` up to (not including) the `{` that opens the body: the
signature and its `requires` and `ensures` clauses, copied verbatim. Nothing is paraphrased.
The extraction relies on the layout verusfmt produces (one item per line, a body brace either
at the end of the signature line or alone on a line at the function's indentation).
"""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "verification/CONTRACTS.md"

# (file, section title, note, only these impl types or None for all)
SECTIONS = [
    ("src/verify.rs", "Verification", "`verify_proof` and the `Verified` token it returns.", None),
    ("src/slice.rs", "Slicing and redaction", "", None),
    ("src/compact.rs", "Reunification", "", None),
    ("src/proof.rs", "Proof records", "Constructors and conversions on `PeakProof`.", None),
    ("src/writer.rs", "`Writer`", "A signing session that keeps its leaf log.", None),
    ("src/tracker.rs", "`Tracker`", "A receiver's state for one session, with its leaf log.", None),
    ("src/frontier_writer.rs", "`FrontierWriter` and `PreparedStep`",
     "The low-level writer, which keeps no leaf log.", None),
    ("src/frontier_tracker.rs", "`FrontierTracker`", "The low-level tracker, which keeps no leaf log.", None),
    ("src/types.rs", "Basic types", "", None),
    ("src/domain.rs", "`Domain`", "The rest of this module is crate-private.", {"Domain"}),
    ("src/verus_proofs/compose.rs", "Checked compositions",
     "These functions exist only in the verification build. Each chains several public "
     "functions, so Verus checks that their contracts fit together. Their `requires` clauses are "
     "the hypotheses of the composition.", None),
]

FN = re.compile(r"^(\s*)pub (?:const )?fn (\w+)")
TRAIT_FN = re.compile(r"^(\s*)fn (\w+)")
SPEC_FN = re.compile(r"^\s*(?:pub(?:\([a-z]+\))? )?(open |closed |uninterp )?spec fn (\w+)")
IDENT = re.compile(r"\b[A-Za-z_]\w*\b")
# An accessor is a contract of at most this many lines; these go in a table.
ACCESSOR_MAX_LINES = 3


def impl_type(line: str) -> str:
    """The type an `impl` or `pub trait` line is for."""
    s = line.strip()
    s = re.sub(r"^pub trait\s+", "", s)
    if s.startswith("impl"):
        s = s[4:]
        if s.startswith("<"):
            depth = 0
            for k, ch in enumerate(s):
                depth += ch == "<"
                depth -= ch == ">" and s[k - 1] != "-"
                if depth == 0:
                    s = s[k + 1:]
                    break
    s = s.strip()
    if " for " in s:
        s = s.split(" for ", 1)[1]
    return re.match(r"[\w:]+", s).group(0).split("::")[-1]


def enclosing(lines: list[str], i: int, indent: str):
    """(type name, is_trait) of the nearest enclosing impl or trait, or (None, False)."""
    if not indent:
        return None, False
    for k in range(i - 1, -1, -1):
        line = lines[k]
        if not line.strip():
            continue
        ind = line[: len(line) - len(line.lstrip())]
        if len(ind) < len(indent) and re.match(r"\s*(impl\b|pub trait\b)", line):
            return impl_type(line), line.lstrip().startswith("pub trait")
        if len(ind) < len(indent) and line.strip() not in ("}",) and not line.lstrip().startswith(("//", "#")):
            if re.match(r"\s*(verus! \{|pub mod|mod )", line):
                return None, False
    return None, False


def doc_summary(lines: list[str], i: int) -> str:
    """First paragraph of the doc comment above line i, as one line of plain text."""
    k = i - 1
    while k >= 0 and lines[k].lstrip().startswith("#["):
        k -= 1
    doc = []
    while k >= 0 and lines[k].lstrip().startswith("///"):
        doc.append(lines[k].lstrip()[3:].strip())
        k -= 1
    doc.reverse()
    para = []
    for d in doc:
        if not d:
            break
        para.append(d)
    text = " ".join(para)
    text = re.sub(r"\[(`[^`]+`)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"\[(`[^`]+`)\]", r"\1", text)
    return text


def contract_end(lines: list[str], i: int, indent: str) -> tuple[int, bool]:
    """Index of the last line of the contract starting at i, and whether that line opens a body."""
    j = i
    while True:
        s = lines[j].rstrip()
        if s == indent + "{":
            return j, True
        if s.endswith("{") and (j == i or s.startswith(indent + ")")):
            return j, True
        if s.endswith(";") and not re.match(r"\s*(requires|ensures)\b", lines[j + 1] if j + 1 < len(lines) else ""):
            if j == i or lines[j].startswith(indent + " "):
                return j, False
        j += 1


def extract(path: str, only):
    lines = (ROOT / path).read_text().split("\n")
    in_verus = False
    items = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("verus! {"):
            in_verus = True
        elif line.startswith("} // verus!"):
            in_verus = False
        m = FN.match(line)
        is_trait_fn = False
        if not m:
            t = TRAIT_FN.match(line)
            if t and enclosing(lines, i, t.group(1))[1]:
                m, is_trait_fn = t, True
        if not m:
            i += 1
            continue
        indent, name = m.group(1), m.group(2)
        owner, _ = enclosing(lines, i, indent)
        j, has_body = contract_end(lines, i, indent)
        body = [l[len(indent):] if l.startswith(indent) else l for l in lines[i : j + 1]]
        if has_body:
            last = body[-1].rstrip()
            body[-1] = last[:-1].rstrip()
            if not body[-1]:
                body.pop()
        else:
            body[-1] = body[-1].rstrip().rstrip(";")
        text = "\n".join(body)
        if only is None or owner in only:
            items.append({
                "name": f"{owner}::{name}" if owner else name,
                "text": text,
                "lines": len(body),
                "summary": doc_summary(lines, i),
                "verified": in_verus,
                "has_ensures": bool(re.search(r"^\s*ensures\b", text, re.M)),
                "has_requires": bool(re.search(r"^\s*requires\b", text, re.M)),
                "file": path,
            })
        i = j + 1
    return items


def spec_definitions():
    defs = {}
    for p in sorted((ROOT / "src").rglob("*.rs")):
        rel = p.relative_to(ROOT).as_posix()
        for line in p.read_text().split("\n"):
            m = SPEC_FN.match(line)
            if m:
                kind = (m.group(1) or "").strip() or "private"
                defs.setdefault(m.group(2), set()).add((rel, kind))
    return defs


def one_line(text: str) -> str:
    return " ".join(text.split())


def render() -> str:
    out = []
    w = out.append
    w("# Verus contracts of the public API")
    w("")
    w("Generated by [`extract_contracts.py`](extract_contracts.py). Do not edit by hand:")
    w("`verification/verify.sh` fails if this file differs from what the script produces.")
    w("")
    w("This file is every public function of the crate with its body removed. What is left, the")
    w("signature and the `requires` and `ensures` clauses, is the statement Verus proves about that")
    w("function. The text is copied from the source, not paraphrased. To audit what the Rust code")
    w("is proved to do, read this file and [`src/spec.rs`](../src/spec.rs); you do not need the")
    w("function bodies.")
    w("")
    w("## How to read a contract")
    w("")
    w("| You see | Read it as |")
    w("| --- | --- |")
    w("| `requires P` | The caller must make `P` true. No public function of the crate has one; they appear only under \"Checked compositions\". |")
    w("| `ensures Q` | Verus proves `Q` holds whenever the function returns. Clauses separated by commas all hold. |")
    w("| `-> (out: T)` | `out` names the returned value inside `ensures`. |")
    w("| `old(self)`, `final(self)` | The value of `self` before the call, and after it. |")
    w("| `out is Ok`, `out->Ok_0` | The result is the `Ok` case; the value inside it. Likewise `Err`, `Some`, `None`. |")
    w("| `P ==> Q`, `P <==> Q` | If `P` then `Q`; `P` exactly when `Q`. |")
    w("| `&&& P` lines | All of the listed lines hold. `\\|\\|\\|` lines: at least one holds. |")
    w("| `forall\\|x: T\\| P`, `exists\\|x: T\\| P` | For all `x`; for some `x`. `#[trigger]` and `#![trigger ...]` are hints to the prover with no meaning. |")
    w("| `v@` | The mathematical value of `v`: a `Vec` or slice as a sequence. |")
    w("| `x as nat`, `x as int` | The number `x` as an unbounded integer. |")
    w("| `spec_...(...)`, `x.something_spec()` | A specification function: a mathematical definition, not executable code. The last section says where each is defined. |")
    w("")
    w("`spec_verify_proof(domain, proof) == Some(root)` is the central statement: the")
    w("specification of the verifier accepts `proof` and computes `root`. It is defined in")
    w("`src/spec.rs`.")
    w("")

    all_items = []
    for path, title, note, only in SECTIONS:
        items = extract(path, only)
        all_items += items
        full = [x for x in items if x["verified"] and x["has_ensures"] and x["lines"] > ACCESSOR_MAX_LINES]
        small = [x for x in items if x["verified"] and x["has_ensures"] and x["lines"] <= ACCESSOR_MAX_LINES]
        if not full and not small:
            continue
        w(f"## {title}")
        w("")
        w(f"Source: [`{path}`](../{path}). {note}".rstrip())
        w("")
        for x in full:
            w(f"### `{x['name']}`")
            w("")
            if x["summary"]:
                w(x["summary"])
                w("")
            w("```rust")
            w(x["text"])
            w("```")
            w("")
        if small:
            w("Short contracts:" if full else "All contracts here are short:")
            w("")
            w("| Function | Contract |")
            w("| --- | --- |")
            for x in small:
                text = one_line(x["text"])
                sig, _, ens = text.partition(" ensures ")
                w(f"| `{x['name']}` | `{sig.replace('|', chr(92) + '|')}` ensures `{ens.rstrip(',').replace('|', chr(92) + '|')}` |")
            w("")

    w("## Public functions with no contract")
    w("")
    w("Verus proves nothing about these. They are outside the `verus!` blocks (closure forms and")
    w("conveniences that call the verified functions) or state no `ensures`. Tests are the only")
    w("assurance for them.")
    w("")
    w("| Function | Source | Why |")
    w("| --- | --- | --- |")
    for x in all_items:
        if x["verified"] and x["has_ensures"]:
            continue
        why = "no `ensures` clause" if x["verified"] else "outside `verus!`"
        w(f"| `{x['name']}` | `{x['file']}` | {why} |")
    w("")

    defs = spec_definitions()
    used = set()
    for x in all_items:
        if x["verified"]:
            used |= {t for t in IDENT.findall(x["text"]) if t in defs}
    w("## Where the specification functions are defined")
    w("")
    w("Every specification function named in a contract above. An `open` function has a")
    w("definition you can read; a `closed` one is known to callers only through the `ensures` of")
    w("functions and lemmas about it; an `uninterp` one has no definition at all (the trusted")
    w("hash and signature functions).")
    w("")
    w("| Name | Kind | Defined in |")
    w("| --- | --- | --- |")
    for name in sorted(used):
        for rel, kind in sorted(defs[name]):
            w(f"| `{name}` | {kind} | `{rel}` |")
    w("")
    return "\n".join(out)


def main() -> int:
    text = render()
    if "--check" in sys.argv[1:]:
        if not OUT.exists() or OUT.read_text() != text:
            print("verification/CONTRACTS.md is out of date; run python3 verification/extract_contracts.py",
                  file=sys.stderr)
            return 1
        print("twinpeaks contracts file OK (CONTRACTS.md is current)")
        return 0
    OUT.write_text(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
