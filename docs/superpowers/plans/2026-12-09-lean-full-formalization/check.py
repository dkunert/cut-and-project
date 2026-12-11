#!/usr/bin/env python3
"""Checks for the plan `2026-12-09-lean-full-formalization.md`.

    check.py statements [SECTION ...]   every statement of the skeleton is in its Lean file,
                                        word for word and with the same docstring
                                        (default: sections whose file exists)
    check.py axioms [SECTION ...]       `#print axioms` for every theorem of the sections;
                                        only propext, Classical.choice, Quot.sound may occur
    check.py pins                       Basic.lean, Irrational.lean, Strip.lean are the pinned
                                        files (compared by line count and git blob hash)
    check.py final                      all of the above for all sections, and no escape hatch
                                        (sorry, admit, native_decide, axiom) in the new files

Pure standard library.  `axioms` and `final` need a finished `lake build`.
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
LEAN = ROOT / "Lean" / "CutAndProject"
SRC = LEAN / "CutAndProject"
SKELETON = HERE / "Skeleton.lean"

FILE_OF_SECTION = {
    "periods": "Periods.lean",
    "window_model": "Window.lean",
    "window_period": "Window.lean",
    "levels": "Levels.lean",
    "shifted": "Shifted.lean",
    "corollaries": "Corollaries.lean",
    "farey": "Farey.lean",
    "gap_defs": "GapValues.lean",
    "gap_core": "GapValues.lean",
    "gap_strip": "GapValues.lean",
    "remarks_a": "Remarks.lean",
    "remarks_b": "Remarks.lean",
    "euclidean": "Euclidean.lean",
    "dichotomy": "Dichotomy.lean",
    "examples": "Examples.lean",
}
# line count and git blob hash of the three pinned files: Strip.lean as at tag v1.13;
# Basic.lean and Irrational.lean as at tag v1.13 with four comment lines reworded on
# 2026-12-11 (Basic.lean 2273; Irrational.lean 28, 538, 542), no line added or removed
PINNED = {
    "Basic.lean": (2862, "01ff8e59e7f92bdfb1c91e688864c2efa549bf3e"),
    "Irrational.lean": (896, "6edb2bebe37d194f9525fc907d7123ac7322199e"),
    "Strip.lean": (863, "c60de394ee4bea9868ca9c4c466f480234306034"),
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
KEYWORD = re.compile(r"^(noncomputable )?(theorem|lemma|def|structure|instance)\b")
FORBIDDEN = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\b", re.MULTILINE)


def norm(text):
    return " ".join(text.split())


def parse_skeleton():
    """Returns {section: [(kind, qualified_name, text_to_find, docstring)]}."""
    sections, section, namespaces = {}, None, []
    lines = SKELETON.read_text(encoding="utf-8").split("\n")
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("-- @begin "):
            section = line.split()[2]
            sections[section] = []
        elif line.startswith("-- @end "):
            section = None
        elif line.startswith("namespace "):
            namespaces.append(line.split()[1])
        elif line.startswith("end ") and namespaces and line.split()[1] == namespaces[-1]:
            namespaces.pop()
        elif KEYWORD.match(line) and section is not None:
            j = i + 1
            while j < len(lines) and lines[j].strip() and not KEYWORD.match(lines[j]) \
                    and not lines[j].startswith(("/--", "-- @", "end ")):
                j += 1
            text = norm("\n".join(lines[i:j]))
            kind = KEYWORD.match(line).group(2)
            name = None if kind == "instance" else text.split()[2 if text.startswith("noncomputable") else 1]
            if text.endswith(":= sorry"):
                text = text[: -len("sorry")].rstrip()      # keep the final ":="
            qualified = None if name is None else ".".join(namespaces + [name])
            k = i
            if i > 0 and lines[i - 1].rstrip().endswith("-/"):
                k = i - 1
                while not lines[k].startswith("/--"):
                    k -= 1
            sections[section].append((kind, qualified, text, norm("\n".join(lines[k:i]))))
            i = j
            continue
        i += 1
    return sections


def wanted(sections, args, need_all):
    if args:
        unknown = [a for a in args if a not in sections]
        if unknown:
            sys.exit(f"unknown section(s): {unknown}; known: {list(sections)}")
        return args
    if need_all:
        return list(sections)
    return [s for s in sections if (SRC / FILE_OF_SECTION[s]).exists()]


def check_statements(sections, names):
    bad = 0
    for s in names:
        path = SRC / FILE_OF_SECTION[s]
        if not path.exists():
            print(f"MISSING FILE  {path.name}  (section {s})")
            bad += 1
            continue
        target = norm(path.read_text(encoding="utf-8"))
        missing = [q or text[:60] for _, q, text, _ in sections[s] if text not in target]
        for m in missing:
            print(f"STATEMENT DIFFERS OR MISSING  {path.name}  {m}")
        # the docstring directly above the statement must be the same in both places
        docdiff = []
        for _, q, text, doc in sections[s]:
            if text not in target:
                continue
            before = target[: target.index(text)].rstrip()
            if (doc and not before.endswith(doc)) or (not doc and before.endswith("-/")):
                docdiff.append(q or text[:60])
        for m in docdiff:
            print(f"DOCSTRING DIFFERS  {path.name}  {m}")
        bad += len(missing) + len(docdiff)
        good = len(sections[s]) - len(missing) - len(docdiff)
        print(f"statements  {s:14s} {good}/{len(sections[s])}")
    return bad


def check_axioms(sections, names):
    decls = [q for s in names for kind, q, _, _ in sections[s] if kind in ("theorem", "lemma")]
    src = "import CutAndProject\n" + "".join(f"#print axioms {q}\n" for q in decls)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write(src)
    run = subprocess.run(["lake", "env", "lean", f.name], cwd=LEAN, capture_output=True, text=True)
    out = run.stdout + run.stderr
    seen, bad = set(), 0
    for name, axioms in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", out, re.DOTALL):
        seen.add(name)
        extra = {a.strip() for a in axioms.split(",")} - ALLOWED_AXIOMS
        if extra:
            print(f"FORBIDDEN AXIOMS  {name}: {sorted(extra)}")
            bad += 1
    seen.update(re.findall(r"'(\S+)' does not depend on any axioms", out))
    for q in decls:
        if q not in seen:
            print(f"NOT FOUND  {q}")
            bad += 1
    if run.returncode != 0 and not bad:
        print(out)
        bad += 1
    print(f"axioms      {len(decls) - bad}/{len(decls)} declarations use standard axioms only")
    return bad


def check_pins():
    bad = 0
    for name, (count, blob) in PINNED.items():
        path = SRC / name
        # the hash of the bytes in the working tree, so a committed change is seen as well
        found = subprocess.run(["git", "hash-object", "--no-filters", str(path)], cwd=ROOT,
                               capture_output=True, text=True).stdout.strip()
        lines = len(path.read_text(encoding="utf-8").split("\n")) - 1
        ok = found == blob and lines == count
        print(f"pins        {name:16s} {'unchanged' if ok else 'CHANGED'} ({lines} lines)")
        bad += 0 if ok else 1
    return bad


def check_forbidden():
    bad = 0
    for name in sorted(set(FILE_OF_SECTION.values())):
        path = SRC / name
        if not path.exists():
            continue
        for m in FORBIDDEN.finditer(path.read_text(encoding="utf-8")):
            print(f"ESCAPE HATCH  {name}: {m.group(0).strip()}")
            bad += 1
    print(f"escape      {'none' if not bad else bad}")
    return bad


def main():
    if len(sys.argv) < 2 or sys.argv[1] not in ("statements", "axioms", "pins", "final"):
        sys.exit(__doc__)
    mode, args = sys.argv[1], sys.argv[2:]
    sections = parse_skeleton()
    bad = 0
    if mode in ("statements", "final"):
        bad += check_statements(sections, wanted(sections, args, mode == "final"))
    if mode in ("axioms", "final"):
        bad += check_axioms(sections, wanted(sections, args, mode == "final"))
    if mode in ("pins", "final"):
        bad += check_pins()
    if mode == "final":
        bad += check_forbidden()
    print("OK" if not bad else f"FAILED ({bad})")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
