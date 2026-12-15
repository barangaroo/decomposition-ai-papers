#!/usr/bin/env python3
"""Scan the Lean sources of this archive for forbidden tokens outside comments.

The challenge file Hadwiger3DC7Challenge.lean contains statements with `sorry`
by design and is excluded; every other .lean file under lean/ is scanned.
Exits with status 1 if any forbidden token is found.
"""
import pathlib, re, sys

root = pathlib.Path(__file__).resolve().parent.parent / "lean"
forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b")
files = sorted(p for p in root.rglob("*.lean") if ".lake" not in p.parts and p.name != "Hadwiger3DC7Challenge.lean")
bad = []
for p in files:
    text = p.read_text(encoding="utf-8")
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)   # block and doc comments
    text = re.sub(r"--[^\n]*", "", text)               # line comments
    text = re.sub(r'"(?:[^"\\]|\\.)*"', '""', text)     # string literals
    hits = sorted(set(forbidden.findall(text)))
    if hits:
        bad.append((p.relative_to(root.parent), hits))
assert len(files) >= 20, f"expected at least 20 Lean files, found {len(files)}"
for p, hits in bad:
    print(f"FORBIDDEN {hits} in {p}")
assert not bad, "forbidden tokens found"
print(f"Scanned {len(files)} Lean files (challenge file excluded): no sorry/admit/axiom/native_decide/implemented_by/extern/unsafe outside comments.")
