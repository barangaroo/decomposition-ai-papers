#!/usr/bin/env python3
"""Regenerate the Lean data files from the published certificates and compare byte for byte.

Usage (from the archive root):  python3 tools/regen_check.py

It runs tools/export_kernel_cert.py on data/r5-124/certificate.json (124 colours) and
data/r6-320/certificate.json (320 colours, 8 vertex shards) into a temporary directory and
asserts that every generated file equals the file of the same name in lean/ChiLean/.
Exception, stated rather than hidden: lean/ChiLean/Kernel6Check.lean was split by hand into
more `decide +kernel` pieces (Kernel6HShard*.lean, Kernel6Sub.lean) after generation, so it is
not compared; its four theorem statements are the same as in the generated file, which the
script asserts. Exit code 0 only if all assertions hold. Standard library only.
"""
import re, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parent.parent
lean = root / "lean" / "ChiLean"
jobs = [("data/r5-124/certificate.json", "124", "Kernel5", []),
        ("data/r6-320/certificate.json", "320", "Kernel6", ["--shards", "3"])]
compared = 0
with tempfile.TemporaryDirectory() as td:
    for cert, k, pfx, extra in jobs:
        out = Path(td) / pfx
        out.mkdir()
        subprocess.run([sys.executable, str(root / "tools/export_kernel_cert.py"),
                        str(root / cert), k, pfx, str(out)] + extra, check=True)
        gen = sorted(out.glob("*.lean"))
        assert gen, f"exporter produced no files for {pfx}"
        for g in gen:
            ref = lean / g.name
            assert ref.exists(), f"missing {ref}"
            if g.name == "Kernel6Check.lean":
                stmts = lambda t: sorted(re.findall(r"theorem (kernel6_(?:header|verts|halfspaces|sublattice)_ok) : ([^\n]*?) :=?", t))
                a, b = stmts(g.read_text()), stmts(ref.read_text())
                assert len(a) == 4 and a == b, f"Kernel6Check statements differ: {a} vs {b}"
                print(f"statements match (hand-split file): {g.name}")
                continue
            assert g.read_bytes() == ref.read_bytes(), f"DIFFERS: {g.name}"
            print(f"identical: {g.name}")
            compared += 1
assert compared == 3 + 18, compared
print(f"REGEN OK: {compared} generated files identical; Kernel6Check statements identical")
