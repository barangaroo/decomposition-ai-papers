#!/usr/bin/env python3
"""Regenerate the Lean data files from the published certificates and compare byte for byte.

Usage (from the archive root):  python3 tools/regen_check.py      (about 1.5 to 2.5 minutes on an Apple M5 Max; the 7D export takes most)

It runs tools/export_kernel_cert.py on data/r5-124/certificate.json (124 colours),
data/r6-320/certificate.json (320 colours, 8 vertex shards) and data/r7-832/certificate.json
(832 colours, 64 vertex shards) into a temporary directory and asserts that every generated file
equals the file of the same name in lean/ChiLean/. Then it runs tools/gen_kernel7_split_shards.py
(--hdepth 8 --hfiles 48 --sfiles 24) on the generated Kernel7Data.lean and asserts that the
halfspace and sublattice shard files it writes (Kernel7HShard*, Kernel7HAll, Kernel7Sub0..23,
Kernel7SubAll) equal those in lean/ChiLean/.
Exceptions, stated rather than hidden: Kernel6Check.lean and Kernel7Check.lean were changed after
generation so that their halfspace and sublattice checks use the split files, and
Kernel7SubDefs.lean was written by hand; for the two Check files the script asserts that their four
theorem statements are the same as in the generated file. Exit code 0 only if all assertions hold.
Standard library only.
"""
import re, shutil, subprocess, sys, tempfile
from pathlib import Path
if not __debug__:
    sys.exit("Verification requires assertions (do not run with python -O)")

root = Path(__file__).resolve().parent.parent
lean = root / "lean" / "ChiLean"
jobs = [("data/r5-124/certificate.json", "124", "Kernel5", []),
        ("data/r6-320/certificate.json", "320", "Kernel6", ["--shards", "3"]),
        ("data/r7-832/certificate.json", "832", "Kernel7", ["--shards", "6"])]
HAND = {"Kernel6Check.lean": "kernel6", "Kernel7Check.lean": "kernel7"}
compared = 0


def same(g, ref):
    global compared
    assert ref.exists(), f"missing {ref}"
    assert g.read_bytes() == ref.read_bytes(), f"DIFFERS: {g.name}"
    compared += 1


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
            if g.name in HAND:
                p = HAND[g.name]
                stmts = lambda t: sorted(re.findall(rf"theorem ({p}_(?:header|verts|halfspaces|sublattice)_ok) : ([^\n]*?) :=?", t))
                a, b = stmts(g.read_text()), stmts(ref.read_text())
                assert len(a) == 4 and a == b, f"{g.name} statements differ: {a} vs {b}"
                print(f"statements match (split after generation): {g.name}")
                continue
            same(g, ref)
        print(f"{pfx}: {len(gen)} files generated")
    # 7D halfspace and sublattice shards, from the regenerated Kernel7Data.lean.
    sh = Path(td) / "split"
    (sh / "ChiLean").mkdir(parents=True)
    (sh / "tools").mkdir()
    shutil.copy(Path(td) / "Kernel7" / "Kernel7Data.lean", sh / "ChiLean")
    shutil.copy(root / "tools/gen_kernel7_split_shards.py", sh / "tools")
    subprocess.run([sys.executable, str(sh / "tools/gen_kernel7_split_shards.py"),
                    "--hdepth", "8", "--hfiles", "48", "--sfiles", "24"], check=True)
    gen = sorted(g for g in (sh / "ChiLean").glob("*.lean") if g.name != "Kernel7Data.lean")
    assert len(gen) == 48 + 1 + 24 + 1, len(gen)
    for g in gen:
        same(g, lean / g.name)
    print(f"Kernel7 split: {len(gen)} files generated")
expected = 3 + 18 + 130 + 74
assert compared == expected, (compared, expected)
print(f"REGEN OK: {compared} generated files identical; Kernel6Check and Kernel7Check statements identical")
