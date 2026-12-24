#!/usr/bin/env python3
"""Run the independent checker of the girth-10 cells on every cell of the list and on the ten auxiliary cells of Table 6 of the paper
(modes `cell` and, where the cell has its own refutations, `sha`).  usage: g10_cells.py PROOFS_DIR        PROOFS_DIR = the folder that holds research/ and values.csv
Needs a GNU C++ compiler as `g++` on PATH.  Prints one line per cell and, last, ALL GIRTH-10 CELLS PASS (33 cells) or a list of failures."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv, os, subprocess, sys, tempfile
D = os.path.abspath(sys.argv[1]); T = os.path.join(D, "research", "campaign", "g10-theory")
env = dict(os.environ, REFWORK=tempfile.mkdtemp()); env.pop("PYTHONOPTIMIZE", None)
cells = sorted({r["checker"].split()[-1] for r in csv.DictReader(open(os.path.join(D, "values.csv"))) if r["checker"].startswith("g10-theory/referee_check.py cell ")})
AUX = ('cells/20_20.json', 'cells/20_22.json', 'cells/21_21.json', 'cells/21_31.json', 'cells/23_24.json', 'cells/23_29.json', 'cells/24_28.json', 'cells/25_25.json', 'cells/25_30.json', 'cells/26_30.json')   # the auxiliary cells of Table 6 of the paper, proved by the configuration method
cells += [c for c in AUX if c not in cells]
bad = []
for c in cells:
    r = subprocess.run([sys.executable, "referee_check.py", "cell", c], cwd=T, env=env, capture_output=True, text=True)
    out = r.stdout.strip().splitlines(); last = out[-1] if out else ""
    bybounds = any("by bounds" in l for l in out)
    ok = r.returncode == 0 and (bybounds or last.strip().startswith("OK"))
    msg = "cell %-22s %s" % (c, "by bounds" if bybounds else last.strip())
    if ok and not bybounds:
        s = subprocess.run([sys.executable, "referee_check.py", "sha", c], cwd=T, env=env, capture_output=True, text=True)
        sl = s.stdout.strip().splitlines(); sl = sl[-1] if sl else ""
        ok = s.returncode == 0 and "CNF hashes reproduced" in sl and "mismatch" not in sl.lower()
        msg += " | " + sl.strip()
    print(("PASS " if ok else "FAIL ") + msg, flush=True)
    if not ok: bad.append(c); print(r.stderr[-800:])
print("ALL GIRTH-10 CELLS PASS (%d cells)" % len(cells) if not bad else "FAILED: " + " ".join(bad))
sys.exit(1 if bad else 0)
