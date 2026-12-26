#!/usr/bin/env python3
"""Attack g8-b's coverage.py through its lemma files.   cov_attack.py G8B ZARDATA [JOBS]
G8B: a checkout's research/campaign/g8-b;  ZARDATA: folder with the reviewed code (88d2be5) and pairs_*.txt.  Every change must end in anything but COVERAGE PASS."""
import os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
G, Z = map(os.path.abspath, sys.argv[1:3]); s = lambda a, b: (lambda t: t.replace(a, b, 1)); A, B = (23, 28, 85), (24, 27, 85); T, P = "lemma_types_23_28_85.csv", "lemma_pairs_24_27_85.csv"
C = [("undamaged (23,28)", A, None, None), ("undamaged (24,27)", B, None, None), ("type: file removed", A, T, None), ("type: other pair index", A, T, s("\n6,", "\n3,")), ("type: side row", A, T, s(",col,", ",row,")), ("type: side misspelt", A, T, s(",col,", ",Col,")), ("type: root degree 3", A, T, s(",4,3:3.3", ",3,3:3.3")),
     ("type: another type", A, T, s("3:3.3 3:3.3 3:3.3 3:3.3", "3:3.3 3:3.3 3:3.3 4:3.3.3")), ("type: one leaf fewer", A, T, s("3:3.3 3:3.3 3:3.3 3:3.3", "3:3.3 3:3.3 3:3.3")), ("type: also in the ledger", A, T, lambda t: t + t.splitlines()[1] + "\n"),
     ("pair: file removed", B, P, None), ("pair: rows and columns exchanged", B, P, s('"4x13,3x11","4x4,3x23"', '"4x4,3x23","4x13,3x11"')), ("pair: other rows", B, P, s("4x13,3x11", "4x12,3x12")), ("pair: other order of degrees", B, P, s("4x13,3x11", "3x11,4x13"))]
def go(c):
    name, (m, n, e), f, ed = c; t = tempfile.mkdtemp(dir=os.path.dirname(G)); shutil.copytree(G + "/lp", t + "/lp"); shutil.copytree(G + "/conditional", t + "/conditional"); [shutil.copy(G + "/" + x, t) for x in ("encode_loc.py", "encode_type.py")]
    if f and ed: x = open(t + "/lp/" + f).read(); y = ed(x); assert x != y, name; open(t + "/lp/" + f, "w").write(y)
    elif f: os.remove(t + "/lp/" + f)
    r = subprocess.run([sys.executable, "coverage.py", *map(str, (m, n, e))], cwd=t + "/lp", capture_output=True, text=True, env=dict(os.environ, ZAR=Z, NOTABLE="1", G8BOUNDS=t + "/lp/minimal_%d_%d.csv" % (m, n))); shutil.rmtree(t)
    return name, (r.stdout.strip().splitlines() or [""])[-1] == "COVERAGE PASS", ((r.stdout if "COVERAGE" in r.stdout else r.stderr).strip().splitlines() or [""])[-1][:90]
bad = 0
with ThreadPoolExecutor(int(sys.argv[3]) if len(sys.argv) > 3 else 2) as ex:
    for name, ok, l in ex.map(go, C): w = ok != name.startswith("undamaged"); bad += w; print("%-36s %-7s %s" % (name, "MISSED" if w else "ok", l), flush=True)
sys.exit(bad)
