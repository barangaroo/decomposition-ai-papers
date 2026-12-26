#!/usr/bin/env python3
"""Girth-10 cells new in version 3, checked on a temporary copy of version3/girth10.
usage: g10_version3.py PROOFS_DIR [--jobs N] [CELL ...]     CELL: 26_26 26_29 27_28 27_30 29_30 27_31   (default: all)
For the first five the independent checker g10-theory/referee_check.py runs in its modes `cell` (own configuration lists, order of the
refutations, live sets, integer certificate) and `sha` (every formula regenerated and compared with its hash).  For (27,31) the program
g10-e/scan/verify2731.py runs.  Needs networkx and a GNU C++ compiler called g++.  Last line: ALL NEW GIRTH-10 CELLS PASS (N cells)"""
import sys
if not __debug__: sys.exit("This checker relies on assert statements; run it without python -O.")
import json, os, shutil, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor
VALUE = {"26_26": 71, "26_29": 76, "27_28": 76, "27_30": 80, "29_30": 83, "27_31": 81}
RUN = """import multiprocessing as m, runpy, sys
if sys.platform == 'darwin': m.set_start_method('fork')
sys.path.insert(0, 'g10-e/scan'); sys.argv = sys.argv[1:]; runpy.run_path(sys.argv[0], run_name='__main__')"""
def main():
    a = sys.argv[1:]; jobs = 4
    if "--jobs" in a: i = a.index("--jobs"); jobs = int(a[i + 1]); del a[i:i + 2]
    D = os.path.abspath(a[0]); want = a[1:] or list(VALUE); assert set(want) <= set(VALUE), want
    W = tempfile.mkdtemp(); shutil.copytree(os.path.join(D, "version3", "girth10", "research"), W + "/research")
    C = W + "/research/campaign"; T = C + "/g10-theory"; env = dict(os.environ, REFWORK=W + "/ref"); os.mkdir(W + "/ref"); env.pop("PYTHONOPTIMIZE", None)
    G = lambda d, o, s: subprocess.run(["g++", "-O2", "-std=c++17", "-o", o, s], cwd=d, check=True)
    G(T, "enc", "enc.cpp"); G(C + "/g10-plan", "enc", "th_enc.cpp"); G(C + "/g10-plan", "pair_enc", "pair_enc.cpp")
    subprocess.run([sys.executable, "-c", "import referee_check as r; r.enum_bin()"], cwd=T, env=env, check=True)     # compiled once, before the cells run in parallel
    def cell(c):
        f = "cells/%s.json" % c; assert json.load(open(T + "/" + f))["ex"] == VALUE[c]; ok = True; out = []
        for mode in ("cell", "sha"):
            r = subprocess.run([sys.executable, "referee_check.py", mode, f], cwd=T, env=env, capture_output=True, text=True); l = r.stdout.strip().splitlines(); out += l
            last = l[-1].strip() if l else ""
            ok = ok and r.returncode == 0 and (last.startswith("OK") if mode == "cell" else "CNF hashes reproduced" in last and "mismatch" not in last.lower())
            if r.returncode: out.append(r.stderr[-600:])
        return c, ok, out
    def profiles():
        r = subprocess.run([sys.executable, "-c", RUN, "g10-e/scan/verify2731.py", C + "/g10-plan", W + "/ref/v", "--jobs=%d" % jobs], cwd=C, env=env, capture_output=True, text=True)
        l = r.stdout.strip().splitlines()
        return "27_31", r.returncode == 0 and bool(l) and l[-1].startswith("RESULT: ex(27,31) <= 81"), l + ([r.stderr[-600:]] if r.returncode else [])
    bad = []
    try:
        order = [c for c in ("26_26", "27_28") if c in want] + [c for c in want if c not in ("26_26", "27_28", "27_31")]
        with ThreadPoolExecutor(max(1, jobs)) as X: res = list(X.map(cell, order))
        if "27_31" in want: res.append(profiles())
        for c, ok, out in res:
            print("== ex(%s) <= %d: %s" % (c.replace("_", ","), VALUE[c], "PASS" if ok else "FAIL")); print("\n".join("   " + x.rstrip() for x in out), flush=True)
            if not ok: bad.append(c)
    finally: shutil.rmtree(W, ignore_errors=True)
    assert not bad, "failed: %s" % bad
    print("ALL NEW GIRTH-10 CELLS PASS (%d cells)" % len(want))
if __name__ == "__main__": main()
