#!/usr/bin/env python3
"""compare.py THEORY_DIR LINE [LINE ...]: for ledger line i (1-based) compare my profile list with prof.profiles, both root rules, both orientations"""
import json, sys, time
sys.path.insert(0, sys.argv[1]); import climb, prof; from my_profiles import profiles, seqs
class Rec:
    """recorded bounds; for the three runs the ledger did not make, an unrecorded bound is taken from the star bound and deletion only"""
    def __init__(s, a): s.b = climb.Bounds(a)
    def __call__(s, m, n): return s.b(m, n)
L = [json.loads(l) for l in open(sys.argv[1] + "/implications.jsonl")]; bad = 0; T = lambda p: tuple(map(tuple, p)); lim = 25
for i in map(int, sys.argv[2:]):
    r = L[i - 1]; m, n, K = r["m"], r["n"], r["ub"] + 1; U = Rec(r["assumes"]); a, b = K - U(m - 1, n), K - U(m, n - 1)
    for mode in "dw":
        for side, z in (("r", (m, n, K, a, b)), ("c", (n, m, K, b, a))):
            try: th = [T(x) for x in prof.profiles(*z, U, mode, time.time() + lim)[1]]
            except prof.Late: print("line %d (%d,%d)@%d %s%s: theirs over %d s, skipped" % (i, m, n, K, side, mode, lim), flush=True); continue
            t0 = time.time(); me = profiles(*z, U, mode); norm = lambda P: {tuple(sorted((tuple(sorted(t, reverse=True)) for t in p), reverse=True)) for p in P}; A, B = norm(me), norm(th)
            used = side == r["side"] and mode == r["mode"]; led = norm([x["profile"] for x in r["profiles"]]) if used else None; bad += bool(A - B)
            print("line %d (%d,%d)@%d %s%s: mine %d theirs %d  only mine %d only theirs %d%s %.0fs" % (i, m, n, K, side, mode, len(A), len(B), len(A - B), len(B - A), "" if led is None else "  LEDGER RUN: %d, mine not in it %d" % (len(led), len(A - led)), time.time() - t0), *("\n   GAP? %s" % (p,) for p in list(sorted(A - B))[:3]), flush=True)
sys.exit(bad)
