#!/usr/bin/env python3
"""maxcube.py: is each cube the finished CNF of the type plus K unit clauses, with all 2^K sign patterns of the same K variables?   run inside audit/lp-referee:  ref_cubes.py DIR m n e PAIR SIDE K [FIRST n types]"""
import itertools, json, sys
A = sys.argv; PK, SD, K = map(int, A[5:8]); lim = int(A[8]) if len(A) > 8 else 99; sys.argv = ["maxcube.py", *A[1:5], "x"]; ns = {"__name__": "aud", "__file__": __import__("os").path.abspath("maxcube.py")}; exec(open("maxcube.py").read().split("\nif __name__=='__main__':")[0], ns)
t = "_".join(A[2:5]); z = json.load(open("max_%s_%d_%d.json" % (t, PK, SD))); sat = {l.split(";")[0] for l in open("maxsat_%s_%d_%d.csv" % (t, PK, SD))}; T = [o[2] for o in z["order"] if o[4] is None and o[2] not in sat]; print("types without a CNF row:", T); bad = 0
for f in T[:lim]:
    ty = ns["pt"](f); base = ns["cnf2"](z["R"], z["C"], SD, len(ty), ty, int(A[4]))[0]; seen = set(); V = None
    for c in range(2 ** K):
        F = ns["cube"](z, SD, f, K, c)[0]; u = F.cl[len(base.cl):]; ok = F.nv == base.nv and F.cl[:len(base.cl)] == base.cl and len(u) == K and all(len(x) == 1 and 0 < abs(x[0]) <= base.nv for x in u); v = tuple(abs(x[0]) for x in u); V = V or v; bad += not ok or v != V or len(set(v)) != K; seen.add(tuple(x[0] > 0 for x in u))
    bad += seen != set(itertools.product((False, True), repeat=K)); print(f, "variables", V, "sign patterns", len(seen), "ok" if not bad else "WRONG", flush=True)
sys.exit(bad)
