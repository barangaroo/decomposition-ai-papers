#!/usr/bin/env python3
"""rerun.py THEORY_DIR hash LINE..   rebuild every CNF of the lines with THEORY_DIR/penc.py and compare the stored sha256
rerun.py THEORY_DIR solve LINE..  certify afresh every stored profile (their encoder at this commit, cadical + cake_lpr), 2 at a time; and any profile missing"""
import json, os, sys, hashlib, tempfile
from concurrent.futures import ProcessPoolExecutor
sys.path.insert(0, sys.argv[1]); import climb, penc, tenc, prof
L = [json.loads(l) for l in open(sys.argv[1] + "/implications.jsonl")]
climb.CAD, climb.CAKE = [os.path.abspath(os.path.dirname(os.path.abspath(__file__)) + "/../../../f42-work/bin/" + x) for x in ("cadical", "cake_lpr")]
class B:                       # the recorded assumptions only; any other lookup raises KeyError
    def __init__(s, a): s.d = {(x, y): v for x, y, v in a}
    def __call__(s, m, n): return 0 if min(m, n) <= 0 else s.d[min(m, n), max(m, n)]
def f(a):
    i, j, mode = a; r = L[i - 1]; m, n, K = r["m"], r["n"], r["ub"] + 1; U = B(r["assumes"]); x, y = K - U(m - 1, n), K - U(m, n - 1)
    z = (n, m, K, y, x) if r["side"] == "c" else (m, n, K, x, y); q = r["profiles"][j]; p = [tuple(t) for t in q["profile"]]; rows = tuple(q["rows"]) if "rows" in q else None
    top, cl = penc.build(*z, p, U, r["mode"], rows)
    if mode == "solve": c = climb.certify(top, cl, 600); return i, j, c.get("verdict", c["status"]), c["cnf_sha"] == q["cnf_sha"], c.get("proof_sha") == q["proof_sha"], c["seconds"]
    g = tempfile.mktemp(); tenc.write(g, top, cl); s = hashlib.sha256(open(g, "rb").read()).hexdigest(); os.remove(g); return i, j, s == q["cnf_sha"]
if __name__ == "__main__":
    J = [(i, j, sys.argv[2]) for i in map(int, sys.argv[3:]) for j in range(len(L[i - 1]["profiles"]))]
    with ProcessPoolExecutor(2) as e: R = list(e.map(f, J))
    for i in map(int, sys.argv[3:]):
        q = [x for x in R if x[0] == i]; r = L[i - 1]
        if sys.argv[2] == "hash": print("line %d (%d,%d)<=%d: %d of %d CNF hashes match" % (i, r["m"], r["n"], r["ub"], sum(x[2] for x in q), len(q)), flush=True)
        else: print("line %d (%d,%d)<=%d: %d of %d verified afresh; CNF hash same %d, proof hash same %d; %.0f s" % (i, r["m"], r["n"], r["ub"], sum(x[2] == "s VERIFIED UNSAT" for x in q), len(q), sum(x[3] for x in q), sum(x[4] for x in q), sum(x[5] for x in q)), [x[2] for x in q if x[2] != "s VERIFIED UNSAT"], flush=True)
