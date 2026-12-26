#!/usr/bin/env python3
"""Real graphs against step P of maxties.py.    ref_tiesplant.py AUDITDIR STATUS.csv SEED COUNT
Square girth-8 graphs whose row degrees and column degrees are the same multiset, proved bounds for all smaller cells, no CNF rows: maxties.py may drop types, but never the type of a row or of a column of the graph, and must end OPEN."""
import collections, json, os, shutil, subprocess, sys, tempfile
AD, ST, seed, count = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4]); sys.argv = ["x", AD, ST, seed, "0"]; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import ref_maxsat as Q
st = collections.Counter(); bad = collections.Counter(); w = tempfile.mkdtemp(dir=AD + "/.."); L = w + "/x"; shutil.copytree(AD + "/lp-referee", L, ignore=shutil.ignore_patterns("*.gz", "*.csv", "*.txt", "max_*", "gaps_*")); [os.path.exists(w + "/" + f) or os.symlink(AD + "/" + f, w + "/" + f) for f in os.listdir(AD) if f.endswith(".py")]
K0 = [Q.g6(c) for c in Q.CERT]; tries = 0
while st["graphs"] < count and tries < 200000:
    tries += 1; R, n = K0.pop() if K0 else Q.sample(); m = len(R)
    if m != n or not 8 <= m <= 27: continue
    K = Q.cols(R, n); r, c = sorted(map(len, R)), sorted(map(len, K)); e = sum(r)
    if r != c or r[0] < 2: continue
    Q.module(n, n, e); t = "%d_%d_%d" % (n, n, e); st["graphs"] += 1; json.dump([[r, c]], open(L + "/gaps_%s.json" % t, "w")); env = dict(os.environ, PYTHONPATH=AD)
    json.dump(dict(R=r, C=c, side=0, order=[]), open(L + "/max_%s_0_0.json" % t, "w")); open(L + "/maxsat_%s_0_0.csv" % t, "w").close()
    p = subprocess.run([sys.executable, "maxties.py", Q.tmp, str(n), str(e), "0"], cwd=L, capture_output=True, text=True, env=env)
    if p.returncode: print(p.stderr[-600:]); sys.exit(1)
    z = json.load(open(L + "/maxties_%s_0.json" % t)); fm = lambda T: " ".join("%d:%s" % (k, ".".join(map(str, q))) for k, q in T); real = {fm(Q.typ(A, Z, v)) for A, Z in ((R, K), (K, R)) for v in range(n)}
    st["types"] += len(z["left"]) + len(z["steps"]); st["dropped by LP"] += len(z["steps"]); st["types of the graphs"] += len(real); bad["type of a real graph dropped"] += len(real - set(z["left"])); bad["PASS"] += "PASS" in p.stdout
    q = subprocess.run([sys.executable, "maxties.py", Q.tmp, str(n), str(e), "0", "check"], cwd=L, capture_output=True, text=True, env=env); bad["replay differs"] += "OPEN" not in q.stdout
    print(t, len(z["steps"]), len(z["left"]), len(real), flush=True)
shutil.rmtree(w); print("seed", seed, dict(st)); print("FAILURES", {k: v for k, v in bad.items() if v})
