#!/usr/bin/env python3
"""Second half of the largest-root method: the LP certificates.    ref_maxlp.py AUDITDIR STATUS.csv SEED COUNT
For the degree pair of a real graph, with proved bounds for all smaller cells: maxroot.py is run on both sides.  The largest type that occurs in the graph must be left without certificate, since a certificate would prove that the graph
does not exist.  Then maxcheck.py must not pass (there are no CNF rows).  Graphs and types: own code of ref_maxsat.py."""
import collections, json, os, subprocess, sys, tempfile, shutil
AD, ST, seed, count = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3], int(sys.argv[4]); sys.argv = ["x", AD, ST, seed, "0"]; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import ref_maxsat as Q
st = collections.Counter(); bad = collections.Counter(); w = tempfile.mkdtemp(dir=AD + "/.."); L = w + "/x"; shutil.copytree(AD + "/lp-referee", L, ignore=shutil.ignore_patterns("*.gz", "*.csv", "*.txt", "max_*")); [os.path.exists(w + "/" + f) or os.symlink(AD + "/" + f, w + "/" + f) for f in os.listdir(AD) if f.endswith(".py")]
K0 = [c for c in Q.CERT if any(s in c for s in ("_m27_n27_", "_m26_n27_", "_m24_n26_", "_m21_n21_", "_m15_n15_"))]; done = 0
while done < count:
    big = 27 if K0 else 20; R, n = Q.g6(K0.pop()) if K0 else Q.sample(); m = len(R)                    # random graphs up to 20: beyond, one graph can take ten minutes
    if min(m, n) < 8 or max(m, n) > big: continue
    K = Q.cols(R, n)
    if min(map(len, R + K)) < 2: continue                                   # a type is written with at least one other vertex per neighbour, so the format needs degrees >= 2; the cells it is used for have them
    e = sum(map(len, R)); r, c = sorted(map(len, R)), sorted(map(len, K)); Q.module(m, n, e); done += 1; t = "%d_%d_%d" % (m, n, e); json.dump([[r, c]], open(L + "/gaps_%s.json" % t, "w"))
    for side, (A, Z) in enumerate(((R, K), (K, R))):
        a = [Q.tmp, str(m), str(n), str(e), "0", str(side)]; p = subprocess.run([sys.executable, "maxroot.py", *a], cwd=L, capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=AD))
        if p.returncode: print(p.stderr[-600:]); sys.exit(1)
        z = json.load(open(L + "/max_%s_0_%d.json" % (t, side))); fm = lambda T: " ".join("%d:%s" % (k, ".".join(map(str, q))) for k, q in T); pos = {(o[1], o[2]): i for i, o in enumerate(z["order"])}
        i = max(pos[len(A[v]), fm(Q.typ(A, Z, v))] for v in range(len(A))); st["sides"] += 1; st["types"] += len(pos); st["types excluded by LP"] += sum(o[4] is not None for o in z["order"]); bad["certificate against a real graph"] += z["order"][i][4] is not None
        x = subprocess.run([sys.executable, "maxcheck.py", *a], cwd=L, capture_output=True, text=True, env=dict(os.environ, PYTHONPATH=AD)).stdout; bad["maxcheck passes a real graph"] += "PASS" in x; bad["maxcheck gives no answer"] += "FAIL" not in x; print(t, side, len(pos), flush=True)
shutil.rmtree(w, ignore_errors=True); print("seed", seed, "graphs", done, dict(st)); print("FAILURES", {k: v for k, v in bad.items() if v})
