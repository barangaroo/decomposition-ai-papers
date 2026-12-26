#!/usr/bin/env python3
"""Attacks on the step-Q route of adapters.audit_split and on g8-c's maxlive.py: pair 2 of (28,29) at 99 edges.   selftest_live.py AUDIT_CHECKOUT INPUTS.csv
AUDIT_CHECKOUT: root of a checkout with research/campaign/audit (with maxlive.py, maxlive_28_29_99_2.* and maxsat_28_29_99_2_* in lp-referee) and research/results; INPUTS.csv: assumes_28_29.csv"""
import json, os, shutil, sys, tempfile
import adapters as A
W, I = map(os.path.abspath, sys.argv[1:3]); C = "/research/campaign/"; L = C + "audit/lp-referee/"; T = "28_29_99"; bad = 0
G = json.load(open(W + L + "gaps_%s.json" % T)); P = lambda s: tuple(sorted(A.collections.Counter(s).items())); K = (P(G[2][0]), P(G[2][1])); M, V = "maxlive_%s_2.json" % T, "maxlive_%s_2.csv" % T; J0 = json.load(open(W + L + M)); q0 = next(x for x in J0["steps"] if x[2] == "Q")
def js(f):
    def g(p):
        z = json.load(open(p)); a = json.dumps(z); f(z["steps"], z); assert json.dumps(z) != a; json.dump(z, open(p, "w"))
    return g
def tx(f):
    def g(p): s = open(p).read(); u = f(s); assert u != s; open(p, "w").write(u)
    return g
ix = lambda s, k, n=0: [i for i, x in enumerate(s) if x[2] == k][n]
mine = lambda l: l.split(";")[:3] == [q0[0], q0[1], str(q0[3][0])]
def row(i, new): return lambda s: "\n".join(";".join(new if j == i else x for j, x in enumerate(l.split(";"))) if mine(l) else l for l in s.split("\n"))
def state(d): return lambda s, z: s[ix(s, "Q")][3].__setitem__(0, q0[3][0] + d)
def both(p):                                                              # an earlier state in the step and in its row: the hash of the CNF must differ
    js(state(-1))(p); tx(row(2, str(q0[3][0] - 1)))(p.replace(".json", ".csv"))
for name, f, ed in (("undamaged", None, None), ("step Q removed", M, js(lambda s, z: s.pop(ix(s, "Q")))), ("step Q first", M, js(lambda s, z: s.insert(0, s.pop(ix(s, "Q"))))), ("later state named", M, js(state(1))), ("earlier state in step and row", M, both), ("step Q called S", M, js(lambda s, z: s[ix(s, "Q")].__setitem__(2, "S"))), ("unknown kind of step", M, js(lambda s, z: s[ix(s, "Q")].__setitem__(2, "X"))),
                    ("LP step before Q removed", M, js(lambda s, z: s.pop(ix(s[:ix(s, "Q")], "P", -1)))), ("last step removed", M, js(lambda s, z: s.pop())), ("row of Q removed", V, tx(lambda s: "\n".join(l for l in s.split("\n") if not mine(l)))), ("verdict of Q changed", V, tx(row(6, "UNKNOWN"))), ("CNF hash of Q changed", V, tx(row(3, "a" * 64))), ("empty proof for Q", V, tx(row(4, A.EMPTY))), ("input weakened by one", "IN", tx(lambda s: s.replace("26,29,93", "26,29,94")))):
    t = tempfile.mkdtemp(); shutil.copytree(W + C + "audit", t + C + "audit"); shutil.copytree(W + "/research/results", t + "/research/results"); os.mkdir(t + "/d"); shutil.copy(I, t + "/d/minimal_28_29.csv")
    if f: ed(t + "/d/minimal_28_29.csv" if f == "IN" else t + L + f)
    with A.traced(): R, files, nc = A.audit_split(t, t + "/d/", T, {K})
    ok = R == {K: "live types"} and nc == sum(x[2] in "SQ" for x in J0["steps"]) if not f else K not in R; bad += not ok; print("%-32s %s" % (name, "ok" if ok else "MISSED"), len(R), nc, flush=True); shutil.rmtree(t)
sys.exit(bad)
