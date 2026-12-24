#!/usr/bin/env python3
"""Attacks on the "Ties" route of adapters.audit_split and on the audit thread's maxties.py: pair 4 of (27,27) at 92 edges.   selftest_ties.py AUDIT_CHECKOUT INPUTS.csv
AUDIT_CHECKOUT: root of a checkout with research/campaign/audit and research/results; INPUTS.csv: g10-c's assumes_27_27.csv"""
import gzip, json, os, re, shutil, sys, tempfile
import adapters as A
W, I = map(os.path.abspath, sys.argv[1:3]); C = "/research/campaign/"; L = C + "audit/lp-referee/"; T = "27_27_92"; bad = 0
G = json.load(open(W + L + "gaps_%s.json" % T)); P = lambda s: tuple(sorted(A.collections.Counter(s).items())); PAIRS = {(P(r), P(c)) for r, c in G}; TIE = (P(G[4][0]), P(G[4][1])); M, Q = "maxties_%s_4.json" % T, "maxsat_%s_4_0.csv" % T
def js(f):
    def g(p):
        z = json.load(open(p)); a = json.dumps(z); f(z); assert json.dumps(z) != a; json.dump(z, open(p, "w"))
    return g
def tx(f):
    def g(p): s = open(p).read(); u = f(s); assert u != s; open(p, "w").write(u)
    return g
ix = lambda z, k, n=0: [i for i, s in enumerate(z["steps"]) if s[1] == k][n]
def early(z): s = z["steps"]; s.insert(0, s.pop(ix(z, "S", -1)))                        # last CNF step first: not a largest type then
def firstp(z): s = z["steps"]; s.insert(0, s.pop(ix(z, "P", -1)))                       # last LP step first: its certificate needs the earlier removals
def neg(z): q = next(x for s in z["steps"] if s[1] == "P" for x in s[2] if x[0][0] in ("two", "three") and x[1]); q[1] = -q[1]
first = json.load(gzip.open(W + L + M + ".gz")); used = [s[0] for s in first["steps"] if s[1] == "S"][3]
def row(i, new): return lambda s: "\n".join(";".join(new if j == i else x for j, x in enumerate(l.split(";"))) if l.startswith(used + ";") else l for l in s.split("\n"))
for name, f, ed in (("undamaged", None, None), ("LP step removed", M, js(lambda z: z["steps"].pop(ix(z, "P", 5)))), ("last step removed", M, js(lambda z: z["steps"].pop())), ("CNF step removed", M, js(lambda z: z["steps"].pop(ix(z, "S", 2)))), ("CNF step before its turn", M, js(early)),
                    ("LP step before its turn", M, js(firstp)), ("certificate set to zero", M, js(lambda z: z["steps"][ix(z, "P")].__setitem__(2, []))), ("negative multiplier", M, js(neg)), ("LP step declared CNF step", M, js(lambda z: z["steps"][ix(z, "P")].__setitem__(1, "S"))),
                    ("R and C of pair 0", M, js(lambda z: z.update(R=G[0][0], C=G[0][1]))), ("step twice", M, js(lambda z: z["steps"].insert(9, z["steps"][3]))), ("CNF row removed", Q, tx(lambda s: "\n".join(l for l in s.split("\n") if not l.startswith(used + ";")))), ("CNF verdict changed", Q, tx(row(4, "UNKNOWN"))),
                    ("CNF hash changed", Q, tx(row(1, "a" * 64))), ("proof hash blank", Q, tx(row(2, ""))), ("proof hash of the empty file", Q, tx(row(2, A.EMPTY))), ("input weakened by one", "IN", tx(lambda s: s.replace("26,27,89", "26,27,90")))):
    t = tempfile.mkdtemp(); shutil.copytree(W + C + "audit", t + C + "audit"); shutil.copytree(W + "/research/results", t + "/research/results"); os.mkdir(t + "/d"); shutil.copy(I, t + "/d/minimal_27_27.csv")
    for x in os.listdir(t + L):
        if re.match(r"max(ties)?_%s_.*\.json\.gz$" % T, x): open(t + L + x[:-3], "wb").write(gzip.open(t + L + x).read())
    if f: ed(t + "/d/minimal_27_27.csv" if f == "IN" else t + L + f)
    with A.traced(): R, files, nc = A.audit_split(t, t + "/d/", T, PAIRS if not f else {TIE})
    ok = set(R) == PAIRS and nc == 33 if not f else TIE not in R; bad += not ok; print("%-32s %s" % (name, "ok" if ok else "MISSED"), len(R), nc, flush=True); shutil.rmtree(t)
sys.exit(bad)
