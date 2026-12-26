#!/usr/bin/env python3
"""Attacks on the "Two sets" route of adapters.audit_split and on maxtwo.py: pair 1 of (27,27) at 92 edges (R and C different, 13 CNFs).   selftest_two.py AUDIT_CHECKOUT INPUTS.csv
AUDIT_CHECKOUT: root of a checkout with research/campaign/audit and research/results; INPUTS.csv: g10-c's assumes_27_27.csv.  The proof is made here by maxtwo.py from the audit's ledgers; the plain route (max_*.json) is taken away, so only this route can close the pair."""
import gzip, json, os, re, shutil, subprocess, sys, tempfile
import adapters as A
W, I = map(os.path.abspath, sys.argv[1:3]); C = "/research/campaign/"; L = C + "audit/lp-referee/"; T = "27_27_92"; bad = 0
G = json.load(open(W + L + "gaps_%s.json" % T)); P = lambda s: tuple(sorted(A.collections.Counter(s).items())); K = (P(G[1][0]), P(G[1][1])); M, Q = "maxtwo_%s_1.json" % T, "maxsat_%s_1_1.csv" % T
base = tempfile.mkdtemp(); shutil.copytree(W + C + "audit", base + C + "audit"); shutil.copytree(W + "/research/results", base + "/research/results"); os.mkdir(base + "/d"); shutil.copy(I, base + "/d/minimal_27_27.csv")
r = subprocess.run([sys.executable, "maxtwo.py", base + "/d", "27", "27", "92", "1"], cwd=base + L, capture_output=True, text=True); print(r.stdout.strip() or r.stderr[-300:], flush=True); J0 = json.load(open(base + L + M)); [os.remove(base + L + x) for x in os.listdir(base + L) if re.match(r"max(ties)?_%s_" % T, x)]
def js(f):
    def g(p):
        z = json.load(open(p)); a = json.dumps(z); f(z["steps"], z); assert json.dumps(z) != a; json.dump(z, open(p, "w"))
    return g
def tx(f):
    def g(p): s = open(p).read(); u = f(s); assert u != s; open(p, "w").write(u)
    return g
ix = lambda s, k, n=0: [i for i, x in enumerate(s) if x[2] == k][n]; used = [x[1] for x in J0["steps"] if x[2] == "S"][3]
def other(s, z): x = s[ix(s, "S")]; x[0] = "row" if x[0] == "col" else "col"
def neg(s, z): q = next(x for y in s if y[2] == "P" for x in y[3] if x[0][0] in ("two", "three") and x[1]); q[1] = -q[1]
def row(i, new): return lambda s: "\n".join(";".join(new if j == i else x for j, x in enumerate(l.split(";"))) if l.startswith(used + ";") else l for l in s.split("\n"))
for name, f, ed in (("undamaged", None, None), ("LP step removed", M, js(lambda s, z: s.pop(ix(s, "P", 3)))), ("last step removed", M, js(lambda s, z: s.pop())), ("CNF step removed", M, js(lambda s, z: s.pop(ix(s, "S", 2)))), ("CNF step before its turn", M, js(lambda s, z: s.insert(0, s.pop(ix(s, "S", -1))))), ("CNF step on the other side", M, js(other)),
                    ("LP step before its turn", M, js(lambda s, z: s.insert(0, s.pop(ix(s, "P", -1))))), ("certificate set to zero", M, js(lambda s, z: s[ix(s, "P")].__setitem__(3, []))), ("negative multiplier", M, js(neg)), ("LP step declared CNF step", M, js(lambda s, z: s[ix(s, "P")].__setitem__(2, "S"))), ("R and C exchanged", M, js(lambda s, z: z.update(R=z["C"], C=z["R"]))), ("CNF row removed", Q, tx(lambda s: "\n".join(l for l in s.split("\n") if not l.startswith(used + ";")))),
                    ("CNF verdict changed", Q, tx(row(4, "UNKNOWN"))), ("CNF hash changed", Q, tx(row(1, "a" * 64))), ("proof hash of the empty file", Q, tx(row(2, A.EMPTY))), ("input weakened by one", "IN", tx(lambda s: s.replace("26,27,89", "26,27,90")))):
    t = tempfile.mkdtemp(); shutil.copytree(base, t, dirs_exist_ok=True)
    if f: ed(t + "/d/minimal_27_27.csv" if f == "IN" else t + L + f)
    with A.traced(): R, files, nc = A.audit_split(t, t + "/d/", T, {K})
    ok = R == {K: "audit two sets"} and nc == sum(x[2] == "S" for x in J0["steps"]) if not f else K not in R; bad += not ok; print("%-32s %s" % (name, "ok" if ok else "MISSED"), len(R), nc, flush=True); shutil.rmtree(t)
sys.exit(bad)
