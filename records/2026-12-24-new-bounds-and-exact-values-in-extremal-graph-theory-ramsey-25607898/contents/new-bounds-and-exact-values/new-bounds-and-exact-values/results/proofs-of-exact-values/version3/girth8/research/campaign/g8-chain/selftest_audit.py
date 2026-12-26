#!/usr/bin/env python3
"""Attacks on adapters.audit_split, on the audit thread's finished splits of (24,27) at 85 edges.   selftest_audit.py WORK   (WORK: a checkout made by chain.py; needs g8-b-lp and audit)"""
import glob, gzip, json, os, re, shutil, sys, tempfile
import adapters as A
W = os.path.abspath(sys.argv[1]); C = "/research/campaign/"; L = C + "audit/lp-referee/"; T = "24_27_85"; bad = 0
G = json.load(open(W + "/claude_exact-audit" + L + "gaps_%s.json" % T)); P = lambda s: tuple(sorted(A.collections.Counter(s).items())); PAIRS = {(P(r), P(c)) for r, c in G}
def js(f):
    def g(p): z = json.load(open(p)); f(z); json.dump(z, open(p, "w"))
    return g
def tx(f):
    def g(p): s = open(p).read(); u = f(s); assert u != s; open(p, "w").write(u)
    return g
def lp(z): return next(o for o in z["order"] if o[4])                      # first type with a certificate
def drop(z): z["order"].remove(lp(z))
def swap(z): o = z["order"]; i = next(i for i in range(len(o) - 1) if o[i][3] < o[i + 1][3]); o[i], o[i + 1] = o[i + 1], o[i]
def zero(z): o = lp(z); o[4] = [[k, 0] for k, v in o[4]]
def row(i, new): return lambda s: "\n".join(";".join(new if j == i else x for j, x in enumerate(l.split(";"))) if n == 0 else l for n, l in enumerate(s.split("\n")))
M, Q = "max_%s_0_0.json" % T, "maxsat_%s_0_0.csv" % T
for name, f, ed in (("undamaged", None, None), ("type left out of the list", M, js(drop)), ("order of two types exchanged", M, js(swap)), ("certificate set to zero", M, js(zero)), ("certificate removed, no CNF", M, js(lambda z: lp(z).__setitem__(4, None))), ("other pair in the file", M, js(lambda z: z.update(R=G[1][0], C=G[1][1]))),
                    ("CNF row removed", Q, tx(lambda s: s.split("\n", 1)[1])), ("CNF verdict changed", Q, tx(row(4, "UNKNOWN"))), ("CNF hash changed", Q, tx(row(1, "a" * 64))), ("proof hash blank", Q, tx(row(2, ""))), ("proof hash of the empty file", Q, tx(row(2, A.EMPTY))), ("input weakened by one", "IN", tx(lambda s: s.replace("24,26,82", "24,26,83"))), ("cubes, all four", None, None), ("cubes, one missing", "-", None), ("cubes, CNF hash changed", "-", None), ("cubes, no proof", "-", None)):
    t = tempfile.mkdtemp(); shutil.copytree(W + "/claude_exact-audit" + C + "audit", t + C + "audit"); shutil.copytree(W + "/claude_exact-audit/research/results", t + "/research/results"); shutil.copytree(W + "/claude_exact-g8-b" + C + "g8-b-lp", t + "/d")
    for p in glob.glob(t + L + "max_%s_*.gz" % T): open(p[:-3], "wb").write(gzip.open(p).read())
    if f and ed: ed(t + "/d/minimal_24_27.csv" if f == "IN" else t + L + f)
    if name.startswith("cubes"):                                          # one type of pair 0 turned into 4 cubes with right CNF hashes and made-up proof hashes
        code = "import sys;sys.argv=['maxcube.py','%s','24','27','85','x'];__file__='%s/maxcube.py';src=open('maxcube.py').read().split(\"\\nif __name__=='__main__':\")[0];exec(src);z=json.load(open('max_24_27_85_0_0.json'));f=open('maxsat_24_27_85_0_0.csv').readline().split(';')[0];[print(';'.join([f,'2',str(c),hashlib.sha256(cube(z,0,f,2,c)[0].text().encode()).hexdigest(),'%%064x'%%(c+5),'1','s VERIFIED UNSAT','1'])) for c in range(4)]" % (t + "/d", t + L.rstrip("/"))
        rows = __import__("subprocess").run([sys.executable, "-c", code], cwd=t + L, capture_output=True, text=True, check=True).stdout.splitlines(); assert len(rows) == 4; q = open(t + L + Q).read(); open(t + L + Q, "w").write(q.split("\n", 1)[1])
        if "missing" in name: rows.pop(2)
        if "hash" in name: x = rows[1].split(";"); x[3] = "b" * 64; rows[1] = ";".join(x)
        if "proof" in name: x = rows[3].split(";"); x[4] = ""; rows[3] = ";".join(x)
        open(t + L + "maxcube_%s_0_0.csv" % T, "w").write("\n".join(rows) + "\n")
    with A.traced(): R, files, nc = A.audit_split(t, t + "/d/", T, PAIRS)
    first = (P(G[0][0]), P(G[0][1])); ok = set(R) == PAIRS and nc == (32 if "cubes" in name else 29) if not f else first not in R; bad += not ok; print("%-32s %s" % (name, "ok" if ok else "MISSED"), len(R), nc, flush=True); shutil.rmtree(t)
sys.exit(bad)
