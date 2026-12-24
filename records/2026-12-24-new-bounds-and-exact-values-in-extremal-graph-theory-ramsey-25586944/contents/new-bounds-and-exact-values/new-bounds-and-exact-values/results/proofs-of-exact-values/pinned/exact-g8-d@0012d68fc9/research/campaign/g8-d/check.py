#!/usr/bin/env python3
"""Recompute the chain of README.md from the older ledgers, regenerate CNF hashes, re-check witnesses,
write certified.csv and deps.csv.  Exits non-zero on any failure."""
import csv, glob, hashlib, json, os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
from validate import g6, girth_ok
H = os.path.dirname(os.path.abspath(__file__)); G8 = H + "/../../results/bipartite-girth8-rect/"
U = {}; deps = []
def get(m, n): return U[min(m, n), max(m, n)]
# 1. older ledger rows used (each must be there, with a cake_lpr verdict)
for f in ("readoff", "derived"):
    for r in csv.DictReader(open(G8 + "certified_upper_%s.csv" % f)):
        k = int(r["m"]), int(r["n"])
        if k in ((12, 14), (13, 14), (13, 15), (15, 16)):
            assert "s VERIFIED UNSAT" in str(r), k
            U[k] = int(r["ex"]); deps.append((*k, U[k], "ledger", "certified_upper_%s.csv" % f))
assert len(U) == 4
def deletion(m, n, frm):               # Lemma D, deleting from side of size s
    s = n if frm == (m, n - 1) else m; assert frm in ((m, n - 1), (m - 1, n)); v = get(*frm)
    e = 0
    while e + 1 - (e + 1) // s <= v: e += 1
    U[m, n] = e; deps.append((m, n, e, "Lemma D", "(%d,%d)<=%d" % (*frm, v))); return e
def moore(m, n, side):                 # Lemma M at e = target+1; 'side' has the row/column of degree >= 4
    e = [x for x in range(200) if x - get(m - 1, n) >= 3 and x - get(m, n - 1) >= 3][0]
    a, b = (m, n) if side == "row" else (n, m)
    assert e > 3 * a and b < 20
    U[m, n] = e - 1; deps.append((m, n, e - 1, "Lemma M (%s)" % side, "(%d,%d)<=%d (%d,%d)<=%d" % (m - 1, n, get(m - 1, n), m, n - 1, get(m, n - 1)))); return e - 1
cases = {c["case"]: c for c in json.load(open(H + "/cases.json"))}
done = {}
for r in csv.DictReader(open(H + "/cases.csv")):
    if r["verdict"] == "s VERIFIED UNSAT": done[r["case"]] = r
def opts(c): return dict((o[2:].split("=")[0], int(o.split("=")[1])) for o in c["args"].split() if "tree" not in o), \
                    [tuple(map(int, o[7:].split(","))) for o in c["args"].split() if "tree" in o]
def sat(m, n, e, alternatives):
    """alternatives: list of case lists, each an exhaustive cover (README); one must be fully verified"""
    use = [a for a in alternatives if all(c in done for c in a)]
    if not use: print("NOT CERTIFIED", m, n, alternatives); return None
    for c in use[0]:
        q = cases[c]; o, tr = opts(q); r = done[c]
        assert (q["m"], q["n"], q["edges"]) == (m, n, e + 1) and r["encode_args"] == q["args"] and (r["m"], r["n"], r["edges"]) == (str(m), str(n), str(e + 1))
        if "_r3" not in c and "_reg" not in c: assert o["rowmin"] <= e + 1 - get(m - 1, n), c
        assert o["colmin"] <= e + 1 - get(m, n - 1) or "_reg" in c, c
        for s, t, k in tr: assert k <= e + 1 + s + t - 1 - get(m - s, n - t), (c, s, t, k)
    U[m, n] = e
    ds = "(%d,%d)<=%d (%d,%d)<=%d" % (m - 1, n, get(m - 1, n), m, n - 1, get(m, n - 1))
    if tr: ds += "".join(" (%d,%d)<=%d" % (m - s, n - t, get(m - s, n - t)) for s, t, _ in tr)
    deps.append((m, n, e, "SAT " + " ".join(use[0]), ds)); return e
deletion(14, 14, (13, 14)); deletion(14, 15, (13, 15)); deletion(14, 16, (14, 15)); deletion(14, 17, (14, 16))
deletion(15, 15, (14, 15)); deletion(15, 17, (15, 16))
sat(16, 16, 47, [["16_16_reg", "16_16_D4", "16_16_D5up"]])
deletion(16, 17, (16, 16)); deletion(16, 18, (16, 17)); moore(17, 17, "row")
def types(m, n, e, colmin, rowmin):    # exact column-degree types (method and encoder of thread g8-b)
    """Independent enumeration: multisets of n column degrees in [colmin,m] with sum e+1, as count vectors."""
    want = set()
    def rec(d, left, tot, acc):
        if d < colmin:
            if left == 0 and tot == 0: want.add(",".join(acc))
            return
        for k in range(min(left, tot // d) + 1): rec(d - 1, left - k, tot - k * d, acc + (["%dx%d" % (d, k)] if k else []))
    rec(m, n, e + 1, [])
    f = "types_%d_%d_%d.csv" % (m, n, e + 1); L = list(csv.DictReader(open(H + "/" + f)))
    ok = {r["type"] for r in L if r["verdict"] == "s VERIFIED UNSAT"}
    if ok != want: print("NOT CERTIFIED", m, n, "missing", sorted(want - ok), "unexpected", sorted(ok - want)); return None
    assert colmin <= e + 1 - get(m, n - 1) and rowmin <= e + 1 - get(m - 1, n)
    U[m, n] = e; deps.append((m, n, e, "TYPES %d" % len(want), "(%d,%d)<=%d (%d,%d)<=%d" % (m - 1, n, get(m - 1, n), m, n - 1, get(m, n - 1))))
    typ[m, n] = dict(file=f, rows=[r for r in L if r["type"] in want], args="encode_type.py %d %d TYPE out.cnf --rowmin %d" % (m, n, rowmin), m=m, n=n, rowmin=rowmin)
    return e
typ = {}
if types(17, 18, 52, 2, 2):
    deletion(17, 19, (17, 18)); deletion(17, 20, (17, 19)); moore(18, 18, "row"); moore(18, 19, "row")
    deletion(18, 20, (18, 19)); moore(19, 19, "row"); moore(19, 20, "col")
    sat(20, 20, 62, [["20_20"]])
own = [k for k in U if k[0] >= 16]
# 2. witnesses
for m, n in own:
    f, = glob.glob(G8 + "certs/*_m%d_n%d_e*.g6" % (m, n)); N, ed = g6(f)
    adj = [set() for _ in range(N)]
    for a, b in ed: adj[a].add(b); adj[b].add(a)
    col = {}; comps = []
    for s in range(N):
        if s not in col:
            col[s] = 0; q = [s]
            for u in q:
                for v in adj[u]:
                    if v not in col: col[v] = 1 - col[u]; q.append(v)
                    assert col[v] != col[u]
            comps.append(q)
    A = {0: []}                         # subset-sum over component orientations
    for q in comps:
        B = {}
        for t, L in A.items():
            for z in (0, 1):
                P = [v for v in q if col[v] == z]; B[t + len(P)] = L + P
        A = B
    R = A[m]; C = [v for v in range(N) if v not in set(R)]
    assert girth_ok([[int(c in adj[a]) for c in C] for a in R], m, n) and len(ed) == U[m, n], (m, n, len(ed), U[m, n])
    print("(%d,%d) witness ok: ex = %d" % (m, n, U[m, n]))
# 3. CNF hashes
def regen(r):
    with tempfile.TemporaryDirectory() as d:
        subprocess.run([sys.executable, H + "/encode_root.py", r["m"], r["n"], r["edges"], d + "/f"] + r["encode_args"].split(), check=True)
        return hashlib.sha256(open(d + "/f", "rb").read()).hexdigest() == r["cnf_sha"]
def regen_type(q):
    t, r = q
    with tempfile.TemporaryDirectory() as d:
        subprocess.run([sys.executable, H + "/encode_type.py", str(t["m"]), str(t["n"]), r["type"], d + "/f", "--rowmin", str(t["rowmin"])], check=True)
        return hashlib.sha256(open(d + "/f", "rb").read()).hexdigest() == r["cnf_sha"]
with ThreadPoolExecutor(4) as ex:
    ok = list(ex.map(regen, done.values())) + list(ex.map(regen_type, [(t, r) for t in typ.values() for r in t["rows"]]))
assert all(ok); print("CNF hashes regenerated:", len(ok))
used = {c for d in deps if d[3].startswith("SAT") for c in d[3].split()[1:]}
with open(H + "/certified.csv", "w", newline="") as f:
    w = csv.writer(f, lineterminator="\n"); w.writerow("family,m,n,ex,cnf_sha,proof_sha,proof_bytes,verdict,seconds,encode_args".split(","))
    for d in deps:
        m, n, e, how = d[:4]
        if m < 16: continue
        if how.startswith("SAT"):
            for c in how.split()[1:]:
                r = done[c]; w.writerow(["girth8", m, n, e] + [r[k] for k in ("cnf_sha", "proof_sha", "proof_bytes", "verdict", "seconds", "encode_args")])
        elif how.startswith("TYPES"):
            t = typ[m, n]; w.writerow(["girth8", m, n, e, hashlib.sha256(open(H + "/" + t["file"], "rb").read()).hexdigest(), "per-type (" + t["file"] + ")",
                sum(int(r["proof_bytes"]) for r in t["rows"]), "s VERIFIED UNSAT", round(sum(float(r["seconds"]) for r in t["rows"]), 1), how.split()[1] + " types: " + t["args"]])
        else: w.writerow(["girth8", m, n, e, "", "", "", "WRITTEN PROOF: README chain, " + how, "", ""])
with open(H + "/deps.csv", "w", newline="") as f:
    w = csv.writer(f, lineterminator="\n"); w.writerow("m,n,bound,method,rests_on".split(",")); w.writerows(deps)
print("certified:", sorted(own))
