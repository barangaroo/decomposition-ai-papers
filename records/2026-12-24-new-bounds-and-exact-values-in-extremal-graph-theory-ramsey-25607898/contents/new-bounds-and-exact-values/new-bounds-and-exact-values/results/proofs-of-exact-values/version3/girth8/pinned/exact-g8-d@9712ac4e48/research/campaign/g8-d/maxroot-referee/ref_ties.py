#!/usr/bin/env python3
"""Second reader's replay of maxties_T_K.json (audit/lp-referee/MAXROOT.md, "Ties").    ref_ties.py LPREFEREE_DIR INPUTS.csv n e PAIR
Own code for: the list of all vertex types, the LP rows, every certificate (Python integers), the order of the steps.  Only the CNF text comes from the audit's encoder (maxsat.cnf2), to compare hashes.
A row type T = for each neighbour column its degree k and the degrees of its k-1 other rows.  T is impossible if its ball does not fit or if some part of the ball meets fewer than e - U(rest) edges."""
import collections, csv, hashlib, itertools, json, os, sys
D, INP, n, e, K = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), *map(int, sys.argv[3:6]); m = n; t = "%d_%d_%d" % (m, n, e); C_ = collections.Counter; os.chdir(D)
if not __debug__: sys.exit("asserts are off")
J = json.load(open("maxties_%s_%d.json" % (t, K))); R, C = J["R"], J["C"]; assert sorted(R) == sorted(C) and len(R) == n and sum(R) == e and json.load(open("gaps_%s.json" % t))[K] == [R, C]
G = {}
for r in csv.DictReader(open(INP)): a, b = sorted((int(r["m"]), int(r["n"]))); G[a, b] = min(G.get((a, b), 999), int(r["ex_at_most"]))
U = {}
for a in range(n + 1):
    for b in range(a, n + 1):
        if a <= 2: U[a, b] = max(0, a + b - 1) if a else 0; continue
        x = a * b
        while x > G.get((a, b), x) or x - x // b > U[tuple(sorted((a, b - 1)))] or x - x // a > U[a - 1, b]: x -= 1       # a vertex of least degree is deleted
        U[a, b] = x
u = lambda a, b: U[min(a, b), max(a, b)]; N = C_(R)                                                                    # one table for both sides: symmetric by construction
def dead(T):
    """a part of the ball (root or not; per column: in or not, i cheapest rows) that meets too few edges"""
    best = {(1, 0): len(T), (0, 0): 0}
    for root in (0, 1):
        st = {(root, 0): len(T) * root}
        for k, q in T:
            new = {}
            for (a, b), s in st.items():
                for c in (0, 1):
                    for i in range(k):
                        z = (a + i, b + c); w = s + sum(q[:i]) + c * (k - root - i)                                   # edges of the column to chosen rows are already counted
                        if w < new.get(z, 999): new[z] = w
            st = new
        for (a, b), s in st.items():
            if a + b and e - s > u(m - a, n - b): return (a, b, s)
    return None
inner = [(k, q) for k in sorted(N) for q in itertools.combinations_with_replacement(sorted(N), k - 1)]; full = []; out = C_()
for d in sorted(N):
    for T in itertools.combinations_with_replacement(inner, d):
        rows = C_(x for _, q in T for x in q); rows[d] += 1
        if any(v > N[k] for k, v in rows.items()) or any(v > N[k] for k, v in C_(k for k, _ in T).items()) or d + sum(x - 1 for _, q in T for x in q) > n: out["ball does not fit"] += 1
        elif dead(T): out["deletion bound"] += 1
        else: full.append(T)
fm = lambda T: " ".join("%d:%s" % (k, ".".join(map(str, q))) for k, q in T); pt = lambda f: tuple((int(x.split(":")[0]), tuple(map(int, x.split(":")[1].split(".")))) for x in f.split()); W = lambda T: sum(x - 1 for _, q in T for x in q)
named = [s[0] for s in J["steps"]]; print("types: all", len(full) + sum(out.values()), dict(out), "possible", len(full), "| steps", len(named), "distinct", len(set(named)), "| possible but in no step", sorted(set(map(fm, full)) - set(named)), "| steps for types not on my list", len(set(named) - set(map(fm, full))))
# ---- LP: one unknown per type and side = number of such vertices.  Column of the unknown for (side s, T), written from the meaning of the rows
def coef(s, T):
    a = C_(); d = len(T); own = tuple(sorted(k for k, _ in T)); a["cnt", s, d] += 1
    for k, q in T:                                                                                                   # an edge has a label (degrees around its row, degrees around its column); row side counts +, column side -
        o = tuple(sorted((d,) + q)); a[("lab", (own, o))if s == 0 else ("lab", (o, own))] += 1 - 2 * s
    for x, y in itertools.combinations(own, 2): a["two", 1 - s, x, y] += 1                                            # two neighbours with this common neighbour
    if s == 0:                                                                                                       # adjacent pairs, and 3-paths row x - column - this row - other column b
        for k in own: a["three", d, k] += 1
        for i, (k, q) in enumerate(T):
            for l, (b, _) in enumerate(T):
                if l != i:
                    for x in q: a["three", x, b] += 1
    return a
def rhs(k):
    if k[0] == "cnt": return N[k[2]]
    if k[0] == "lab": return 0
    if k[0] == "two": return N[k[2]] * N[k[3]] if k[2] != k[3] else N[k[2]] * (N[k[2]] - 1) // 2
    return N[k[1]] * N[k[2]]
tup = lambda k: tuple(map(tup, k)) if isinstance(k, list) else k; dot = lambda y, a: sum(v * y.get(k, 0) for k, v in a.items())
Lset = set(map(fm, full)) | set(named); col = {(s, f): coef(s, pt(f)) for s in (0, 1) for f in Lset}; keys = {k for a in col.values() for k in a}
ns = {"__file__": D + "/maxsat.py", "__name__": "aud"}; sys.argv = ["maxsat.py", os.path.dirname(INP), str(m), str(n), str(e)]; exec(open("maxsat.py").read().split("\nif __name__=='__main__':")[0], ns)
assert all(ns["U"](a, b) == ns["U"](b, a) == u(a, b) for a in range(n + 1) for b in range(n + 1)), "tables of bounds differ"
led = {l.split(";")[0]: l.strip().split(";") for l in open("maxsat_%s_%d_0.csv" % (t, K))}; cnt = C_(); L = set(Lset); hashes = []
for f, kind, y in J["steps"]:
    assert f in L, "type handled twice"; T = pt(f)
    if kind == "S":
        assert W(T) == max(W(pt(g)) for g in L), "not a largest type"; r = led[f]; assert r[4] == "s VERIFIED UNSAT" and len(r[2]) == 64
        h = hashlib.sha256(ns["cnf2"](R, C, 0, len(T), T, e)[0].text().encode()).hexdigest(); assert h == y == r[1], "hash"; hashes.append(h)
    else:
        assert kind == "P"; y = {tup(k): v for k, v in y}; assert all(type(v) is int for v in y.values()) and all(v >= 0 for k, v in y.items() if k[0] in ("two", "three")) and {k[0] for k in y} <= {"cnt", "lab", "two", "three"} and set(y) <= keys
        assert all(dot(y, col[s, g]) >= 0 for s in (0, 1) for g in L), "negative on a live type"; assert sum(v * rhs(k) for k, v in y.items()) - dot(y, col[0, f]) < 0, "no contradiction"
    cnt[kind] += 1; L.discard(f)
print("steps", dict(cnt), "different CNFs", len(set(hashes)), "left", sorted(L), "PASS" if not L else "OPEN")
