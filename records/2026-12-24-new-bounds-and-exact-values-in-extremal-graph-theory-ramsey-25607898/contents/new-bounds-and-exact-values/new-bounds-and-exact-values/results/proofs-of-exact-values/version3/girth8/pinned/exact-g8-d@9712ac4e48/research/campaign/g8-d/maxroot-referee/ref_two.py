#!/usr/bin/env python3
"""Second reader's replay of maxtwo_T_K.json (audit/lp-referee/MAXROOT.md, "Two sets"): any degree pair, separate type sets for rows and columns.    ref_two.py LPREFEREE_DIR INPUTS.csv m n e PAIR [live]
live: replay maxlive_T_K.json instead (g8-c, MAXLIVE.md), with step Q: T of largest w in the list after k steps, CNF = cnf2 plus "every vertex has a type in that list".  The CNF text of step Q is taken from g8-c's maxlive.py in the same folder.
Own code for: the list of all vertex types, the LP rows, every certificate (Python integers), the order of the steps.  Only the CNF text comes from the audit's encoder (maxsat.cnf2), to compare hashes.
A row type T = for each neighbour column its degree k and the degrees of its k-1 other rows.  T is impossible if its ball does not fit or if some part of the ball meets fewer than e - U(rest) edges."""
import collections, csv, hashlib, itertools, json, os, sys
D, INP, m, n, e, K = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2]), *map(int, sys.argv[3:7]); t = "%d_%d_%d" % (m, n, e); C_ = collections.Counter; os.chdir(D)
if not __debug__: sys.exit("asserts are off")
LIVE = "live" in sys.argv[7:]; J = json.load(open("max%s_%s_%d.json" % ("live" if LIVE else "two", t, K))); R, C = J["R"], J["C"]; assert len(R) == m and len(C) == n and sum(R) == sum(C) == e and json.load(open("gaps_%s.json" % t))[K] == [R, C]
G = {}
for r in csv.DictReader(open(INP)): a, b = sorted((int(r["m"]), int(r["n"]))); G[a, b] = min(G.get((a, b), 999), int(r["ex_at_most"]))
U = {}
for a in range(max(m, n) + 1):
    for b in range(a, max(m, n) + 1):
        if a <= 2: U[a, b] = max(0, a + b - 1) if a else 0; continue
        x = a * b
        while x > G.get((a, b), x) or x - x // b > U[tuple(sorted((a, b - 1)))] or x - x // a > U[a - 1, b]: x -= 1       # a vertex of least degree is deleted
        U[a, b] = x
u = lambda a, b: U[min(a, b), max(a, b)]; N = (C_(R), C_(C)); SYM = m == n and N[0] == N[1]                                                                    # one table for both sides: symmetric by construction
def dead(T, M, n):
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
            if a + b and e - s > u(M - a, n - b): return (a, b, s)
    return None
full = [[], []]; out = C_()
for s in (0, 1):                                                                                                         # own side: M vertices, degrees A; other side: n_ vertices, degrees B
    A, B, M, n_ = N[s], N[1 - s], (m, n)[s], (n, m)[s]; inner = [(k, q) for k in sorted(B) for q in itertools.combinations_with_replacement(sorted(A), k - 1)]
    for d in sorted(A):
        for T in itertools.combinations_with_replacement(inner, d):
            rows = C_(x for _, q in T for x in q); rows[d] += 1
            if any(v > A[k] for k, v in rows.items()) or any(v > B[k] for k, v in C_(k for k, _ in T).items()) or d + sum(x - 1 for _, q in T for x in q) > n_: out["ball does not fit"] += 1
            elif dead(T, M, n_): out["deletion bound"] += 1
            else: full[s].append(T)
fm = lambda T: " ".join("%d:%s" % (k, ".".join(map(str, q))) for k, q in T); pt = lambda f: tuple((int(x.split(":")[0]), tuple(map(int, x.split(":")[1].split(".")))) for x in f.split()); W = lambda T: sum(x - 1 for _, q in T for x in q)
SD = {"row": 0, "col": 1}; Lset = {(s, fm(T)) for s in (0, 1) for T in full[s]}; named = [(SD[x[0]], x[1]) for x in J["steps"]]
print("types: all", len(Lset) + sum(out.values()), dict(out), "possible", len(full[0]), "+", len(full[1]), "symmetric" if SYM else "", "| steps", len(named), "distinct", len(set(named)), "| steps for types not on my list", len(set(named) - Lset), flush=True)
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
    if k[0] == "cnt": return N[k[1]][k[2]]
    if k[0] == "lab": return 0
    if k[0] == "two": O = N[k[1]]; return O[k[2]] * O[k[3]] if k[2] != k[3] else O[k[2]] * (O[k[2]] - 1) // 2
    return N[0][k[1]] * N[1][k[2]]
tup = lambda k: tuple(map(tup, k)) if isinstance(k, list) else k; dot = lambda y, a: sum(v * y.get(k, 0) for k, v in a.items())
Lset |= set(named); col = {(s, f): coef(s, pt(f)) for s, f in Lset}; keys = {k for a in col.values() for k in a}
ns = {"__file__": D + "/maxsat.py", "__name__": "aud"}; sys.argv = ["maxsat.py", os.path.dirname(INP), str(m), str(n), str(e)]; exec(open("maxsat.py").read().split("\nif __name__=='__main__':")[0], ns)
assert all(ns["U"](a, b) == ns["U"](b, a) == u(a, b) for a in range(min(m, n) + 1) for b in range(min(m, n) + 1)) and all(ns["U"](a, b) == u(a, b) for a in range(m + 1) for b in range(n + 1)), "tables of bounds differ"
led = {(s, l.split(";")[0]): l.strip().split(";") for s in (0, 1) if os.path.exists("maxsat_%s_%d_%d.csv" % (t, K, s)) for l in open("maxsat_%s_%d_%d.csv" % (t, K, s))}; cnt = C_(); L = set(Lset); hist = [frozenset(L)]; hashes = []; over = lambda: any(all(x != s for x, _ in L) for s in (0, 1))
if LIVE:
    assert not SYM and set(R) | set(C) <= {3, 4}; src = open("maxlive.py").read(); a = src.index("def live("); b = src.index("def typ("); from collections import Counter; ns["Counter"] = Counter; exec(src[a:b], ns)          # only the function that adds the clauses
    # a type of the audit's list that is not on mine does not occur; it stays in the state that the CNF names, because theirs has it too
    ql = {(r[0], r[1], int(r[2])): r for r in (l.strip().split(";") for l in open("maxlive_%s_%d.csv" % (t, K))) if r[6] == "s VERIFIED UNSAT"}
for x, f, kind, y in J["steps"]:
    s = SD[x]; v = (s, f); assert v in L, "type handled twice"; T = pt(f)
    if kind == "S":
        assert W(T) == max(W(pt(g)) for z, g in L if z == s), "not a largest type of its side"; r = led[v]; assert r[4] == "s VERIFIED UNSAT" and len(r[2]) == 64 and not r[2].startswith("e3b0c44298fc1c14")
        h = hashlib.sha256(ns["cnf2"](R, C, s, len(T), T, e)[0].text().encode()).hexdigest(); assert h == y == r[1], "hash"; hashes.append(h)
    elif kind == "Q":
        k, h0 = y; S_ = hist[k]; assert LIVE and 0 <= k < len(hist) and v in S_ and W(T) == max(W(pt(g)) for z, g in S_ if z == s), "not a largest type of the state"; r = ql[x, f, k]; assert len(r[4]) == 64 and not r[4].startswith("e3b0c44298fc1c14")
        F, X, deg = ns["cnf2"](R, C, s, len(T), T, e); ns["live"](F, X, deg, [F.cols[j].ge(4) for j in range(len(X[0]))], [pt(g) for z, g in sorted(S_) if z == s], [pt(g) for z, g in sorted(S_) if z != s])
        h = hashlib.sha256(F.text().encode()).hexdigest(); assert h == h0 == r[3], "hash of step Q"; hashes.append(h)
    else:
        assert kind == "P"; y = {tup(k): c for k, c in y}; assert all(type(c) is int for c in y.values()) and all(c >= 0 for k, c in y.items() if k[0] in ("two", "three")) and {k[0] for k in y} <= {"cnt", "lab", "two", "three"}
        assert all(dot(y, col[g]) >= 0 for g in L), "negative on a live type"; assert sum(c * rhs(k) for k, c in y.items()) - dot(y, col[v]) < 0, "no contradiction"      # a row that no type touches has only its right side, which is true for the empty sum too
    cnt[kind] += 1; L.discard(v)
    if not SYM: hist.append(frozenset(L))
    if SYM: L.discard((1 - s, f))                                                                                       # transposed graph: same pair, same bounds
print("steps", dict(cnt), "different CNFs", len(set(hashes)), "left", len(L), "PASS" if over() else "OPEN")
