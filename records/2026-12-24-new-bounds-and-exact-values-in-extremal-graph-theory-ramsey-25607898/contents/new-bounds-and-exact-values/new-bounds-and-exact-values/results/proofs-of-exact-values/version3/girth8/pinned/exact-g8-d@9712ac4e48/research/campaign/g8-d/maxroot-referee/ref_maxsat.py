#!/usr/bin/env python3
"""Referee test of the audit thread's largest-root encoder (audit/lp-referee: cnf in refute_types.py, cnf2 in maxsat.py, ../aenc.py).    ref_maxsat.py AUDITDIR STATUS.csv SEED COUNT [MUTANT] [--known]
Own code: reading and sampling of graphs, types, choice of the root, layout, search for a labelling that no allowed exchange improves.  Every clause of the CNF is kept, with the strongest proved bounds
(STATUS.csv: strict_bound of g8-chain, for cells strictly inside) as its table U.  All entries of the matrix are fixed to the graph, so SAT means: this graph satisfies every clause.
Per graph and side: the root is a vertex with the largest W (all of them up to 3, so ties are tried).
  A  its type is in the audit's list of possible types;   B  the CNF accepts the graph in the final labelling;
  C  control: in a labelling that some exchange improves, the CNF refuses it (so the order clauses do act);   D  control: with a root of smaller W, the CNF refuses it (the cap of clause (b) acts).
Graphs: the repo's extremal graphs with some vertices and edges removed and partly refilled, or as they are (--known); the generalized quadrangles W(2) (15 x 15) and Q(5,2) (27 x 45), and pieces of them: many automorphisms and equal types.
MUTANT 1-7 damages the encoder; the test must notice each."""
import collections, csv, glob, itertools, os, random, re, sys, tempfile
known = "--known" in sys.argv; a = [x for x in sys.argv[1:] if x != "--known"]; AD, ST, seed, count = os.path.abspath(a[0]), a[1], int(a[2]), int(a[3]); mut = int(a[4]) if len(a) > 4 else 0
L = AD + "/lp-referee"; rng = random.Random(seed); tmp = tempfile.mkdtemp(); C = collections.Counter
from pysat.solvers import Cadical153
B = {(int(r["m"]), int(r["n"])): int(r["strict_bound"]) for r in csv.DictReader(open(ST))}
MUT = {1: ("cap=min(w0,N-deg[a])", "cap=min(w0-1,N-deg[a])"), 2: ("L=[sh[a,b] for b in range(M) if b!=a for _ in range(deg[b]-1)]", "L=[sh[a,b] for b in range(M) if b!=a for _ in range(deg[b])]"), 3: ("cap=M-k0", "cap=M-k0-3"),
       4: ("aenc.lex_ge(F,[X[o][q] for o in O for q in A],[X[o][q] for o in O for q in B]) if len(O) else None", "aenc.lex_ge(F,[X[o][q] for o in O for q in B],[X[o][q] for o in O for q in A]) if len(O) else None"),
       5: ("if A and len(O): aenc.lex_ge(F,[X[o][q] for o in O for q in A],[X[o][q] for o in O for q in B])", "if A and len(O): aenc.lex_ge(F,[X[o][q] for q in A for o in O],[X[o][q] for q in B for o in O])"),
       6: ("if deg[i]==deg[i+1]: aenc.lex_ge", "if deg[i]<=deg[i+1]: aenc.lex_ge"), 7: ("if x==y and A: ", "if A: ")}
def module(m, n, e):
    """the audit's code for one cell, with proved bounds for all smaller cells"""
    with open("%s/minimal_%d_%d.csv" % (tmp, m, n), "w") as f: f.write("m,n,ex_at_most\n" + "".join("%d,%d,%d\n" % (*k, v) for k, v in B.items() if ((k[0] <= m and k[1] <= n) or (k[1] <= m and k[0] <= n)) and k != (min(m, n), max(m, n))))
    s = open(L + "/maxsat.py").read().split("\nif __name__=='__main__':")[0]; r = "open(HERE+'/refute_types.py').read()"; assert s.count(r) == 1; q = open(L + "/refute_types.py").read()
    if mut:
        x, y = MUT[mut]; assert s.count(x) + q.count(x) == 1, (mut, s.count(x), q.count(x)); s = s.replace(x, y); q = q.replace(x, y)
    ns = {"__file__": L + "/maxsat.py", "__name__": "aud", "SRC": q}; sys.argv = ["maxsat.py", tmp, str(m), str(n), str(e)]; exec(s.replace(r, "SRC"), ns); return ns
def table_names(ns):
    s = open(L + "/lpcheck2.py").read(); s = s[s.index("tp=lambda"):s.index("def job(")]; import numpy as np, scipy.sparse as sp; ns.update(np=np, sp=sp); exec(s, ns); return ns["table"]
# ---------------------------------------------------------------- graphs: rows as sets of columns
def g6(f):
    s = open(f).read().split()[0]; N = ord(s[0]) - 63; b = "".join(format(ord(c) - 63, "06b") for c in s[1:]); adj = [set() for _ in range(N)]; i = 0
    for v in range(N):
        for u in range(v):
            if b[i] == "1": adj[u].add(v); adj[v].add(u)
            i += 1
    m = int(re.search(r"_m(\d+)_", f)[1]); col = {}; parts = []
    for s0 in range(N):
        if s0 in col: continue
        col[s0] = 0; st = [s0]; c = ([s0], [])
        while st:
            v = st.pop()
            for u in adj[v]:
                if u not in col: col[u] = 1 - col[v]; c[col[u]].append(u); st.append(u)
        parts.append(c)
    reach = {0: []}
    for c in parts: reach = {k + len(c[z]): l + c[z] for k, l in reach.items() for z in (0, 1)}
    X = reach[m]; Y = [v for v in range(N) if v not in set(X)]; p = {v: i for i, v in enumerate(Y)}; return [{p[u] for u in adj[x]} for x in X], len(Y)
def w2():
    P = list(itertools.combinations(range(6), 2)); return [{i for i, p in enumerate(P) if p in l} for l in [((0, a), *q) for a in range(1, 6) for r in [[x for x in range(1, 6) if x != a]] for q in ([(r[0], r[1]), (r[2], r[3])], [(r[0], r[2]), (r[1], r[3])], [(r[0], r[3]), (r[1], r[2])])]], 15
def q52():
    """27 lines on a cubic surface as points, 45 tritangent planes as lines: a_i, b_i, c_ij"""
    P = [("a", i) for i in range(6)] + [("b", i) for i in range(6)] + [("c", i, j) for i, j in itertools.combinations(range(6), 2)]; ix = {p: i for i, p in enumerate(P)}; T = [(("a", i), ("b", j), ("c", min(i, j), max(i, j))) for i in range(6) for j in range(6) if i != j]
    T += [tuple(("c", *x) for x in q) for q in itertools.combinations(list(itertools.combinations(range(6), 2)), 3) if len({z for x in q for z in x}) == 6]; assert len(T) == 45; return [{k for k, t in enumerate(T) if P[i] in t} for i in range(27)], 45
def cols(R, n): return [{a for a in range(len(R)) if j in R[a]} for j in range(n)]
def ball_ok(R, n):
    """girth >= 8: from every row, columns and rows within distance 3 form a tree"""
    K = cols(R, n)
    for a in range(len(R)):
        r2 = [x for c in R[a] for x in K[c] if x != a]
        if len(r2) != len(set(r2)): return False
        c3 = [c for w in R[a] for x in K[w] if x != a for c in R[x] if c != w]
        if len(c3) != len(set(c3)) or set(c3) & R[a]: return False
    return True
def refill(R, n):
    P = [(a, j) for a in range(len(R)) for j in range(n) if j not in R[a]]; rng.shuffle(P); K = cols(R, n)
    for a, j in P:
        s = {a}; bad = False
        for _ in range(3):
            c = set().union(*(R[x] for x in s))
            if j in c: bad = True; break
            s = set().union(*(K[y] for y in c)) if c else set()
        if not bad: R[a].add(j); K[j].add(a)
def clean(R, n):
    R = [set(r) for r in R if r]; u = sorted(set().union(*R)); p = {c: i for i, c in enumerate(u)}; return [{p[c] for c in r} for r in R], len(u)
CERT = sorted(glob.glob(AD + "/../../results/bipartite-girth8-rect/certs/b46_*.g6"))
def sample():
    z = rng.random()
    if z < .2: R, n = w2()
    elif z < .3: R, n = q52(); k = rng.randint(14, 22); R = rng.sample(R, k); R, n = clean(R, n); J = set(rng.sample(range(n), min(n, 24))); R = [r & J for r in R]
    else: R, n = g6(rng.choice([c for c in CERT if 10 <= int(re.search(r"_m(\d+)_", c)[1]) and int(re.search(r"_n(\d+)_", c)[1]) <= 28]))
    R = [set(r) for r in R]
    for _ in range(rng.choice((0, 0, 1, 2, 3))): R.pop(rng.randrange(len(R)))
    if rng.random() < .5: J = set(rng.sample(range(n), n - rng.choice((0, 1, 2)))); R = [r & J for r in R]
    R, n = clean(R, n); E = [(a, j) for a in range(len(R)) for j in R[a]]
    for a, j in rng.sample(E, rng.choice((0, 0, 1, 3, len(E) // 6))): R[a].discard(j)
    if rng.random() < .5: refill(R, n)
    R, n = clean(R, n)
    if rng.random() < .5: R, n = cols(R, n), len(R)
    return R, n
# ---------------------------------------------------------------- types, layout, exchanges
def typ(A, K, v): return tuple(sorted((len(K[w]), tuple(sorted(len(A[x]) for x in K[w] if x != v))) for w in A[v]))
def weight(A, K, v): return sum(len(A[x]) - 1 for w in A[v] for x in K[w] if x != v)
def layout(A, K, v):
    """tree [(root column, [(inner row, [its other columns])])] in the order of the type, outer rows by degree, far columns; ties at random"""
    sh = lambda s: rng.sample(sorted(s), len(s)); tree = []
    for w in sh(A[v]): tree.append((w, sorted(([x, sh(A[x] - {w})] for x in sh(K[w] - {v})), key=lambda t: len(t[1]))))
    tree.sort(key=lambda t: (len(t[1]) + 1, [len(q) + 1 for _, q in t[1]])); inn = {v} | {x for _, l in tree for x, _ in l}; c = set(A[v]) | {y for _, l in tree for _, q in l for y in q}
    return tree, sorted(sh(set(range(len(A))) - inn), key=lambda x: len(A[x])), sh(set(range(len(K))) - c)
def orders(v, S): t, o, f = S; return [v] + [x for _, l in t for x, _ in l] + o, [w for w, _ in t] + [y for _, l in t for _, q in l for y in q] + f
def climb(A, v, S):
    t, o, f = S; ty = lambda z: [len(q) for _, q in z[1]]
    def key(): r, c = orders(v, S); return [y in A[x] for x in o for y in c]
    moved = False
    while True:
        k0 = key(); again = False; G = [(o, lambda x, y: len(A[x]) == len(A[y])), (f, lambda x, y: True), (t, lambda x, y: ty(x) == ty(y))]
        for _, l in t: G.append((l, lambda x, y: len(x[1]) == len(y[1]))); G += [(q, lambda x, y: True) for _, q in l]
        for lst, same in G:
            for i in range(len(lst) - 1):
                if same(lst[i], lst[i + 1]):
                    lst[i], lst[i + 1] = lst[i + 1], lst[i]; k = key()
                    if k > k0: k0 = k; again = moved = True
                    else: lst[i], lst[i + 1] = lst[i + 1], lst[i]
        if not again: return moved
st = C(); bad = C(); ng = 0; todo = [c for c in CERT if re.search(r"_m(27_n27|24_n26|24_n27|26_n26|25_n25|21_n21|20_n20|15_n15|26_n27)_", c)] if known else None
while ng < count and (todo is None or todo):
    R, n = g6(todo.pop()) if known else sample(); m = len(R)
    if not known and (min(m, n) < 6 or max(m, n) > 30): continue
    assert ball_ok(R, n); K = cols(R, n); e = sum(map(len, R)); r, c = sorted(map(len, R)), sorted(map(len, K)); ng += 1; ns = module(m, n, e); names = set(table_names(ns)(tuple(r), tuple(c))[0]); fm = ns["fm"]
    for side, (A, Z) in enumerate(((R, K), (K, R))):
        W = [weight(A, Z, v) for v in range(len(A))]; top = [v for v in range(len(A)) if W[v] == max(W)]; low = [v for v in range(len(A)) if W[v] < max(W)]; st["roots with a tie"] += len(top) > 1
        for x in range(len(A)): bad["A: type not in the list"] += (("row", "col")[side], len(A[x]), fm(typ(A, Z, x))) not in names
        def enc(v): T = typ(A, Z, v); F, X, deg = ns["cnf2"](r, c, side, len(T), T, e); s = Cadical153(bootstrap_with=[list(q) for q in F.cl]); return s, X
        def ask(s, X, v, S): ro, co = orders(v, S); return s.solve(assumptions=[X[i][j] if y in A[x] else -X[i][j] for i, x in enumerate(ro) for j, y in enumerate(co)])
        for v in rng.sample(top, min(len(top), 1 if known else 2)):
            s, X = enc(v); S = layout(A, Z, v); T = typ(A, Z, v); st["equal root columns"] += len(set(T)) < len(T); st["roots"] += 1; tr = [(w, [[x, list(q)] for x, q in l]) for w, l in S[0]]; S0 = (tr, list(S[1]), list(S[2])); mv = climb(A, v, S); bad["B: graph refused"] += not ask(s, X, v, S)
            if mv: st["C controls"] += 1; bad["C: improvable labelling accepted"] += ask(s, X, v, S0)
            s.delete()
        if low: v = rng.choice(low); s, X = enc(v); S = layout(A, Z, v); climb(A, v, S); st["D controls"] += 1; bad["D: smaller root accepted"] += ask(s, X, v, S); s.delete()
    st["e"] += e; st["min(m,n)>=20"] += min(m, n) >= 20
print("seed", seed, "mutant", mut, "graphs", ng, dict(st)); print("FAILURES", {k: v for k, v in bad.items() if v}, flush=True)
