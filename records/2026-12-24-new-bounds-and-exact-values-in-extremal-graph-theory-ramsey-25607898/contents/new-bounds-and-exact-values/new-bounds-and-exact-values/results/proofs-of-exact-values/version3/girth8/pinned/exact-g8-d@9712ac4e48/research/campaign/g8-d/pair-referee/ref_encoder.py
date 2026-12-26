#!/usr/bin/env python3
"""Referee tests of g8-b's encode_loc.py.   ref_encoder.py G8B_DIR small M N | planted SEED | mutants
small   : all M x N 0/1 matrices, own cycle test; (D,R) realised by a girth>=8 matrix  <=>  CNF SAT, for all D, R (degree 0 allowed),
          and D realised with min row degree >= a <=> CNF SAT (no --rows).  Own count of realised pairs.
planted : generated girth-8 graphs (random maximal, sparse with leaves, trees with degree > TCAP, Tutte 8-cage and pieces, all witnesses with
          m,n <= 21), both orientations, random relabelling put into the imposed order: must be SAT with x fixed, in both modes, rowmin=0..min R.
          Each graph is also spoiled by one extra edge that closes a C4/C6 (degrees updated): must be UNSAT.
mutants : each over-tight or wrong edit of encode_loc.py must be caught by `planted` or `small`."""
import glob, itertools as it, os, random, re, sys, types
G = os.path.abspath(sys.argv[1]); sys.path.insert(0, G)
from pysat.solvers import Cadical153
SRC = open(G + "/encode_loc.py").read()
def module(src):
    m = types.ModuleType("enc"); exec(compile(src, "enc", "exec"), m.__dict__); return m
def sat(enc, *a, fix=None, **k):
    nv, cl = enc.build(*a, **k)
    if any(not c for c in cl): return False
    with Cadical153(bootstrap_with=cl) as s: return s.solve(assumptions=fix or [])
def good(M):                                  # M: rows as bitmasks. forest-peeling BFS: any closed walk < 8
    m = len(M); n = max([x.bit_length() for x in M] + [1]); adj = [[m + j for j in range(n) if x >> j & 1] for x in M] + [[i for i in range(m) if M[i] >> j & 1] for j in range(n)]
    for s in range(m):
        d = {s: 0}; p = {s: None}; q = [s]
        for u in q:
            if d[u] >= 3: break
            for v in adj[u]:
                if v == p[u]: continue
                if v in d: return False           # non-tree edge inside radius 3 of a row: cycle of length <= 6
                d[v] = d[u] + 1; p[v] = u; q.append(v)
    return True
def degs(M, n): return [bin(x).count("1") for x in M], [sum(x >> j & 1 for x in M) for j in range(n)]
def order(M, n, rnd):
    """matrix list-of-lists, random relabelling then sorted into the encoder's order"""
    A = [[x >> j & 1 for j in range(n)] for x in M]; rnd.shuffle(A); A = [list(c) for c in zip(*A)]; rnd.shuffle(A); A = [list(r) for r in zip(*A)]
    while True:
        B = sorted(A, key=lambda r: (sum(r), r), reverse=True); B = [list(r) for r in zip(*sorted(zip(*B), key=lambda c: (sum(c), c), reverse=True))]
        if A == B: return A
        A = B
def order_cols(M, n, rnd):                    # no row classes: all rows lex, columns within degree classes
    A = [[x >> j & 1 for j in range(n)] for x in M]; rnd.shuffle(A)
    while True:
        B = sorted(A, reverse=True); B = [list(r) for r in zip(*sorted(zip(*B), key=lambda c: (sum(c), c), reverse=True))]
        if A == B: return A
        A = B
def small(enc, m, n, verbose=True):
    S = set()
    for M in it.combinations_with_replacement(range(1 << n), m):
        if good(M):
            r, c = degs(M, n); S.add((tuple(sorted(c, reverse=True)), tuple(sorted(r, reverse=True))))
    k = bad = 0
    for D in it.combinations_with_replacement(range(m, -1, -1), n):
        for a in range(0, min(n, 3) + 1):
            k += 1; bad += sat(enc, m, n, list(D), a) != any(d == D and min(r) >= a for d, r in S)
        for R in it.combinations_with_replacement(range(n, -1, -1), m):
            if sum(R) == sum(D): k += 1; bad += sat(enc, m, n, list(D), 0, list(R)) != ((D, R) in S)
        if bad and not verbose: return bad
    if verbose: print("small %dx%d: realised pairs %d, CNFs %d, mismatches %d" % (m, n, len(S), k, bad), flush=True)
    return bad
def transpose(M, n): return [sum((x >> j & 1) << i for i, x in enumerate(M)) for j in range(n)]
def rand_graph(m, n, frac, rnd):
    M = [0] * m; E = [(i, j) for i in range(m) for j in range(n)]; rnd.shuffle(E); add = 0; out = []
    for i, j in E:
        M[i] |= 1 << j
        if not good(M): M[i] ^= 1 << j
        else: out.append((i, j))
    for i, j in rnd.sample(out, int(len(out) * (1 - frac))): M[i] ^= 1 << j
    return M
def tutte():                                  # points = 15 pairs of {0..5}, lines = 15 perfect matchings
    P = list(it.combinations(range(6), 2)); L = [t for t in it.combinations(P, 3) if len(set(sum(t, ()))) == 6]
    return [sum(1 << k for k, t in enumerate(L) if p in t) for p in P]
def graphs(rnd, full):
    yield "tutte", tutte(), 15
    T = tutte()
    yield "tutte-row", T[1:], 15
    yield "tutte-edges", [x & ~(1 << 3) if i in (2, 5) else x for i, x in enumerate(T)], 15
    for a, b in ((9, 1), (10, 2), (5, 3), (3, 8)):          # double-star like trees: root row deg a, each column gets b more rows with 1 more column
        n = a + a * b; M = [(1 << a) - 1] + [1 << j | 1 << (a + j * b + k) for j in range(a) for k in range(b)]
        if len(M) <= 26 and n <= 33: yield "tree%d,%d" % (a, b), M, n
    yield "highdeg", [0b1111111111, 1 | 1 << 10 | 1 << 11 | 1 << 12 | 1 << 13 | 1 << 14 | 1 << 15 | 1 << 16 | 1 << 17, 1 << 1 | 1 << 18, 1 << 2 | 1 << 19], 20
    for _ in range(14 if full else 5):
        m, n = rnd.randint(6, 15), rnd.randint(6, 15); yield "rand%dx%d" % (m, n), rand_graph(m, n, rnd.choice((1, 1, .9, .7)), rnd), n
    if full:
        fs = [f for f in glob.glob(G8 + "/certs/*.g6") if all(int(x) <= 21 for x in re.search(r"_m(\d+)_n(\d+)_", f).groups())]
        for f in rnd.sample(sorted(fs), 7):
            m, n = map(int, re.search(r"_m(\d+)_n(\d+)_", f).groups()); yield os.path.basename(f), g6(f, m, n), n
G8 = os.path.dirname(os.path.abspath(__file__)) + "/../../../results/bipartite-girth8-rect"
def g6(f, m, n):
    b = [ord(c) - 63 for c in open(f).read().split()[0]]; N = b[0]; bits = "".join(format(x, "06b") for x in b[1:]); t = 0; adj = [0] * N
    for j in range(N):
        for i in range(j):
            if bits[t] == "1": adj[i] |= 1 << j; adj[j] |= 1 << i
            t += 1
    comps = []; seen = 0
    for s in range(N):
        if seen >> s & 1: continue
        side = [1 << s, 0]; k = 0
        while True:
            new = 0
            for v in range(N):
                if side[k] >> v & 1: new |= adj[v]
            if new | side[1 - k] == side[1 - k] and k == 1: break
            side[1 - k] |= new; k = 1 - k
        seen |= side[0] | side[1]; comps.append(side)
    for ch in it.product((0, 1), repeat=len(comps)):
        A = sum(c[h] for c, h in zip(comps, ch))
        if bin(A).count("1") == m: break
    else: raise SystemExit("sides " + f)
    a = [v for v in range(N) if A >> v & 1]; b = [v for v in range(N) if not A >> v & 1]
    return [sum(1 << k for k, w in enumerate(b) if adj[v] >> w & 1) for v in a]
def planted(enc, seed, full=True, verbose=True):
    rnd = random.Random(seed); k = bad = 0; names = []
    for nm, M0, n0 in graphs(rnd, full):
        assert good(M0) and good(transpose(M0, n0)), nm; names.append(nm)
        for M, n in ((M0, n0), (transpose(M0, n0), len(M0))):
            m = len(M); fx = lambda A: [(1 if A[i][j] else -1) * (i * n + j + 1) for i in range(m) for j in range(n)]
            A = order(M, n, rnd); R = [sum(r) for r in A]; D = [sum(c) for c in zip(*A)]
            k += 1; bad += not sat(enc, m, n, D, 0, R, fix=fx(A))
            B = order_cols(M, n, rnd); D = [sum(c) for c in zip(*B)]; mr = min(map(sum, B))
            for a in {0, mr} - ({0} if not verbose else set()):
                k += 1; bad += not sat(enc, m, n, D, a, fix=fx(B))
            if verbose:                        # spoil: add an edge closing a short cycle
                for _ in range(400):
                    i, j = rnd.randrange(m), rnd.randrange(n)
                    if M[i] >> j & 1: continue
                    S = M[:]; S[i] |= 1 << j
                    if not good(S):
                        A = order(S, n, rnd); k += 1; bad += sat(enc, m, n, [sum(c) for c in zip(*A)], 0, [sum(r) for r in A], fix=fx(A)); break
        if bad and not verbose: return bad
    if verbose: print("planted seed %d: %d graphs, %d checks, failures %d  [%s]" % (seed, len(names), k, bad, " ".join(names)), flush=True)
    return bad
MUT = [("A bound -1", "atmost(L, (m - D[w]) // g)", "atmost(L, (m - D[w]) // g - 1)"), ("B bound -1", "atmost(L, n)", "atmost(L, n - 1)"),
 ("A rows bound -1", "weighted(W, (m - D[w]) // g)", "weighted(W, (m - D[w]) // g - 1)"), ("A ignores weights-1", "W = [(R[i] - 1, X(i, w))", "W = [(R[i], X(i, w))"),
 ("B rows bound -1", "weighted(W, n - R[i])", "weighted(W, n - R[i] - 1)"), ("B weight R", "W = [(R[k] - 1, P[i, k])", "W = [(R[k], P[i, k])"),
 ("E +1", "need = g * R[i]", "need = g * R[i] + 1"), ("E mean degree", "g = min(D) - 1", "g = sum(D) // len(D) - 1 if max(D) > min(D) else min(D) - 1"),
 ("C bound -1", "weighted(W, m - D[w])", "weighted(W, m - D[w] - 1)"), ("C weight D", "W = [(D[j] - 1, q[w, j])", "W = [(D[j], q[w, j])"),
 ("P layout", "+ z * (n + 1) + n + 1", "+ z * (n + 1) + n"), ("row lex all", "if R[i] == R[i + 1]: lex", "if True: lex"), ("col lex all", "if D[j] == D[j + 1]: lex", "if True: lex"),
 ("d off by one", "if t <= rowmin: L.append(P[i, k])", "if t <= rowmin + 1: L.append(P[i, k])"), ("A rowmin off", "if t <= rowmin: L.append(X(i, w))", "if t <= rowmin + 1: L.append(X(i, w))"),
 ("counter t-1", "[-X(i, j), -prev[t - 1], top]", "[-X(i, j), top]"), ("no row degrees", "bound=R[i], top_id", "bound=max(R[i] - 1, 0), top_id")]
if __name__ == "__main__":
    mode = sys.argv[2]
    if mode == "small": sys.exit(small(module(SRC), int(sys.argv[3]), int(sys.argv[4])))
    if mode == "planted": sys.exit(planted(module(SRC), int(sys.argv[3])))
    miss = 0
    for i, (nm, a, b) in enumerate(MUT):
        if len(sys.argv) > 4 and i % int(sys.argv[4]) != int(sys.argv[3]): continue
        assert SRC.count(a) == 1, nm
        e = module(SRC.replace(a, b)); w = "planted" if planted(e, 7, False, False) else "small" if small(e, 3, 3, False) or small(e, 3, 4, False) else None
        miss += w is None; print("mutant %-20s %s" % (nm, "caught by " + w if w else "MISSED"), flush=True)
    sys.exit(miss)
