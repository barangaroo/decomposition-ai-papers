#!/usr/bin/env python3
"""Validation of encode.py (stdlib + pysat; networkx used only as a second girth check).

 1. Exact model-count equivalence on tiny boards (no symmetry breaking, E=0):
    #{m x n 0/1 matrices of girth >= 10} (brute force) == #{projections of CNF models on x}.
 2. Small cells: ex(m,n) from an independent exhaustive search (no SAT), then the CNF
    with full symmetry breaking must be SAT at ex and UNSAT at ex+1.
 3. Table cells given on the command line as m,n,ex: CNF SAT at ex; the model must pass
    the BFS girth checker and networkx.girth.
 4. Degree-bound option: small cells SAT at ex / UNSAT at ex+1 with rowmin/colmin derived
    from the exhaustive values; table cells given as deg:m,n,ex,rowmin,colmin SAT at ex with
    girth >= 10 (rowmin = ex - certified ex(m-1,n), etc.).
 5. Pair bounds: exact unary counters on random inputs; small cells SAT at ex / UNSAT at
    ex+1 with edgesum/rowpair/colpair from exhaustive values; table cells given as
    pair:m,n,ex,rowmin,colmin,edgesum,rowpair,colpair SAT at ex with girth >= 10.
Usage: python3 validate.py [m,n,ex ...] [deg:m,n,ex,rowmin,colmin ...] [pair:...]
"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import itertools
import os
import sys
from collections import deque

from pysat.solvers import Cadical153

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import encode  # noqa: E402


def girth_bip(m, n, edges):
    """Girth of the bipartite graph (rows 0..m-1, cols m..m+n-1); inf if forest."""
    N = m + n
    adj = [[] for _ in range(N)]
    for a, j in edges:
        adj[a].append(m + j)
        adj[m + j].append(a)
    best = float("inf")
    for s in range(N):
        dist = [-1] * N
        par = [-1] * N
        dist[s] = 0
        dq = deque([s])
        while dq:
            u = dq.popleft()
            for w in adj[u]:
                if dist[w] < 0:
                    dist[w] = dist[u] + 1
                    par[w] = u
                    dq.append(w)
                elif w != par[u]:
                    best = min(best, dist[u] + dist[w] + 1)
    return best


def nx_girth(m, n, edges):
    import networkx as nx
    G = nx.Graph()
    G.add_nodes_from(range(m + n))
    G.add_edges_from((a, m + j) for a, j in edges)
    return nx.girth(G)


def solve(enc, x, limit=None):
    with Cadical153(bootstrap_with=enc.clauses) as s:
        if not s.solve():
            return None
        mod = set(l for l in s.get_model() if l > 0)
        return [(a, j) for a in range(len(x)) for j in range(len(x[0])) if x[a][j] in mod]


def count_models(m, n):
    enc, x = encode.build(m, n, 0, sym="none")
    xs = [v for row in x for v in row]
    cnt = 0
    with Cadical153(bootstrap_with=enc.clauses) as s:
        while s.solve():
            mod = set(l for l in s.get_model() if l > 0)
            cnt += 1
            s.add_clause([-v if v in mod else v for v in xs])
    return cnt


def brute_count(m, n):
    cnt = 0
    for bits in range(1 << (m * n)):
        edges = [(k // n, k % n) for k in range(m * n) if bits >> k & 1]
        if girth_bip(m, n, edges) >= 10:
            cnt += 1
    return cnt


def exhaustive_ex(m, n):
    """Independent ex(m,n): DFS over rows as bitmasks, rows non-increasing as integers
    (pure row-permutation symmetry), pruning by girth of the partial graph."""
    best = [-1]
    masks = list(range(1 << n))[::-1]
    pc = [bin(v).count("1") for v in range(1 << n)]

    def edges_of(rows):
        return [(a, j) for a, r in enumerate(rows) for j in range(n) if r >> j & 1]

    def rec(rows, maxmask, tot):
        k = len(rows)
        if tot + (m - k) * n <= best[0]:
            return
        if k == m:
            best[0] = tot
            return
        for r in masks:
            if r > maxmask:
                continue
            if tot + pc[r] * (m - k) <= best[0]:
                # rows below are <= r as integers but may have more bits; no prune here
                pass
            if any(pc[r & q] > 1 for q in rows):
                continue
            new = rows + [r]
            if girth_bip(len(new), n, edges_of(new)) < 10:
                continue
            rec(new, r, tot + pc[r])

    rec([], (1 << n) - 1, 0)
    return best[0]


# table cells at E = ex with the degree bounds the driver would derive from certified cells
DEG = []
PAIR = []


def main():
    ok = True
    for a in [a for a in sys.argv[1:] if a.startswith("deg:")]:
        DEG.append(tuple(map(int, a[4:].split(","))))
    for a in [a for a in sys.argv[1:] if a.startswith("pair:")]:
        PAIR.append(tuple(map(int, a[5:].split(","))))
    sys.argv = [a for a in sys.argv if not a.startswith(("deg:", "pair:"))]
    print("== 1. model-count equivalence (no symmetry breaking) ==")
    for (m, n) in [(2, 3), (3, 3), (3, 4), (4, 4), (3, 5)]:
        b = brute_count(m, n)
        s = count_models(m, n)
        print("  %dx%d brute=%d sat=%d %s" % (m, n, b, s, "OK" if b == s else "FAIL"))
        ok &= b == s
    print("== 2. small cells: exhaustive ex vs SAT(ex) / UNSAT(ex+1), full symmetry breaking ==")
    for (m, n) in [(4, 6), (5, 5), (5, 6), (6, 6)]:
        ex = exhaustive_ex(m, n)
        for sym in ("both", "row", "none"):
            e1, x1 = encode.build(m, n, ex, sym)
            mod = solve(e1, x1)
            g = girth_bip(m, n, mod) if mod else None
            e2, x2 = encode.build(m, n, ex + 1, sym)
            mod2 = solve(e2, x2)
            good = mod is not None and len(mod) >= ex and g >= 10 and mod2 is None
            print("  (%d,%d) ex=%d sym=%s: SAT@ex=%s girth=%s UNSAT@ex+1=%s %s"
                  % (m, n, ex, sym, mod is not None, g, mod2 is None, "OK" if good else "FAIL"))
            ok &= good
    print("== 3. table cells: SAT at ex, model girth >= 10 ==")
    for arg in sys.argv[1:]:
        m, n, ex = map(int, arg.split(","))
        e1, x1 = encode.build(m, n, ex)
        mod = solve(e1, x1)
        if mod is None:
            print("  (%d,%d) ex=%d: UNSAT  FAIL" % (m, n, ex))
            ok = False
            continue
        g1 = girth_bip(m, n, mod)
        g2 = nx_girth(m, n, mod)
        good = len(mod) >= ex and g1 >= 10 and g2 >= 10
        print("  (%d,%d) ex=%d: SAT edges=%d girth_bfs=%s girth_nx=%s %s"
              % (m, n, ex, len(mod), g1, g2, "OK" if good else "FAIL"))
        ok &= good
    print("== 4. degree-bound option (rowmin/colmin = E - ex of the cell with one vertex less) ==")
    small = {(4, 6): 9, (5, 5): 10, (5, 6): 11, (6, 6): 12}
    for (m, n), ex in [((5, 6), 11), ((6, 6), 12)]:
        for E, want in ((ex, True), (ex + 1, False)):
            rmin = E - small[(min(m - 1, n), max(m - 1, n))]
            cmin = E - small[(min(m, n - 1), max(m, n - 1))]
            e1, x1 = encode.build(m, n, E, rowmin=rmin, colmin=cmin)
            mod = solve(e1, x1)
            good = (mod is not None) == want and (mod is None or girth_bip(m, n, mod) >= 10)
            print("  (%d,%d) E=%d rowmin=%d colmin=%d: %s %s" % (m, n, E, rmin, cmin,
                  "SAT" if mod else "UNSAT", "OK" if good else "FAIL"))
            ok &= good
    for arg in DEG:
        m, n, E, rmin, cmin = arg
        e1, x1 = encode.build(m, n, E, rowmin=rmin, colmin=cmin)
        mod = solve(e1, x1)
        g1 = girth_bip(m, n, mod) if mod else None
        g2 = nx_girth(m, n, mod) if mod else None
        good = mod is not None and len(mod) >= E and g1 >= 10 and g2 >= 10
        print("  (%d,%d) E=ex=%d rowmin=%d colmin=%d: %s edges=%s girth_bfs=%s girth_nx=%s %s"
              % (m, n, E, rmin, cmin, "SAT" if mod else "UNSAT", len(mod) if mod else None,
                 g1, g2, "OK" if good else "FAIL"))
        ok &= good
    print("== 5. pair bounds (edgesum/rowpair/colpair) and exact unary counters ==")
    import random
    rnd = random.Random(1)
    bad = 0
    for trial in range(300):
        L = rnd.randint(1, 9)
        T = rnd.randint(1, 10)
        enc = encode.Enc()
        vec = [enc.new() for _ in range(L)]
        ge = encode.unary_counter(enc, vec, T)
        val = [rnd.random() < 0.5 for _ in range(L)]
        with Cadical153(bootstrap_with=enc.clauses) as s:
            assert s.solve(assumptions=[v if b else -v for v, b in zip(vec, val)])
            mod = set(l for l in s.get_model() if l > 0)
        cnt = sum(val)
        for t in range(1, T + 1):
            lit = ge[t]
            got = (lit in mod) if lit not in (False, None) else (lit is None)
            bad += got != (cnt >= t)
    print("  unary counters: 300 random checks, mismatches=%d %s" % (bad, "OK" if bad == 0 else "FAIL"))
    ok &= bad == 0
    def kv(m, n):
        if m == 0 or n == 0:
            return 0
        return small.get((min(m, n), max(m, n)))
    small[(4, 4)] = 7
    small[(4, 5)] = 8
    small[(3, 6)] = 8
    small[(4, 6)] = 9
    for (m, n), ex in [((5, 6), 11), ((6, 6), 12)]:
        for E, want in ((ex, True), (ex + 1, False)):
            es = E + 1 - kv(m - 1, n - 1)
            rp = E - kv(m - 2, n)
            cp = E - kv(m, n - 2)
            e1, x1 = encode.build(m, n, E, edgesum=es, rowpair=rp, colpair=cp)
            mod = solve(e1, x1)
            good = (mod is not None) == want and (mod is None or girth_bip(m, n, mod) >= 10)
            print("  (%d,%d) E=%d edgesum=%d rowpair=%d colpair=%d: %s %s"
                  % (m, n, E, es, rp, cp, "SAT" if mod else "UNSAT", "OK" if good else "FAIL"))
            ok &= good
    for arg in PAIR:
        m, n, E, rmin, cmin, es, rp, cp = arg
        e1, x1 = encode.build(m, n, E, rowmin=rmin, colmin=cmin, edgesum=es, rowpair=rp, colpair=cp)
        mod = solve(e1, x1)
        g1 = girth_bip(m, n, mod) if mod else None
        g2 = nx_girth(m, n, mod) if mod else None
        good = mod is not None and len(mod) >= E and g1 >= 10 and g2 >= 10
        print("  (%d,%d) E=ex=%d rowmin=%d colmin=%d edgesum=%d rowpair=%d colpair=%d: %s girth_bfs=%s girth_nx=%s %s"
              % (m, n, E, rmin, cmin, es, rp, cp, "SAT" if mod else "UNSAT", g1, g2,
                 "OK" if good else "FAIL"))
        ok &= good
    print("ALL OK" if ok else "SOME FAILURES")


if __name__ == "__main__":
    main()
