#!/usr/bin/env python3
"""Validate encode_type.py.
(a) exhaustive: for all small (m,n), the set of column-degree types (non-increasing) of girth>=8 matrices, found by
    brute force with BFS-free direct cycle tests, equals the set of types for which the CNF is SAT (sb both and none).
(b) completeness on real witnesses: for every certificate graph in ../../results/bipartite-girth8-rect/certs with sides
    m<=n<=NMAX (first argument; optional second argument restricts m), the CNF with the witness's own column type is SAT (both orientations); models re-checked."""
import itertools, os, re, subprocess, sys, glob, tempfile
from pysat.solvers import Cadical153
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from encode_type import build
HERE = os.path.dirname(os.path.abspath(__file__))

def girth8(M):   # independent test on row sets: no 4-cycle, no 6-cycle
    m = len(M)
    for a, b in itertools.combinations(range(m), 2):
        if len(M[a] & M[b]) > 1: return False
    for a, b, c in itertools.combinations(range(m), 3):
        x, y, z = M[a] & M[b], M[b] & M[c], M[a] & M[c]
        if x and y and z and not (x == y == z): return False
    return True

def bfs_girth8(M, n):
    m = len(M); adj = [[m + j for j in r] for r in M] + [[i for i in range(m) if j in M[i]] for j in range(n)]
    for s in range(m + n):
        d = {s: 0}; par = {s: -1}; q = [s]
        for u in q:
            for v in adj[u]:
                if v == par[u]: continue
                if v in d:
                    if d[u] + d[v] + 1 < 8: return False
                else: d[v] = d[u] + 1; par[v] = u; q.append(v)
    return True

def types(M, n): return tuple(sorted((sum(j in r for r in M) for j in range(n)), reverse=True))

def solve(m, n, D, sb, rowmin=0):
    nv, cl = build(m, n, D, rowmin, sb)
    s = Cadical153(bootstrap_with=cl); r = s.solve()
    if r:
        mo = set(v for v in s.get_model() if v > 0)
        M = [frozenset(j for j in range(n) if i * n + j + 1 in mo) for i in range(m)]
        assert bfs_girth8(M, n) and [sum(j in q for q in M) for j in range(n)] == list(D) and min(map(len, M)) >= rowmin
    s.delete(); return r

def g6(line):
    b = [ord(c) - 63 for c in line.strip()]; N = b[0]; assert N < 63
    bits = [(x >> (5 - k)) & 1 for x in b[1:] for k in range(6)]
    E = []; t = 0
    for j in range(1, N):
        for i in range(j):
            if bits[t]: E.append((i, j))
            t += 1
    return N, E

for m, n in [] if len(sys.argv) > 2 else [(3, 3), (3, 4), (4, 3), (4, 4), (3, 5), (5, 3), (4, 5), (5, 4)]:
    ok = {}
    for rm in (0, 1, 2): ok[rm] = set()
    rows = [frozenset(c) for k in range(n + 1) for c in itertools.combinations(range(n), k)]
    # row multisets suffice (row order is irrelevant to the type)
    for M in itertools.combinations_with_replacement(rows, m):
        if girth8(M):
            assert bfs_girth8(M, n)
            for rm in (0, 1, 2):
                if min(map(len, M)) >= rm: ok[rm].add(types(M, n))
    cnt = 0
    for D in itertools.combinations_with_replacement(range(m, -1, -1), n):
        for rm in (0, 1, 2):
            for sb in ('both', 'none'):
                assert solve(m, n, D, sb, rm) == (D in ok[rm]), (m, n, D, sb, rm); cnt += 1
    print('exhaustive', m, n, 'types realised', len(ok[0]), 'CNFs', cnt, 'all agree', flush=True)

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 18
for f in sorted(glob.glob(HERE + '/../../results/bipartite-girth8-rect/certs/b46_m*_n*_e*.g6')):
    m, n, e = map(int, re.search(r'm(\d+)_n(\d+)_e(\d+)', f).groups())
    if n > NMAX or (len(sys.argv) > 2 and m != int(sys.argv[2])): continue
    N, E = g6(open(f).read().split()[0]); adj = [set() for _ in range(N)]
    for i, j in E: adj[i].add(j); adj[j].add(i)
    assert len(E) == e and N == m + n
    # bipartition with side sizes (m,n): first m vertices or found via component choice
    comps = []; seen = {}
    for s in range(N):
        if s in seen: continue
        seen[s] = 0; q = [s]
        for u in q:
            for v in adj[u]:
                if v not in seen: seen[v] = 1 - seen[u]; q.append(v)
                assert seen[v] != seen[u]
        comps.append(([u for u in q if seen[u] == 0], [u for u in q if seen[u] == 1]))
    for ch in itertools.product((0, 1), repeat=len(comps)):
        L = [u for c, h in zip(comps, ch) for u in c[h]]
        if len(L) == m: break
    else: raise SystemExit('no bipartition ' + f)
    R = [u for u in range(N) if u not in L]
    for A, B in ((L, R), (R, L)):
        D = tuple(sorted((len(adj[u]) for u in B), reverse=True))
        assert solve(len(A), len(B), D, 'both')
    print('witness', m, n, e, 'girth>=8 checked, both orientations SAT at own type', flush=True)
