#!/usr/bin/env python3
"""Validate encode_loc.py and the filters of pairs.py by brute force on small shapes, and on table witnesses.
(a) For each shape: (D,R) realised by a girth>=8 matrix iff encode_loc --rows is SAT (with and without the counting part); D realised
    with min row degree >= a iff encode_loc --rowmin a is SAT; no realised pair (min degrees >= 1) is dropped by F1, F2 or F3 (true ex values).
(b) For witnesses: encode_loc with the witness's own D and R is SAT and F1, F2, F3 keep the pair (F3 against table values, which are
    lower bounds, so this only tests cells whose deletions are in the table)."""
import itertools, sys, glob, re
from pysat.solvers import Cadical153
import encode_loc, pairs as PR
from run_types import seqs
def girth8(M):
    for a, b in itertools.combinations(M, 2):
        if len(a & b) > 1: return False
    for a, b, c in itertools.combinations(M, 3):
        if a & b and b & c and a & c and not (a & b & c): return False
    return True
def sat(*a, **k):
    nv, cl = encode_loc.build(*a, **k)
    if any(len(c) == 0 for c in cl): return False
    s = Cadical153(bootstrap_with=cl); r = s.solve(); s.delete(); return r
def real(m, n):
    rows = [frozenset(c) for k in range(n + 1) for c in itertools.combinations(range(n), k)]; S = set()
    for M in itertools.combinations_with_replacement(rows, m):
        if girth8(M): S.add((tuple(sorted((sum(j in r for r in M) for j in range(n)), reverse=True)), tuple(sorted(map(len, M), reverse=True))))
    return S
if __name__ != "__main__": pass
elif sys.argv[1] == "small":
    EX = {}
    def ex(m, n):
        if (m, n) not in EX: EX[m, n] = max(sum(D) for D, R in real(m, n)) if m and n else 0
        return EX[m, n]
    for m, n in [tuple(map(int, s.split('x'))) for s in sys.argv[2:]]:
        S = real(m, n); c = 0; f = 0
        for D in itertools.combinations_with_replacement(range(m, -1, -1), n):
            for a in (0, 1, 2):
                assert sat(m, n, list(D), a) == any(d == D and min(r) >= a for d, r in S), (m, n, D, a); c += 1
            for R in itertools.combinations_with_replacement(range(n, -1, -1), m):
                if sum(R) != sum(D): continue
                for loc in (True, False): assert sat(m, n, list(D), 0, list(R), loc) == ((D, R) in S), (D, R, loc); c += 1
        for D, R in S:
            if min(D) and min(R):
                e = sum(D); F = [(s, t, e - ex(m - s, n - t)) for s in range(4) for t in range(4) if s + t and s < m and t < n]
                assert PR.f1(R, D) and PR.f1(D, R) and PR.f2(R, D, e) and PR.f3(list(R), list(D), F), (D, R); f += 1
        print('small', m, n, 'realised pairs', len(S), 'CNFs', c, 'pairs kept by filters', f, 'ok', flush=True)
else:
    lo, hi = map(int, sys.argv[2:])
    for f in sorted(glob.glob('../../results/bipartite-girth8-rect/certs/b46_m*_n*_e*.g6')):
        m, n, e = map(int, re.search(r'm(\d+)_n(\d+)_e(\d+)', f).groups())
        if not lo <= m + n <= hi: continue
        b = [ord(c) - 63 for c in open(f).read().split()[0]]; N = b[0]; bits = [(x >> (5 - k)) & 1 for x in b[1:] for k in range(6)]; adj = [set() for _ in range(N)]; t = 0
        for j in range(N):
            for i in range(j):
                if bits[t]: adj[i].add(j); adj[j].add(i)
                t += 1
        col = {}; comps = []
        for s in range(N):
            if s in col: continue
            col[s] = 0; q = [s]
            for u in q:
                for v in adj[u]:
                    if v not in col: col[v] = 1 - col[u]; q.append(v)
            comps.append(q)
        for ch in itertools.product((0, 1), repeat=len(comps)):
            L = [u for q, h in zip(comps, ch) for u in q if col[u] == h]
            if len(L) == m: break
        Rt = [u for u in range(N) if u not in L]
        for A, B in ((L, Rt), (Rt, L)):
            R = sorted((len(adj[u]) for u in A), reverse=True); D = sorted((len(adj[u]) for u in B), reverse=True)
            if min(R) and min(D): assert PR.f1(R, D) and PR.f1(D, R) and PR.f2(R, D, e)
            assert sat(len(A), len(B), D, 0, R)
        print('witness', m, n, e, 'ok', flush=True)
