#!/usr/bin/env python3
"""Check the lower-bound graphs of the three rectangular tables (Section 3). Standard library only.
For each row: decode the graph, find a bipartition with parts m and n, compare the edge count and the girth.
The upper bounds need the Afzaly-McKay lists, which are not included."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv, os, sys
from collections import deque
H = os.path.dirname(os.path.abspath(__file__))
def g6(s):
    d = [ord(c)-63 for c in s.strip()]; assert all(0 <= x < 64 for x in d)
    if d[0] == 63: assert d[1] < 63; n = d[1] << 12 | d[2] << 6 | d[3]; d = d[4:]
    else: n = d[0]; d = d[1:]
    bits = [x >> k & 1 for x in d for k in range(5, -1, -1)]
    A = [set() for _ in range(n)]; i = 0
    for v in range(n):
        for u in range(v):
            if bits[i]: A[u].add(v); A[v].add(u)
            i += 1
    assert len(bits)-i < 6 and not any(bits[i:]); return A
def girth(A):
    best = 10**9
    for s in range(len(A)):
        D = {s: 0}; P = {s: -1}; Q = deque([s])
        while Q:
            u = Q.popleft()
            for w in A[u]:
                if w not in D: D[w] = D[u]+1; P[w] = u; Q.append(w)
                elif P[u] != w: best = min(best, D[u]+D[w]+1)
    return best
def parts(A):
    seen = {}; sums = {0}
    for s in range(len(A)):
        if s in seen: continue
        seen[s] = 0; Q = [s]; c = [1, 0]
        while Q:
            u = Q.pop()
            for w in A[u]:
                if w not in seen: seen[w] = 1-seen[u]; c[seen[w]] += 1; Q.append(w)
                elif seen[w] == seen[u]: return set()
        sums = {x+y for x in sums for y in c}
    return sums
bad = tot = 0
for d, g in (('bipartite-girth8-rect', 8), ('bipartite-girth10-rect', 10), ('zarankiewicz-rect', 6)):
    k = 0
    for r in csv.DictReader(open(f'{H}/results/{d}/exact_table.csv')):
        A = g6(open(f"{H}/results/{d}/{r['cert']}").read()); m, n, e = int(r['m']), int(r['n']), int(r['ex'])
        ok = len(A) == m+n and sum(map(len, A)) == 2*e and girth(A) >= g and m in parts(A); k += ok; tot += 1; bad += not ok
        if not ok: print('FAIL', d, r['cert'])
    print(d, k, 'graphs valid')
print('RESULT:', 'ALL PASS' if not bad else 'FAILURES', tot); sys.exit(bad > 0)
