#!/usr/bin/env python3
"""Check every graph listed in results/biregular-cages/results.csv (Python standard library only):
simple, order n_found, degree set exactly {r,m}, girth exactly g; and n_found lies between the listed bounds."""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv, os, sys
H = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'biregular-cages'); bad = 0
def g6(s):
    s = s.strip(); s = s[10:] if s.startswith('>>graph6<<') else s
    d = [ord(c)-63 for c in s]; assert all(0 <= x < 64 for x in d)
    if d[0] == 63: n = d[1] << 12 | d[2] << 6 | d[3]; d = d[4:]
    else: n = d[0]; d = d[1:]
    assert len(d) == -(-n*(n-1)//12)
    bits = [x >> k & 1 for x in d for k in range(5, -1, -1)]; A = [set() for _ in range(n)]; i = 0
    for v in range(n):
        for u in range(v):
            if bits[i]: A[u].add(v); A[v].add(u)
            i += 1
    return A
def girth(A):
    best = 10**9
    for s in range(len(A)):
        D = {s: 0}; P = {s: -1}; Q = [s]
        for u in Q:
            if 2*D[u] >= best: break
            for w in A[u]:
                if w not in D: D[w] = D[u]+1; P[w] = u; Q.append(w)
                elif P[u] != w: best = min(best, D[u]+D[w]+1)
    return best
n = strong = 0
for r in csv.DictReader(open(os.path.join(H, 'results.csv'))):
    A = g6(open(os.path.join(H, r['certificate'])).read()); f = int(r['n_found']); n += 1
    ok = len(A) == f and {len(a) for a in A} == {int(r['r']), int(r['m'])} and girth(A) == int(r['g']) and int(r['moore_lower_bound']) <= f
    if r['classification'].startswith('NEW'): ok = ok and f < int(r['best_prior_upper'])
    strong += r['classification'] == 'NEW-STRONG'; bad += not ok
    print('ok  ' if ok else 'FAIL', (int(r['r']), int(r['m']), int(r['g'])), f, r['classification'])
print('RESULT:', 'FAILED' if bad else f'ALL PASS ({n} graphs, {strong} in class A)'); sys.exit(bool(bad))
