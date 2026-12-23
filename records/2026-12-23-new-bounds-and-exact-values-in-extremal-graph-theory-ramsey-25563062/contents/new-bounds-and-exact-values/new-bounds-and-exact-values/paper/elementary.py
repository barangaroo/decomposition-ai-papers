#!/usr/bin/env python3
"""Which values marked 'new' in the three rectangular tables follow from elementary arguments (Section 3.1)?
Computes upper bounds for ex(m,n) with girth >= 8, girth >= 10, and for C4 only, using nothing but
 - the star bound n + f_k(m) (Neuwirth 2001 for girth 8; f_4 = OEIS A006856 for girth 10),
 - deleting a vertex of minimum degree,
 - the average-degree Moore bounds of Neuwirth (2001, Theorem 1(i), girth 8) and Hoory (2002, minimum degree >= 2),
 - counting pairs of vertices joined by paths of 2, 3 or 4 edges, and the size of a ball around a vertex,
and, in a second pass, the totals E(N) published by Afzaly and McKay (their size only, not the completeness of the lists).
Usage: python3 elementary.py RESULTS_DIR"""
import sys as _sys_guard
if not __debug__:
    _sys_guard.exit("This checker relies on assert statements; run it without python -O.")
import csv, os, re, sys
from functools import lru_cache
from fractions import Fraction
BIG = 10**9; F4 = [0,0,1,2,3,5,6,8,10,12,15,16,18,21,23,26,28,31,34,38,41,44,47,50,54]
STAR = {4: lambda k: BIG, 8: lambda k: k*k//4, 10: lambda k: F4[k] if k < len(F4) else BIG}
TABLE = {4: 'zarankiewicz-rect', 8: 'bipartite-girth8-rect', 10: 'bipartite-girth10-rect'}
def table(R, g): return list(csv.DictReader(open(os.path.join(R, TABLE[g], 'exact_table.csv'))))
def key(r): return int(r['m']), int(r['n'])
def totals(R, g):
    E = {}
    if g == 8:
        for l in open(os.path.join(R, TABLE[8], 'verification', 'VERIFY_independent.txt')):
            x = re.match(r'\s*N=\s*(\d+)\s+E=\s*(\d+)\s+mark=', l)
            if x: E[int(x[1])] = int(x[2])
    else:
        for r in table(R, g):
            x = re.search(r'E\(N\)=(\d+)', r['upper_bound_from']) or re.search(r'\(E=(\d+)\)', r['upper_bound_from'])
            if x: assert E.setdefault(sum(key(r)), int(x[1])) == int(x[1])
    return E
def bal(e, k):
    """least value of sum d(d-1) over k degrees with sum e"""
    q, r = divmod(e, k); return r*(q+1)*q + (k-r)*q*(q-1)
def moore(g, m, n, e):
    """Hoory's inequality for girth g; for g = 8 it is equivalent to Neuwirth's cubic"""
    a, b = Fraction(e, m), Fraction(e, n); h = lambda x, y: sum((y-1)**((i+1)//2)*(x-1)**(i//2) for i in range(g//2))
    return h(a, b) <= m and h(b, a) <= n
def bound(g, E):
    @lru_cache(None)
    def U(m, n):
        if m > n: m, n = n, m
        if m < 2: return m*n
        x, y = U(m-1, n), U(m, n-1)
        e = min(n+STAR[g](m), m+STAR[g](n), E.get(m+n, BIG), m*n, x*m//(m-1), y*n//(n-1))
        while impossible(m, n, e, x, y): e -= 1
        return e
    def impossible(m, n, e, x, y):
        p, q = max(0, e-x), max(0, e-y)                      # minimum degrees of the m-side and the n-side
        if p*m > e or q*n > e: return True
        if bal(e, n) > m*(m-1) or bal(e, m) > n*(n-1): return True        # paths with 2 edges
        if g == 4: return False
        if min(p, q) >= 2 and not moore(g, m, n, e): return True
        if g == 8 and e**3-(m+n)*e*e+2*m*n*e-m*m*n*n > 0: return True
        a, b = max(p-1, 0), max(q-1, 0)
        def largest(M, N, a, b):                             # largest degree on the M-side allowed by its ball
            D = 0
            while D < N and 1+(D+1)*b*(1+(a*b if g == 10 else 0)) <= M and (D+1)*(1+a*b) <= N: D += 1
            return D
        P, Q = largest(m, n, a, b), largest(n, m, b, a)
        if P*m < e or Q*n < e or P < p or Q < q: return True
        r, c = bal(e, m), bal(e, n)                          # paths with 3 edges, (s-u)(t-v) >= 0
        lo = max([0, (Q-1)*r+(P-1)*c-(P-1)*(Q-1)*e] + [(v-1)*r+(u-1)*c-(u-1)*(v-1)*e for u in range(1, p+1) for v in range(1, q+1)])
        if lo > m*n-e: return True
        return g == 10 and (c+r*b*b > m*(m-1) or r+c*a*a > n*(n-1))       # paths with 4 edges
    return U
def settled(R, g):
    """(values settled without list data, further values settled by the totals E(N), least gap of the others)"""
    T = table(R, g); U0, U1 = bound(g, {}), bound(g, totals(R, g)); el, tot, gap = set(), set(), []
    for r in T:
        k, e = key(r), int(r['ex']); assert U0(*k) >= e and U1(*k) >= e, (g, k)
        if not r['new'].startswith('yes'): continue
        if U0(*k) == e: el.add(k)
        elif U1(*k) == e: tot.add(k)
        else: gap.append(U1(*k)-e)
    return el, tot, gap
if __name__ == '__main__':
    n = []
    for g in (8, 10, 4):
        el, tot, gap = settled(sys.argv[1], g); n += [len(el), len(tot), len(gap)]
        print({8: 'girth 8', 10: 'girth 10', 4: 'C4'}[g], '| elementary:', *sorted(el), '| from E(N):', *sorted(tot), '|', len(gap), 'others, gaps', set(gap))
    ok = n == [4, 8, 59, 18, 0, 55, 3, 0, 2]
    print('RESULT:', 'ALL PASS (25 elementary, 8 from published totals, 116 remain)' if ok else f'COUNTS CHANGED {n}'); sys.exit(not ok)
