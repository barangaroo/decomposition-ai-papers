#!/usr/bin/env python3
"""Independent enumeration of (column degrees, row degrees) pairs with F1-F3 written from the statements in FILTERS.md, compared
with g8-b's pairs.py.  Usage: ref_pairs.py G8B_DIR a,b [a,b ...]     (G8B_DIR: checkout of research/campaign/g8-b)"""
import sys, itertools
from collections import Counter
sys.path.insert(0, sys.argv[1])
from run_plan import load, job
import pairs as PR
def multisets(n, tot, lo, hi):                 # degree multisets as {deg: mult}, built upward from the smallest degree
    def go(d, left, t, acc):
        if left == 0:
            if t == 0: yield dict(acc)
            return
        if d > hi or left * d > t or left * hi < t: return
        for k in range(left + 1):
            if k * d > t: break
            yield from go(d + 1, left - k, t - k * d, acc + [(d, k)] if k else acc)
    yield from go(lo, n, tot, [])
def low(M, r):                                 # sum of the r smallest (degree-1)
    s = 0
    for d in sorted(M):
        k = min(r, M[d]); s += k * (d - 1); r -= k
        if not r: break
    return s
def lowdeg(M, r): return low(M, r) + r
def F1(A, B, nb): return all(low(B, r) * (min(A) - 1) <= nb - r for r in A)
def F2(R, D, m, n, e):                         # min of sum over edges (r-1)(c-1): transport between edge-end multisets, opposite order
    a = sorted(R); b = sorted(D, reverse=True); ca = {r: r * R[r] for r in a}; cb = {d: d * D[d] for d in b}; i = j = 0; tot = 0
    while i < len(a) and j < len(b):
        k = min(ca[a[i]], cb[b[j]]); tot += k * (a[i] - 1) * (b[j] - 1); ca[a[i]] -= k; cb[b[j]] -= k
        if not ca[a[i]]: i += 1
        if not cb[b[j]]: j += 1
    return tot <= m * n - e
if __name__ == "__main__":
    U, P = load(); bad = 0
    for s in sys.argv[2:]:
        m, n, e, cm, rm, c, r = job(*map(int, s.split(",")), U, P); assert cm >= 1 and rm >= 1
        g = lambda a, b: U[min(a, b), max(a, b)]
        Rs = [(R, [lowdeg(R, q) for q in range(5)]) for R in multisets(m, e, rm, n)]; mine = set(); tot = 0
        for D in multisets(n, e, cm, m):
            ld = [lowdeg(D, q) for q in range(5)]
            for R, lr in Rs:
                tot += 1
                if any(e - lr[x] - ld[y] > g(m - x, n - y) for x in range(5) for y in range(5) if x + y): continue
                if F1(R, D, n) and F1(D, R, m) and F2(R, D, m, n, e): mine.add((tuple(sorted(D.items())), tuple(sorted(R.items()))))
        L = list(PR.pairs(m, n, e, cm, rm, U)); th = {(tuple(sorted(Counter(D).items())), tuple(sorted(Counter(R).items()))) for D, R in L}
        ok = th == mine and len(L) == len(th); bad += not ok
        print("%s rows %d cols %d e=%d: %d pairs before filters, survivors mine %d theirs %d %s" % (s, m, n, e, tot, len(mine), len(L), "EQUAL" if ok else "DIFFER"), flush=True)
    sys.exit(bad)
