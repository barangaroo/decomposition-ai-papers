"""Referee's own case enumeration, written from README Lemmas 1-4 only (no import of shapes.py).
usage: ref_enum.py M N E r2 c2 [-l]"""
import sys
from itertools import combinations_with_replacement as cwr
from collections import Counter

def partitions(total, n, lo, hi):
    """multisets (nonincreasing) of n ints in [lo,hi] with given sum; built from counts of each value"""
    def go(v, n, total):
        if v == lo:
            if total == n * lo: yield (lo,) * n
            return
        for c in range(n + 1):
            r = total - c * v
            if r < (n - c) * lo: break
            if r > (n - c) * (v - 1): continue
            for t in go(v - 1, n - c, r): yield (v,) * c + t
    if n == 0: return [()] if total == 0 else []
    if total < 0: return []
    return list(go(hi, n, total))

def minsum(total, n, lo):
    """min of sum d(d-1) over n integers >= lo with the given sum (greedy: raise the smallest), None if impossible"""
    if n == 0: return 0 if total == 0 else None
    if total < lo * n: return None
    d = [lo] * n; i = 0
    for _ in range(total - lo * n): d[i % n] += 1; i += 1
    return sum(x * (x - 1) for x in d)

def all_shapes(M, N, r2, c2):
    kc, kr = (M + 2*r2 + c2)//5, (N + 2*c2 + r2)//5
    clo = 2 if c2 else 3
    for k0 in range(clo, kc + 1):
        # each root row: multiset of 1or2..kr-1 children sizes
        tup = [tuple(sorted(t, reverse=True)) for L in range(1 if r2 else 2, kr)
               for t in cwr(range(clo, kc + 1), L) if sum(t) - L <= M - k0]
        tup.sort(key=lambda t: sum(t) - len(t))
        W = [sum(t) - len(t) for t in tup]
        def go(i, start, left, acc):
            if i == 0: yield acc; return
            for z in range(start, len(tup)):
                if W[z] * i > left: break            # weights ascending: all later ones at least W[z]
                yield from go(i - 1, z, left - W[z], acc + [tup[z]])
        for s in go(k0, 0, M - k0, []):
            if 1 + sum(map(len, s)) > N: continue
            if sum(len(t) == 1 for t in s) > r2: continue
            if (k0 == 2) + sum(t.count(2) for t in s) > c2: continue
            yield tuple(sorted(s, reverse=True))

def cap(M, k0, w0, k): return min(M - k, w0 if k >= k0 else w0 - 1)

def ok_ab(M, N, r2, c2, s):
    k0 = len(s); w0 = sum(k-1 for t in s for k in t); allkids = sum(map(len, s))
    for t in s:
        for p, k in enumerate(t):
            w = (k0-1) + sum(kk-1 for q, kk in enumerate(t) if q != p) + 4*(k-1) - (2*r2 + c2)
            if w > cap(M, k0, w0, k): return False
        leaves = sum(k-1 for k in t)
        if 1 + allkids + 2*leaves - r2 > N: return False     # root, all children, >=2 further columns per leaf
    return True

def ok_c(M, N, E, r2, c2, s, q):
    kc, kr = (M + 2*r2 + c2)//5, (N + 2*c2 + r2)//5
    k0 = len(s); kids = [k for t in s for k in t]; w0 = sum(kids) - len(kids)
    ones2 = (k0 == 2) + kids.count(2) + q.count(2)
    if ones2 > c2: return False
    ex = 0
    for t in s:
        for k in (k0,) + t: ex += (k-1) * len(t)       # (k_c-1)(d_a-1), d_a = len(t)+1
    rest = E - k0 - len(kids)
    nr = M - k0
    colpart = sum(2*(k-1)*(k-1) for k in kids) + sum(2*k*(k-1) for k in q)   # sum of 2K over edges off the root rows
    best = None
    for z in range(r2 - sum(len(t) == 1 for t in s) + 1):
        ms = minsum(rest - 2*z, nr - z, 3)
        if ms is None: continue
        v = 2*(ms + 2*z) - 2*z*(kc-3)
        best = v if best is None else min(best, v)
    if best is None: return False
    low = ex + colpart + best - 4*rest - 2*ones2*(kr-3)
    return low <= w0 + sum(cap(M, k0, w0, k) for k in kids + list(q))

def in_list(M, N, E, r2, c2, s, q):
    """is (s,q) a listed case: direct test of the conditions"""
    kc, kr = (M + 2*r2 + c2)//5, (N + 2*c2 + r2)//5; lo = 2 if c2 else 3
    ks = [len(s)] + [k for t in s for k in t] + list(q)
    return (all(lo <= k <= kc for k in ks) and len(ks) == N and sum(ks) == E and len(s) + sum(k-1 for t in s for k in t) <= M
            and all((1 if r2 else 2) <= len(t) <= kr-1 for t in s) and sum(len(t) == 1 for t in s) <= r2
            and ok_ab(M, N, r2, c2, s) and ok_c(M, N, E, r2, c2, s, q))

def cases(M, N, E, r2, c2, stat=None):
    kc = (M + 2*r2 + c2)//5; stat = Counter() if stat is None else stat
    for s in all_shapes(M, N, r2, c2):
        stat['shapes'] += 1
        ab = ok_ab(M, N, r2, c2, s)
        stat['shapes_ab'] += ab
        if not ab: continue
        kids = [k for t in s for k in t]
        for q in partitions(E - len(s) - sum(kids), N - 1 - len(kids), 2 if c2 else 3, kc):
            stat['raw'] += 1
            if ok_c(M, N, E, r2, c2, s, q): stat['cases'] += 1; yield s, q

D = '0123456789abcdefghijklmnopqrstuvwxyz'
def show(c): return '/'.join(''.join(D[k] for k in t) for t in c[0]), ''.join(D[k] for k in c[1]) or '-'
if __name__ == '__main__':
    a = tuple(map(int, sys.argv[1:6])); st = Counter()
    L = [show(c) for c in cases(*a, stat=st)]
    print(a, dict(st), 'distinct', len(set(L)))
    if '-l' in sys.argv: [print(*x) for x in sorted(L)]
