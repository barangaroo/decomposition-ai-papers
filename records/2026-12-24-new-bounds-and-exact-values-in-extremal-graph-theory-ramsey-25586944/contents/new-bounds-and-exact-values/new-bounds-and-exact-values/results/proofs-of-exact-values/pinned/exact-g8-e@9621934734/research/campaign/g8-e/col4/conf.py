#!/usr/bin/env python3
"""Arrangements of the size-4 lines of a pair with row degrees 4^n4 3^n3, given that every size-4 line has score <= 5 or type A = (4,0)(4,0)(4,0)(3,0).  See PROOF3.md.
A line's score is 2a+f: a = number of its points of degree 4, f = number of size-4 lines meeting it."""
import itertools
def meets(j):
    """all sets of meeting points on lines 0..j-1: subsets of size >= 2, two of them sharing at most one line"""
    subs = [s for r in range(2, j + 1) for s in itertools.combinations(range(j), r)]; out = []
    def go(i, cur, used):
        out.append(tuple(cur))
        for k in range(i, len(subs)):
            e = set(itertools.combinations(subs[k], 2))
            if not e & used: go(k + 1, cur + [subs[k]], used | e)
    go(0, [], set()); return out
def configs(n4, n3, y, cap=5):
    """list of (k, a, M): k lines of type A; the other y-k lines have a[l] points of degree 4 and meet in M = ((lines), degree)...; one per isomorphism class"""
    res = []
    for k in range(1, y + 1):
        j = y - k; seen = set()
        for S in meets(j):
            if any(sum(l in s for s in S) > 4 for l in range(j)): continue
            f = [sum(len(s) - 1 for s in S if l in s) for l in range(j)]
            if any(x > cap for x in f): continue
            for D in itertools.product((3, 4), repeat=len(S)):
                if any(len(s) > d for s, d in zip(S, D)): continue
                lo = [sum(l in s and d == 4 for s, d in zip(S, D)) for l in range(j)]; hi = [4 - sum(l in s and d == 3 for s, d in zip(S, D)) for l in range(j)]
                for a in itertools.product(*[range(lo[l], min(hi[l], (cap - f[l]) // 2) + 1) for l in range(j)]):
                    s4 = 3 * k + sum(a) - sum(len(s) - 1 for s, d in zip(S, D) if d == 4); s3 = k + 4 * j - sum(a) - sum(len(s) - 1 for s, d in zip(S, D) if d == 3)
                    if s4 > n4 or s3 > n3: continue
                    c = min((tuple(a[q.index(i)] for i in range(j)), tuple(sorted((tuple(sorted(q[l] for l in s)), d) for s, d in zip(S, D)))) for q in itertools.permutations(range(j)))
                    if c not in seen: seen.add(c); res.append((k,) + c)
    return res
if __name__ == '__main__':
    for c in configs(18, 8, 6): print(c)
