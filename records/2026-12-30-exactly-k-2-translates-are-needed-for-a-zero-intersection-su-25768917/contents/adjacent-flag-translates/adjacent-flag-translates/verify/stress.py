#!/usr/bin/env python3
"""Attempts to break the theorem: random label lists of every span dimension from 1 to N with repeats and mixed Gram matrices,
and the cases outside its range, where the statement must fail as described in the paper."""
import sys
if not __debug__:
    sys.exit("Run without -O.")
from math import comb
import numpy as np
import spaces as s
MUT = '--mutate' in sys.argv      # deliberate error: count labels instead of the dimension of their span
P = s.P
def rank(L): return len(s.rref(np.array(L))[1])
def many(kind, tries):
    def f(n, k, rng):
        e = np.eye(n, dtype=np.int64); h = n//2
        for t in range(tries):
            r = 1 + t % n; out = []
            if kind == 'A':
                B = rng.integers(0, P, (r, n)); out = [rng.integers(0, 3, r) @ B % P for _ in range(k+4)]
            else:                                 # small signed sums of basis vectors, isotropic for both forms
                pool = [e[i] for i in range(2*h)] + [e[i]+e[j] for i in range(h) for j in range(i+1, h)] + \
                       [e[i]-e[h+j] for i in range(h) for j in range(h) if i != j]
                if n % 2: pool.append(e[0] - pow(2, P-2, P)*e[h] + e[-1])
                sub = [pool[i] for i in rng.choice(len(pool), r, replace=False)]
                if r == n: sub = [f[0] for f in s.frames(kind, n, 0, n, rng)] if kind == 'B' else list(rng.integers(0, P, (n, n)))
                out = sub + [sub[i] for i in rng.integers(0, r, 2)]
            L = [v % P for v in out if (v % P).any()]
            if L: LISTS[t] = L; yield t, L
    return f
count = zero = 0
for kind, n, k, m, d, tries in [('A',3,1,1,2,20),('A',4,2,1,1,30),('A',5,3,1,1,30),('A',5,2,1,1,25),
                                ('C',6,1,1,1,40),('B',5,1,1,1,40),('B',6,1,1,1,40),('B',7,2,1,1,28)]:
    LISTS = {}; N, r = s.run(kind, n, k, m, d, many(kind, tries), seed=11)
    assert {rank(L) for L in LISTS.values()} == set(range(1, n+1)), 'every span dimension occurs'
    for t, q in r.items():
        for j in range(1, len(q)+1):
            c = j if MUT else rank(LISTS[t][:j])
            assert (q[j-1] == 0) == (c >= k+2), (kind, n, k, t, j, q)
            if c == k+1: assert q[j-1] == comb(m+k, k), (kind, n, k, t, j, q)
            if c <= k: assert q[j-1] > comb(m+k, k), (kind, n, k, t, j, q)
            count += 1; zero += q[j-1] == 0
    print(kind, n, k, m, d, 'dim V', N, 'lists', len(r), flush=True)
def fixed(n, k, rng):
    e = np.eye(n, dtype=np.int64); h = n//2
    yield 'lagrangian', [e[i] for i in range(h)]
    yield 'rank k+2', [e[i] for i in range(h)] + [e[h]]
N, r = s.run('C', 4, 1, 1, 1, fixed); assert r['lagrangian'][1] == 4 != comb(2, 1) and r['rank k+2'][2] == 0, r
N, r = s.run('C', 4, 1, 2, 2, fixed); assert r['lagrangian'][1] == 7 != comb(3, 1) and r['rank k+2'][2] == 0, r
N, r = s.run('C', 6, 2, 1, 1, fixed); assert r['lagrangian'][2] == 18 != comb(3, 2) and r['rank k+2'][3] == 2, r
print(count, 'initial segments agree,', zero, 'of them zero; the statement fails outside the range at Sp4 and Sp6 as described')
