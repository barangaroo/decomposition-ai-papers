#!/usr/bin/env python3
"""The theorem at initial segments of independent and dependent label lists, modulo a prime, in GL, Sp and SO."""
import sys
if not __debug__:
    sys.exit("Run without -O.")
from math import comb
import numpy as np
import spaces as s
s.REVERSE = '--mutate-labels' in sys.argv
MUT = '--mutate' in sys.argv      # deliberate error: claim that k+1 translates already suffice
def label(kind, n, rng):
    return s.frames('B', n, 0, 1, rng)[0][0] if kind == 'B' else rng.integers(0, s.P, n)
def lists(kind):
    def f(n, k, rng):
        e = np.eye(n, dtype=np.int64); h = n//2
        yield 'random', [label(kind, n, rng) for _ in range(k+2)]
        yield 'span k+1', [e[i] for i in range(k+1)] + [e[0]+e[1], e[0]-e[1]]      # isotropic span for B, C
        if kind != 'A':
            yield 'one pair', [e[i] for i in range(k+1)] + [e[h]]
            if k+2 <= h: yield 'isotropic', [e[i] for i in range(k+2)]
    return f
CASES = [('A',3,1,2,2),('A',4,1,2,2),('A',4,2,2,2),('A',5,2,1,1),('A',5,3,2,1),('A',5,3,1,2),
         ('C',6,1,2,1),('B',5,1,2,2),('B',6,1,2,1),('B',7,1,1,1),('B',7,2,1,1)]
count = 0
for kind, n, k, m, d in CASES:
    N, r = s.run(kind, n, k, m, d, lists(kind)); print(kind, n, k, m, d, 'dim V', N, r, flush=True)
    for name, q in r.items():
        want = comb(m+k, k)
        assert q[k] == (0 if MUT else want), (name, q)
        assert all(x == (want if name == 'span k+1' else 0) for x in q[k+1:]), (name, q)
        count += 1
print(count, 'label lists in', len(CASES), 'modules agree with the theorem')
