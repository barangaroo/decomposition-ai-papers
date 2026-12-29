#!/usr/bin/env python3
"""The linear system in the proof of Lemma 3, over the rationals: for each exponent vector gamma of degree m+1 the
equations sum_{j != i} y_j / binom(gamma_i+d, d) + y_i / binom(gamma_i-1+d, d) = 0 (gamma_i >= 1) force y = 0."""
import sys
if not __debug__:
    sys.exit("Run without -O.")
from math import comb
from flint import fmpq, fmpq_mat
MUT = '--mutate' in sys.argv      # deliberate error: use the same binomial for y_i as for the other unknowns
def parts(n, r, top=None):
    top = n if top is None else top
    if r == 1:
        if n <= top: yield (n,)
        return
    for x in range(min(n, top), -1, -1):
        for t in parts(n-x, r-1, x): yield (x,)+t
count = 0
for k in range(1, 6):
    for m in range(1, 9):
        for d in range(1, 9):
            for g in parts(m+1, k+1):            # up to reordering the variables
                g = [x for x in g if x]; r = len(g)
                M = fmpq_mat(r, r, [fmpq(1, comb(g[i]+d-(0 if MUT or i != j else 1), d)) for i in range(r) for j in range(r)])
                assert M.det() != 0 or r == 0, ('singular system', k, m, d, g)
                count += 1
print(count, 'systems nonsingular for k <= 5 and m, d <= 8')
