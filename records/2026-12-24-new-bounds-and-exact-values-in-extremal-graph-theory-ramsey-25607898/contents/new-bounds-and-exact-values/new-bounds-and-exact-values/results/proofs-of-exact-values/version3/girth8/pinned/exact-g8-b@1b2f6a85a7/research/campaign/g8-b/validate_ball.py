#!/usr/bin/env python3
"""Validate ball.py: for every pair (D,R) with equal sums on a small shape and every root class of degree >= 1 at depth 2 and 3,
some ball CNF is SAT iff (D,R) is realised by a girth>=8 matrix (brute force).  Usage: validate_ball.py 3x3 4x4 ..."""
import itertools, sys
from validate_loc import real
import ball
from encode_loc import build
from pysat.solvers import Cadical153
for sh in sys.argv[1:]:
    m, n = map(int, sh.split('x')); S = real(m, n); c = q = 0
    for D in itertools.combinations_with_replacement(range(m, 0, -1), n):
        for R in itertools.combinations_with_replacement(range(n, 0, -1), m):
            if sum(D) != sum(R): continue
            for s, A in (('r', R), ('c', D)):
                for d in set(A):
                    for L in (2, 3):
                        T, sd, L = ball.types(list(D), list(R), '%s%dd%d' % (s, d, L)); hit = False
                        for t in T:
                            nv, cl = build(m, n, list(D), 0, list(R), True, ball.units(m, n, list(D), list(R), t, sd, L)); q += 1
                            if any(len(z) == 0 for z in cl): continue
                            k = Cadical153(bootstrap_with=cl); hit |= k.solve(); k.delete()
                            if hit: break
                        assert hit == ((D, R) in S), (D, R, s, d, L); c += 1
    print('ball', m, n, 'pair/root/depth cases', c, 'CNFs', q, 'ok', flush=True)
