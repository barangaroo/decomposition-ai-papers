"""Illustrative floating-point computation (not part of any proof): the linear programme of
Section 4 with the Fourier inequalities and the line slices only (no planar slices).  Its
optimum is quoted in the paper ("With the Fourier inequalities and the line slices only, the
optimum of the programme is ...") to show how much the planar slices add.  Variables: f_P >= 0 for profiles P with largest entry >= 2, and
x_M >= 0 for the 75 nonempty independent subsets M of C_9; constraints: hat f(q) >= 0 for every
character profile q, sum_M |M| x_M = 1, and the line identities of Lemma 2.  Needs SciPy."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import math
import sys
from itertools import combinations_with_replacement
from math import comb, factorial, prod
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cyclic_phase import phase_distributions


def orbit(p):
    return factorial(len(p)) * 2 ** sum(v != 0 for v in p) // prod(factorial(p.count(i)) for i in set(p))


masks = [m for m in range(1, 512) if not (m & (((m << 1) & 511) | (m >> 8)))]
assert len(masks) == 75


def cdelta(m, d):
    return bin(m & (((m << d) & 511) | (m >> (9 - d)))).count("1")


for n in (4, 5, 6):
    P = [p for p in combinations_with_replacement(range(5), n) if p[-1] >= 2]
    Q = list(combinations_with_replacement(range(5), n))
    cos = [math.cos(2 * math.pi * k / 9) for k in range(9)]
    nP, nM = len(P), len(masks)
    A_ub, b_ub = [], []
    for q in Q:                                   # -(sum_P F_{q,P} f_P) <= 1
        dist = phase_distributions(q)
        A_ub.append([-sum(c * x for c, x in zip(cos, dist[p])) for p in P] + [0.0] * nM)
        b_ub.append(1.0)
    A_eq, b_eq = [], []
    A_eq.append([0.0] * nP + [bin(m).count("1") for m in masks])   # sum |M| x_M = 1
    b_eq.append(1.0)
    idx = {p: i for i, p in enumerate(P)}
    for d in (2, 3, 4):                           # sum c_d(M) x_M - sum_j C(n-1,j) f_{(d)[n-1,j]} = 0
        row = [0.0] * nP + [cdelta(m, d) for m in masks]
        for j in range(n):
            row[idx[tuple(sorted((0,) * (n - 1 - j) + (1,) * j + (d,)))]] -= comb(n - 1, j)
        A_eq.append(row)
        b_eq.append(0.0)
    c = -np.array([orbit(p) for p in P] + [0] * nM, float)
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=np.array(A_eq), b_eq=np.array(b_eq),
                  bounds=(0, None), method="highs")
    assert res.success
    print("n=%d Fourier and line-slice LP optimum %.4f (floating point, illustrative)" % (n, 1 - res.fun))
