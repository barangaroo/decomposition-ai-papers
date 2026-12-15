import itertools, random, sys
from fractions import Fraction
sys.path.insert(0, '.')
from v1_eval import exact_value
from brute_small import brute
random.seed(11)
for trial in range(4):
    n = 3; D = 7; N = 8
    A = [random.choice([0, D, D, 0, 3, 5, 1]) for _ in range(N)]
    if trial % 2 == 0: A[0] = D
    gens = []
    # symmetric case: swap bits 0,1 if A allows
    if trial >= 2:
        for z in range(N):
            zz = (z & 4) | ((z & 1) << 1) | ((z >> 1) & 1)
            A[zz] = A[z] if zz > z else A[zz]
        for z in range(N):
            zz = (z & 4) | ((z & 1) << 1) | ((z >> 1) & 1)
            A[zz] = A[z] = max(A[z], A[zz])
        gens = [[2, 1, 4]]
    b = brute(n, D, A); v, hdr = exact_value(n, D, A, gens, 1)
    print(trial, A, gens, hdr, b == v, float(b), float(v))
