#!/usr/bin/env python3
"""Independent check of Theorem 8, Corollary 9 and Corollary 10 (run from verify/).

A different program from checkOH.c and lemmasOH_check.py: it computes the maximum F(N,t) itself, by
branch and bound over the elements in increasing order (subset sums kept as a Python integer), instead
of searching for avoiding sets of one size in decreasing order.
  1. For every odd N in [13,37] and every odd t with N+2 <= t <= 2N-1: F(N,t) = (N-1)/2 when t >= N+6,
     and F(N,t) >= (N+1)/2 when t = N+2 or N+4 (the excluded targets). Every value is confirmed by a
     witness (a set of size F avoiding t, rechecked by a separate subset-sum routine).
  2. F(11,t) > 5 for t = 17, 19, 21 (Theorem 8 fails at N = 11).
  3. The arithmetic of Corollary 10, with exact fractions: for 400 rational c in (1/2,1) and the 500 odd n
     from the least admissible n upward, N = floor(cn) is either even with N >= 10 and N < n < 2N
     (Theorem 5) or odd with N >= 15 and N+6 <= n <= 2N-1 (Corollary 9).
  4. f_c(n) = floor(floor(cn)/2) computed directly by step 1's routine for every odd n <= 61 with
     floor(cn) <= 37, for the eleven values c = 11/20, 3/5, ..., 19/20 and every n meeting the thresholds.
It ends with "independent OH check passed" only after all assertions pass.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import sys
from fractions import Fraction
from math import floor

sys.setrecursionlimit(10000)


def F_with_witness(N, t):
    """Exact max |A|, A in [1,N], t not a subset sum; returns (value, witness)."""
    mask = (1 << (t + 1)) - 1
    best = [N // 2, list(range(2, N + 1, 2))]      # the even numbers avoid every odd t

    def rec(x, reach, chosen):
        if len(chosen) + (N - x + 1) <= best[0]:
            return
        if x > N:
            best[0], best[1] = len(chosen), list(chosen)
            return
        nr = (reach | (reach << x)) & mask
        if not (nr >> t) & 1:
            chosen.append(x)
            rec(x + 1, nr, chosen)
            chosen.pop()
        rec(x + 1, reach, chosen)

    rec(1, 1, [])
    return best[0], best[1]


def is_subset_sum(A, t):
    """Separate routine: dynamic programming over a boolean list."""
    can = [True] + [False] * t
    for a in A:
        for s in range(t, a - 1, -1):
            if can[s - a]:
                can[s] = True
    return can[t]


def F(N, t):
    v, w = F_with_witness(N, t)
    assert len(w) == v == len(set(w)) and all(1 <= a <= N for a in w) and not is_subset_sum(w, t), (N, t, w)
    return v


# 1.
n1 = n1c = 0
for N in range(13, 38, 2):
    for t in range(N + 2, 2 * N, 2):
        v = F(N, t)
        if t >= N + 6:
            assert v == (N - 1) // 2, (N, t, v)
            n1 += 1
        else:
            assert v >= (N + 1) // 2, (N, t, v)
            n1c += 1
n1h = sum(1 for N in range(13, 38, 2) for t in range(N + 6, 2 * N, 2) if 2 * t >= 3 * N + 1)
print(f"1. odd N in [13,37]: F(N,t) = (N-1)/2 for all {n1} odd t in [N+6, 2N-1] ({n1h} of them in the range of "
      f"Theorem 8 or its case N = 13); F(N,t) >= (N+1)/2 for the {n1c} targets t = N+2, N+4")

# 2.
assert all(F(11, t) > 5 for t in (17, 19, 21)) and F(13, 21) == 6
print("2. N = 11: F(11,t) > 5 for t = 17, 19, 21")


# 3.
def admissible_n(c, n):
    return n % 2 == 1 and (2 * c - 1) * n >= 1 and (1 - c) * n > 4 and c * n >= 16


cs = sorted({Fraction(p, q) for q in range(3, 80) for p in range(q) if Fraction(1, 2) < Fraction(p, q) < 1})
cs = [cs[i * (len(cs) - 1) // 399] for i in range(400)]
assert len(set(cs)) == 400
n3 = 0
for c in cs:
    n = 1
    while not admissible_n(c, n):
        n += 1
    for _ in range(500):
        assert admissible_n(c, n)
        N = floor(c * n)
        if N % 2 == 0:
            assert N >= 10 and N < n < 2 * N, (c, n, N)
        else:
            assert N >= 15 and N + 6 <= n <= 2 * N - 1, (c, n, N)
        n3 += 1
        n += 2
        while not admissible_n(c, n):          # admissibility is monotone in n, so this never runs
            n += 2
print(f"3. Corollary 10 arithmetic: {len(cs)} values of c in (1/2,1), {n3} admissible odd n: every (floor(cn), n) "
      "is in the range of Theorem 5 or Corollary 9")

# 4.
n4 = 0
for c in [Fraction(k, 20) for k in range(11, 20)] + [Fraction(2, 3), Fraction(5, 7)]:
    for n in range(1, 62, 2):
        N = floor(c * n)
        if admissible_n(c, n) and N <= 37:
            assert F(N, n) == N // 2, (c, n, N)
            n4 += 1
assert n4 > 0
print(f"4. f_c(n) = floor(floor(cn)/2) computed directly for {n4} admissible pairs (c, n) with floor(cn) <= 37")
print("independent OH check passed: odd N <= 37, N = 11, Cor. 10")
