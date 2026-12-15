#!/usr/bin/env python3
"""Exact arithmetic checks for Example 7.1 (a 4-body with smooth sections needing 5 lights).

K = {(x,t) : 0 <= t <= 1, x in (1-t) T + r(t) D},  r(t) = a t + t (1 - t),  a = 5/4,
T = conv{(1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1)},  D = closed Euclidean unit ball of R^3.

The proof in the paper uses these facts, each asserted here in exact rational arithmetic:
  1. the facet of T opposite v_i is {x : <-v_i, x> = 1} and |v_i|^2 = 3, so T contains the
     ball of radius 1/sqrt(3) about 0;
  2. r is strictly increasing on [0,1]: r(t+d) - r(t) = d (a + 1 - 2t - d) with
     a + 1 - 2t - d >= a - 1 > 0 whenever 0 <= t < t + d <= 1;
  3. r is concave (second difference -2 d^2 < 0), which gives convexity of K;
  4. top step d = 1/8: the radius lost, r(1) - r(7/8), is smaller than the inradius d/sqrt(3)
     of d T, checked by squaring: (r(1) - r(7/8))^2 < d^2/3;
  5. the middle section exceeds the middle section of conv(B_0 x {0} u B_1 x {1}):
     r(1/2) > (1/2) r(1).
It checks arithmetic only; the geometric argument is in the paper.

Usage: python3 verify_section_example.py [--mutate]   (--mutate sets a = 2; check 4 must fail)
"""
import sys
from fractions import Fraction as F
from itertools import combinations

a = F(2) if "--mutate" in sys.argv[1:] else F(5, 4)


def r(t):
    return a * t + t * (1 - t)


V = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]


def dot(x, y):
    return sum(p * q for p, q in zip(x, y))


for i, v in enumerate(V):
    n = tuple(-c for c in v)
    assert all(dot(n, w) == 1 for j, w in enumerate(V) if j != i)
    assert dot(n, v) < 1 and dot(v, v) == 3
print("1. facets of T are <-v_i, x> = 1, |v_i|^2 = 3 (inradius 1/sqrt 3) -> OK")

assert a - 1 > 0
grid = [F(k, 64) for k in range(65)]
for t, s in combinations(grid, 2):
    d = s - t
    assert r(s) - r(t) == d * (a + 1 - 2 * t - d) and a + 1 - 2 * t - d >= a - 1
    assert r(s) > r(t)
print("2. r strictly increasing (identity and margin a-1 > 0; grid of 65 points) -> OK")

for t in grid:
    for d in grid[1:]:
        if t - d >= 0 and t + d <= 1:
            assert r(t - d) + r(t + d) - 2 * r(t) == -2 * d * d
print("3. r concave (second difference -2 d^2) -> OK")

d = F(1, 8)
loss = r(1) - r(1 - d)
print("4. r(1) =", r(1), " r(7/8) =", r(1 - d), " loss =", loss, " loss^2 =", loss ** 2,
      " d^2/3 =", d * d / 3)
assert loss ** 2 < d * d / 3, "top step: lost radius not below the inradius of d T"
print("   (r(1) - r(7/8))^2 < d^2/3 -> OK")

assert r(F(1, 2)) > r(1) / 2
print("5. r(1/2) =", r(F(1, 2)), "> r(1)/2 =", r(1) / 2, "-> OK")
print("ALL CHECKS PASSED (exact rational arithmetic)")
