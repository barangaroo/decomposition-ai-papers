#!/usr/bin/env python3
"""Exact covering radius of D_n^+ = D_n u (D_n + (1/2)^n) for n = 8..12 (Theorem 1 of the paper).

Python 3 standard library only; every quantity is a fractions.Fraction. Every verdict line is
printed only after the assertion that checks it.

What is checked (paper, Section 3):
  (a) packing: the minimum squared distance between distinct points of D_n^+ is 2 (exhaustive
      enumeration of all difference vectors of squared norm <= 2);
  (b) lower bound: the explicit point h_n has exact squared distance R_n to D_n^+
      (exhaustive enumeration of all lattice points within the trivial upper bound);
  (c) upper bound: with u_i = f_i - 1/4 (f_i = distance of x_i to Z) the paper's Lemma 4 gives
      dist(x, D_n^+)^2 <= min(A(u), B(u)). On the sorted simplex
      P = {-1/4 <= u_1 <= ... <= u_n <= 1/4}, A and B are convex quadratics and A - B = H(u) is
      linear, so the maximum of min(A, B) over P is attained at a vertex of P+ = P n {H >= 0}
      (where min = B) or of P- = P n {H <= 0} (where min = A). This program lists those vertices
      from the V-description of the simplex (its n+1 vertices, plus the points where H = 0 on the
      edges joining a vertex with H > 0 to one with H < 0), asserts the vertex counts
      21, 30, 31, 42, 43 (n = 8..12; found independently by the C++ program) and asserts max = R_n.
  (d) illustrative only (not part of the proof): the inequality of Lemma 4 is compared with the
      exact distance at random rational points.
What is not checked: the two paper arguments that reduce (c) to the vertex list (Lemma 4 and the
convexity step); these are proved in the paper.
"""
import itertools
import random
import sys
from fractions import Fraction as F

Q = F(1, 4)


def expected_R2(n):
    return F(n, 8) if n % 2 == 0 else F(2 * n - 1, 16)


def witness(n):
    m = n // 2
    if n % 2 == 0:
        return [F(1, 2)] * m + [F(0)] * m
    return [F(1, 4)] + [F(1, 2)] * m + [F(0)] * m


def dist2_coset(x, shift):
    """Exact min ||x - shift*1 - z||^2 over z in D_n (z in Z^n, even sum), by dynamic programming
    over coordinates with candidate integers floor(y_i)-1 .. floor(y_i)+2 (a nearer point of D_n
    never uses a coordinate outside this window: moving such a coordinate by 2 toward y_i keeps
    the parity and strictly decreases the distance)."""
    y = [xi - shift for xi in x]
    state = {0: F(0)}
    for yi in y:
        fl = yi.numerator // yi.denominator
        new = {}
        for p, acc in state.items():
            for z in range(fl - 1, fl + 3):
                q = (p + z) % 2
                v = acc + (yi - z) ** 2
                if q not in new or v < new[q]:
                    new[q] = v
        state = new
    return state[0]


def dist2_Dn_plus(x):
    return min(dist2_coset(x, F(0)), dist2_coset(x, F(1, 2)))


def min_norm2(n):
    """Minimum squared norm of a nonzero difference of two points of D_n^+.
    Differences lie in D_n (integer, even sum) or in D_n + (1/2)^n (all coordinates in 1/2 + Z,
    which includes D_n - (1/2)^n). Enumerate all such vectors with squared norm <= 2."""
    best = None
    for z in itertools.product((-1, 0, 1), repeat=n):  # |z_i| >= 2 already gives norm >= 4
        if any(z) and sum(z) % 2 == 0:
            v = F(sum(t * t for t in z))
            best = v if best is None or v < best else best
    # half-integer vectors: each coordinate has square >= 1/4, so norm >= n/4 >= 2 for n >= 8
    half_min = F(n, 4)
    return min(best, half_min)


def AB(u):
    n = len(u)
    S = sum(u)
    s2 = sum(t * t for t in u)
    base = F(n, 16) + F(1, 2)
    A = s2 + S / 2 - 2 * u[-1] + base   # bound for dist to D_n        (Lemma 4)
    B = s2 - S / 2 + 2 * u[0] + base    # bound for dist to D_n + 1/2  (Lemma 4)
    return A, B


def H(u):
    return sum(u) - 2 * u[-1] - 2 * u[0]


def vertex_list(n):
    V = [[-Q] * j + [Q] * (n - j) for j in range(n + 1)]
    plus, minus = [], []
    for v in V:
        h = H(v)
        if h >= 0:
            plus.append(v)
        if h <= 0:
            minus.append(v)
    for a, b in itertools.combinations(V, 2):
        ha, hb = H(a), H(b)
        if ha * hb < 0:
            t = ha / (ha - hb)
            w = [(1 - t) * x + t * y for x, y in zip(a, b)]
            assert H(w) == 0
            assert all(w[i] <= w[i + 1] for i in range(n - 1)) and -Q <= w[0] and w[-1] <= Q
            plus.append(w)
            minus.append(w)
    return plus, minus


VERTEX_COUNT = {8: 21, 9: 30, 10: 31, 11: 42, 12: 43}


def main():
    for n in range(8, 13):
        R2 = expected_R2(n)
        lam2 = min_norm2(n)
        assert lam2 == 2, (n, lam2)
        d2 = dist2_Dn_plus(witness(n))
        assert d2 == R2, (n, d2, R2)
        plus, minus = vertex_list(n)
        assert len(plus) == len(minus) == VERTEX_COUNT[n], (n, len(plus), len(minus))
        vals = [AB(v)[1] for v in plus] + [AB(v)[0] for v in minus]
        mx = max(vals)
        assert mx <= R2, (n, mx, R2)
        assert mx == R2
        nmax = sum(1 for v in vals if v == R2)
        gamma2 = 4 * R2 / lam2
        print(f"n={n:2d}: lambda1^2={lam2}, dist^2(h_n)={d2}, vertices |P+|={len(plus)} |P-|={len(minus)}, "
              f"max bound over vertices={mx} (attained {nmax}x)  =>  R^2={R2}, gamma^2={gamma2}  [asserted]")

    # n = 9 detail: the full vertex table used in the paper
    plus, minus = vertex_list(9)
    print("n=9 vertex table (P+ with value B; P- with value A):")
    for tag, lst, k in (("P+", plus, 1), ("P-", minus, 0)):
        for v in lst:
            print(f"  {tag} u=({', '.join(str(t) for t in v)})  H={H(v)}  value={AB(v)[k]}")

    # (d) illustrative: Lemma 4 inequality at random rational points (n = 9); prints no verdict on the theorem
    rng = random.Random(20261205)
    worst = None
    for _ in range(2000):
        x = [F(rng.randint(-64, 64), rng.choice((7, 8, 12, 16, 24))) for _ in range(9)]
        f = [min(t - (t.numerator // t.denominator), 1 - (t - (t.numerator // t.denominator))) for t in x]
        u = sorted(t - Q for t in f)
        bound = min(AB(u))
        d = dist2_Dn_plus(x)
        assert d <= bound, (x, d, bound)
        assert d <= F(17, 16)
        worst = d if worst is None or d > worst else worst
    print(f"illustrative: 2000 random rational points in R^9, dist^2 <= Lemma-4 bound at each; largest dist^2 seen = {worst}")
    print("ALL ASSERTIONS HELD (verify_covering_radius_vrep.py)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
