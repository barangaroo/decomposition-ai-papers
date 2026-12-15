"""Illustrative finite checks of two combinatorial steps of the paper (not part of the proof).

1. Section 3.2, forcing disagreements: on the torus Z^2/<P,Q> with P = (c+j, j),
   Q = (-j, a-j), a = A-c, j = (e-c)/2, every bit pattern that complements under P and Q
   has at least A disagreeing unit edges. Checked exhaustively over all 2^n patterns for
   every admissible (A, c, e) with A <= 6 (n <= 12), and the minimum A is attained.
2. Section 3.1, the pair inequality p(e_i+e_j) + p(e_i-e_j) <= 2h and p(e_i) = h, for the
   uniform translate of every independent set of the unit-step graph on small tori
   (Z/m1 x Z/m2, m1, m2 in {2,...,5}, both even-sum steps): exact rational arithmetic.
Exact integer and rational arithmetic only. Usage: python3 sanity.py
"""

from fractions import Fraction
from itertools import product

if not __debug__:
    raise RuntimeError("enable assertions")


def torus_reduce(x, y, P, Q, n):
    # coordinates of (x, y) in basis P, Q: solve via Cramer; return (rep, parity of lattice part)
    det = P[0] * Q[1] - P[1] * Q[0]
    s = (x * Q[1] - y * Q[0])  # det * coefficient of P
    t = (P[0] * y - P[1] * x)  # det * coefficient of Q
    ks, kt = s // det, t // det  # floor of coefficients
    rx, ry = x - ks * P[0] - kt * Q[0], y - ks * P[1] - kt * Q[1]
    return (rx, ry), (ks + kt) % 2


def check_disagreements(Amax=6):
    cases = 0
    for A in range(2, Amax + 1, 2):
        for c in range(2, A, 2):
            for e in range(0, A + 1, 2):
                a, j = A - c, (e - c) // 2
                P, Q = (c + j, j), (-j, a - j)
                n = P[0] * Q[1] - P[1] * Q[0]
                assert n == (a * e + c * (A - e)) // 2 > 0
                # fundamental domain: points with coefficients in [0,1)^2
                reps = {}
                for x in range(-3 * A, 3 * A + 1):
                    for y in range(-3 * A, 3 * A + 1):
                        r, par = torus_reduce(x, y, P, Q, n)
                        if par == 0 and (x, y) == r:
                            reps[r] = len(reps)
                assert len(reps) == n, (A, c, e, len(reps), n)
                edges = []
                for (x, y), i in reps.items():
                    for dx, dy in ((1, 0), (0, 1)):
                        r, par = torus_reduce(x + dx, y + dy, P, Q, n)
                        edges.append((i, reps[r], par))
                assert len(edges) == 2 * n
                best = min(
                    sum((bits >> i ^ bits >> k ^ par) & 1 for i, k, par in edges)
                    for bits in range(1 << n)
                )
                assert best == A, (A, c, e, best)
                cases += 1
    return cases


def check_pairs():
    count = 0
    for m1 in range(2, 6):
        for m2 in range(2, 6):
            # Unit-step graph on Z/m1 x Z/m2 (steps e1, e2 in the quotient, a two-coordinate model
            # of the relation quotient); skip loops.
            pts = list(product(range(m1), range(m2)))
            idx = {p: i for i, p in enumerate(pts)}
            def nb(p, d):
                return ((p[0] + d[0]) % m1, (p[1] + d[1]) % m2)
            steps = [(1, 0), (0, 1)]
            if any(nb((0, 0), s) == (0, 0) for s in steps):
                continue
            for bits in range(1 << len(pts)):
                occ = [(bits >> i) & 1 for i in range(len(pts))]
                if any(occ[idx[p]] and occ[idx[nb(p, s)]] for p in pts for s in steps):
                    continue
                N = len(pts)
                h = 1 - 2 * Fraction(sum(occ), N)
                # complemented bit: occ xor (x+y) parity is not defined on odd tori; use the
                # change probability of the complemented bit along a step d, which equals
                # P(occ(x) == occ(x+d)) for odd-sum d and P(occ(x) != occ(x+d)) for even-sum d.
                def p(d):
                    same = sum(occ[idx[q]] == occ[idx[nb(q, d)]] for q in pts)
                    return Fraction(same if (d[0] + d[1]) % 2 else N - same, N)
                assert p((1, 0)) == h and p((0, 1)) == h
                assert p((1, 1)) + p((1, -1)) <= 2 * h
                count += 1
    return count


if __name__ == "__main__":
    print("disagreement bound: minimum equals A in", check_disagreements(), "grids (A <= 6)")
    print("pair inequality: checked on", check_pairs(), "independent sets of small tori")
    print("SANITY CHECKS OK")
