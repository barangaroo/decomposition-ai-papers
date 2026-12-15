#!/usr/bin/env python3
"""Exact check of the five-dimensional block and the arithmetic of Lemma 6.2 and Proposition 5 (chi(R^29)).

B5 = Z^5 union (Z^5 + (1/2,...,1/2)); coarse sublattice 5*B5 of index 5^5 = 3125.
Asserted, in integer/Fraction arithmetic:
  * the shortest nonzero vector of B5 has norm 1 (enumeration of all B5 vectors with coordinates in [-2,2]);
  * the outer polytope P = {y : |y_i| <= 1, sum_i |y_i| <= 5/2}, which contains 2V by the Voronoi
    inequalities of e_i and of the 32 half-sign vectors, has maximal squared norm 9/4. Since P and
    |y|^2 are invariant under sign changes, it suffices to enumerate all vertices of P cap {y >= 0}
    (every 5-subset of its 11 facet hyperplanes, solved exactly) and take the maximum of |y|^2;
  * for every nonzero v in B5 with coordinates in [-2,2] and every sign image y of those vertices
    (a set containing all vertices of P): |5v - y| >= 4
    (the general bound |5v - y| >= 4|v| is proved in the paper by projection; this is a sample);
  * width^2 >= (4/(3/2))^2 = 64/9 > 7; costs 6/7 + 9/64 = 447/448 < 1;
  * 3125 * 7^12 = 43,254,022,503,125 < 4220 * 7^12 < 3^29.
Does NOT check the Leech block width sqrt(7/6) (cited) or the product rule (proved in the paper).
"""
from fractions import Fraction as Q
from itertools import combinations, product


def solve(A, b):
    n = len(A)
    M = [[Q(x) for x in row] + [Q(bb)] for row, bb in zip(A, b)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c] / M[c][c]
                M[i] = [M[i][k] - f * M[c][k] for k in range(n + 1)]
    return [M[i][n] / M[i][i] for i in range(n)]


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    # B5 vectors in doubled coordinates: all even or all odd integer 5-tuples
    pts = []
    for par in (0, 1):
        vals = [a for a in range(-4, 5) if a % 2 == par]
        for X in product(vals, repeat=5):
            if any(X):
                pts.append(X)
    n4 = min(sum(a * a for a in X) for X in pts)
    assert Q(n4, 4) == 1, n4
    # |y|^2 and P are invariant under coordinate sign changes, so max |y|^2 over P equals the max over
    # P+ = P cap {y >= 0} = {0 <= y_i <= 1, sum y_i <= 5/2}.  Enumerate all vertices of P+ exactly:
    # every 5-subset of its 11 facet hyperplanes, nonsingular systems only, feasible solutions kept.
    rows, rhs = [], []
    for i in range(5):
        r = [0] * 5; r[i] = -1; rows.append(r); rhs.append(Q(0))   # -y_i <= 0
        r = [0] * 5; r[i] = 1; rows.append(r); rhs.append(Q(1))    #  y_i <= 1
    rows.append([1] * 5); rhs.append(Q(5, 2))                      # sum y_i <= 5/2
    vplus = set()
    for S in combinations(range(len(rows)), 5):
        y = solve([rows[i] for i in S], [rhs[i] for i in S])
        if y is None:
            continue
        if all(sum(r[k] * y[k] for k in range(5)) <= bb for r, bb in zip(rows, rhs)):
            vplus.add(tuple(y))
    # all sign images: the vertices of P
    verts = set()
    for y in vplus:
        for s in product((1, -1), repeat=5):
            verts.add(tuple(s[k] * y[k] for k in range(5)))
    maxn = max(sum(c * c for c in y) for y in verts)
    assert maxn == Q(9, 4), maxn
    print(f"Outer polytope P: {len(vplus)} vertices in the positive orthant part, {len(verts)} sign images, max |y|^2 = {maxn}; diam V <= 3/2")
    # sample check of the separation bound
    worst = None
    for X in pts:
        v = [Q(a, 2) for a in X]
        for y in verts:
            d2 = sum((5 * v[k] - y[k]) ** 2 for k in range(5))
            worst = d2 if worst is None or d2 < worst else worst
            assert d2 >= 16
    print(f"Sample: min |5v - y|^2 over {len(pts)} vectors v and all vertices y = {worst} >= 16")
    w2 = (Q(4) / Q(3, 2)) ** 2
    assert w2 == Q(64, 9) and w2 > 7
    cost = Q(6, 7) + 1 / w2
    assert cost == Q(447, 448) and cost < 1
    bound = 3125 * 7 ** 12
    assert bound == 43_254_022_503_125
    assert bound < 4220 * 7 ** 12 == 58_410_231_988_220 < 3 ** 29 == 68_630_377_364_883
    print(f"width^2 >= {w2}; total cost <= {cost} < 1; chi(R^29) <= 3125*7^12 = {bound:,}")
    # mutation: with the coarser-index block 4*B5 the same separation test must fail
    caught = any(sum((4 * Q(a, 2) - y[k]) ** 2 for k, a in enumerate(X)) < 16
                 for X in pts for y in verts)
    assert caught, "mutated block 4B5 was not rejected"
    print("Mutation test: the separation test |4v - y|^2 >= 16 fails for 4B5, as it must.")
    print("All assertions passed.")


if __name__ == "__main__":
    main()
