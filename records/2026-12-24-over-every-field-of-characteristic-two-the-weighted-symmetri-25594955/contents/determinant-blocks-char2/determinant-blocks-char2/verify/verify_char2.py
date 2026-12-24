#!/usr/bin/env python3
"""Exact finite checks for the paper (characteristic two).

1. Theorem 1.1, upper bounds (rank at most 5 per block): the five-product decomposition of D (binary), the six
   weighted cubes over F_4, and the binary lists of 7, 13, 19, 25 cubes for D_1, ..., D_4 built
   by the construction in the proof (add the cubes of p + u, u in F_2^3, for a vector p already
   in the list).
2. The identity used in the lower bound: for each of these symmetric decompositions,
   H^[2] diag(lambda) H^T = 0 and H^[2] has full row rank (over F_2, resp. F_4).
3. The equality case: for the six-cube decomposition over F_4 the row space C satisfies
   C^[2] = C^perp and C^[4] = C, and C has an entry outside F_2 (so the case F_4 in F occurs).
4. Proposition 1.4: the four-cube identity (coefficientwise, over F_2[t]) and the folded Koszul
   flattening ranks 8k for k = 1, ..., 4.
Exact arithmetic over F_2 and F_4 (elements 0, 1, w, w^2 coded 0, 1, 2, 3); standard library only.
Every printed line follows an assertion. Refuses python -O.
"""
import sys
if not __debug__:
    raise SystemExit("Run without -O: verification requires assertions")
from itertools import permutations, product

MUTATE = "--mutate" in sys.argv


def mul4(a, b):
    """Product in F_4 = F_2[X]/(X^2+X+1); bit i is the coefficient of X^i."""
    r = (a if b & 1 else 0) ^ ((a << 1) if b & 2 else 0)
    return r ^ 7 if r & 4 else r


def sq4(a):
    return mul4(a, a)


def inv4(a):
    assert a != 0
    return next(b for b in (1, 2, 3) if mul4(a, b) == 1)


def det_blocks(k):
    return {tuple(3 * j + i for i in perm): 1 for j in range(k) for perm in permutations(range(3))}


def tensor_of(terms, n):
    """terms: list of (weight, a, b, c) over F_4; returns the nonzero entries."""
    out = {}
    for i, j, k in product(range(n), repeat=3):
        v = 0
        for w, a, b, c in terms:
            v ^= mul4(w, mul4(mul4(a[i], b[j]), c[k]))
        if v:
            out[i, j, k] = v
    return out


def rank4(rows):
    """Rank over F_4 of a list of rows (lists of elements 0..3)."""
    rows = [list(r) for r in rows]
    rk, col, ncol = 0, 0, len(rows[0]) if rows else 0
    while rk < len(rows) and col < ncol:
        piv = next((i for i in range(rk, len(rows)) if rows[i][col]), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        f = inv4(rows[rk][col])
        rows[rk] = [mul4(f, x) for x in rows[rk]]
        for i in range(len(rows)):
            if i != rk and rows[i][col]:
                g = rows[i][col]
                rows[i] = [x ^ mul4(g, y) for x, y in zip(rows[i], rows[rk])]
        rk += 1
        col += 1
    return rk


def bits(w, n):
    return [(w >> j) & 1 for j in range(n)]


HEXA = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, 2, 3), (1, 3, 2)]
if MUTATE:
    HEXA[4] = (1, 3, 3)


def binary_list(k):
    words = set(range(1, 8))
    for m in range(2, k + 1):
        p = min(words)
        words ^= {p ^ (v << (3 * m - 3)) for v in range(8)}
    return sorted(words)


def check_decompositions():
    five = [(6, 1, 2), (5, 2, 1), (2, 5, 6), (3, 4, 7), (1, 6, 5)]
    terms = [(1, bits(a, 3), bits(b, 3), bits(c, 3)) for a, b, c in five]
    assert tensor_of(terms, 3) == det_blocks(1)
    print("  ok: five products over F_2 give D (rank at most 5 over every field of characteristic two)")
    assert tensor_of([(1, h, h, h) for h in HEXA], 3) == det_blocks(1)
    print("  ok: the six cubes of (1,0,0), (0,1,0), (0,0,1), (1,1,1), (1,w,w^2), (1,w^2,w) sum to D over F_4")
    for k in (1, 2, 3, 4):
        words = binary_list(k)
        assert len(words) == 6 * k + 1
        vecs = [bits(w, 3 * k) for w in words]
        assert len(set(map(tuple, vecs))) == len(vecs)
        assert tensor_of([(1, v, v, v) for v in vecs], 3 * k) == det_blocks(k)
        print("  ok: %d distinct binary cubes sum to D_%d" % (6 * k + 1, k))


def isotropy(vectors, weights, n):
    """Returns (H^[2] diag(w) H^T == 0, rank of H^[2], rank of H)."""
    N = len(vectors)
    H = [[vectors[i][r] for i in range(N)] for r in range(n)]
    H2 = [[sq4(x) for x in row] for row in H]
    prod_zero = all(
        (lambda s: s == 0)(
            __import__("functools").reduce(lambda acc, i: acc ^ mul4(mul4(H2[a][i], weights[i]), H[b][i]), range(N), 0))
        for a in range(n) for b in range(n))
    return prod_zero, rank4(H2), rank4(H)


def check_isotropy():
    ok, r2, r1 = isotropy(HEXA, [1] * 6, 3)
    assert ok and r2 == 3 and r1 == 3
    print("  ok: F_4, six cubes: H^[2] H^T = 0, rank H = rank H^[2] = 3, so N >= 2n is attained")
    for k in (1, 2, 3, 4):
        vecs = [bits(w, 3 * k) for w in binary_list(k)]
        ok, r2, r1 = isotropy(vecs, [1] * len(vecs), 3 * k)
        assert ok and r2 == r1 == 3 * k
    print("  ok: binary lists for k = 1..4: H^[2] H^T = 0 and H^[2] has rank 3k")


def check_equality_case():
    n, N = 3, 6
    H = [[HEXA[i][r] for i in range(N)] for r in range(n)]           # rows span C
    C2 = [[sq4(x) for x in row] for row in H]
    C4 = [[sq4(x) for x in row] for row in C2]
    def span_eq(A, B):
        return rank4(A) == rank4(B) == rank4(A + B)
    def dot(u, v):
        s = 0
        for x, y in zip(u, v):
            s ^= mul4(x, y)
        return s
    assert all(dot(a, b) == 0 for a in C2 for b in H) and rank4(C2) == 3      # C^[2] in C^perp, dim 3 = N - 3
    print("  ok: F_4 decomposition: C^[2] = C^perp (dimension 3 in F_4^6)")
    assert span_eq(C4, H)
    print("  ok: C^[4] = C")
    assert any(x not in (0, 1) for row in H for x in row)
    print("  ok: C has entries outside F_2 (the equality case needs F_4)")


def check_border():
    coefficients = set()
    for mask in range(4):
        support = [0] + [i for i in (1, 2) if mask & (1 << (i - 1))]
        for idx in product(support, repeat=3):
            deg = sum(i != 0 for i in idx)
            coefficients ^= {(deg, idx)}
    wanted = {(2, w) for w in permutations(range(3))}
    wanted |= {(3, w) for w in product((1, 2), repeat=3) if len(set(w)) == 2}
    assert coefficients == wanted
    print("  ok: (x+ty+tz)^3 + (x+ty)^3 + (x+tz)^3 + x^3 = t^2 D + t^3 E over F_2[t], coefficientwise")
    for k in (1, 2, 3, 4):
        size = 3 * k
        rows = [0] * (3 * size)
        for (a, b, c) in det_blocks(k):
            for p in range(3):
                if p == a % 3:
                    continue
                r = 3 - p - (a % 3)
                rows[r * size + c] ^= 1 << (p * size + b)
        piv = {}
        for row in rows:
            while row:
                h = row.bit_length() - 1
                if h not in piv:
                    piv[h] = row
                    break
                row ^= piv[h]
        assert len(piv) == 8 * k
    print("  ok: folded Koszul flattening of D_k has rank 8k over F_2 for k = 1..4")


def main():
    print("1. Decompositions")
    check_decompositions()
    print("2. Isotropy identity")
    check_isotropy()
    print("3. Equality case over F_4")
    check_equality_case()
    print("4. Border rank")
    check_border()
    print("DONE: every assertion held")


if __name__ == "__main__":
    main()
