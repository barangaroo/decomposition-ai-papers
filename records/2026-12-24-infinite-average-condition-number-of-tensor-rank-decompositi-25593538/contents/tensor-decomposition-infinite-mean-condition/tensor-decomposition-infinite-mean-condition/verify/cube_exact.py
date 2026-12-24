"""Computational result 15, first implementation: 4 x 4 x 4 at rank 5 and 5 x 5 x 5 at rank 6,
exactly over Q.

For each case (n, r) the witness has r - 1 integer points P, P_3, ..., P_r of the Segre
cone in C^n (x) C^n (x) C^n and an integer velocity v, read from SHAKE128 on the octets
(n, n, n, r, 2) as bytes reduced to the range -3..3 (the three factor vectors of P,
then of v, then of P_3, ...).  The program forms the spanning vectors of
W(P, v; P_3, ..., P_r): the 3n vectors spanning each affine tangent space and the
vectors f_l(e) for the 3n unit vectors e, and computes their rank by Gaussian
elimination over the rationals (exact Fractions).  It asserts rank D - 1 with
D = r(1 + 3(n - 1)).  Standard library only.
"""
from fractions import Fraction
from hashlib import shake_128
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

CASES = ((4, 5), (5, 6))


def witness(n, r):
    stream = iter(shake_128(bytes([n, n, n, r, 2])).digest(3 * n * (r + 1)))
    vec = lambda: [next(stream) % 7 - 3 for _ in range(n)]
    P = [vec() for _ in range(3)]
    v = [vec() for _ in range(3)]
    others = [[vec() for _ in range(3)] for _ in range(r - 2)]
    return P, v, others


def tensor(factors):
    out = [1]
    for f in factors:
        out = [x * y for x in out for y in f]
    return out


def unit(n, i):
    return [int(t == i) for t in range(n)]


def spanning(n, P, v, others):
    vecs = []
    for pt in [P] + others:
        for k in range(3):
            for i in range(n):
                vecs.append(tensor(pt[:k] + [unit(n, i)] + pt[k + 1:]))
    for l in range(3):
        for i in range(n):
            acc = [0] * n ** 3
            for k in range(3):
                if k != l:
                    f = list(P)
                    f[k], f[l] = v[k], unit(n, i)
                    acc = [a + b for a, b in zip(acc, tensor(f))]
            vecs.append(acc)
    return vecs


def rank_q(vectors):
    rows = [[Fraction(x) for x in vec] for vec in vectors]
    rank, width = 0, len(rows[0])
    for col in range(width):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        p = rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col] != 0:
                f = rows[i][col] / p[col]
                rows[i] = [a - f * b for a, b in zip(rows[i], p)]
        rank += 1
    return rank


def check(n, r, data=None):
    P, v, others = witness(n, r) if data is None else data
    assert all(len(f) == n for f in P + v) and len(P) == len(v) == 3 and len(others) == r - 2
    D = r * (1 + 3 * (n - 1))
    observed = rank_q(spanning(n, P, v, others))
    assert observed == D - 1, (n, r, observed)
    return observed


def main():
    for n, r in CASES:
        print("%d x %d x %d rank %d: dim W = %d = D - 1 over Q" % (n, n, n, r, check(n, r)), flush=True)
    print("boundary dimension D-1 attained for 4x4x4 at rank 5 and 5x5x5 at rank 6 (exact over Q)")


if __name__ == "__main__":
    main()
