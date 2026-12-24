"""Computational result 15, second implementation: the same witnesses modulo 101 and 127.

Independent of cube_exact.py: the witness is read by separate code, and instead of
spanning vectors the program writes the linear conditions on a trilinear form T on
C^n x C^n x C^n that annihilate W (all first partials of T vanish at the r - 1 points;
the mixed derivative of T at P along v vanishes).  It asserts that the solution space
has dimension n^3 - (D - 1) modulo the primes 101 and 127, for 4 x 4 x 4 at rank 5
and 5 x 5 x 5 at rank 6.  Standard library only.
"""
from hashlib import shake_128
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

CASES = ((4, 5), (5, 6))


def read(n, r):
    raw = shake_128(bytes((n, n, n, r, 2))).digest(3 * n * (r + 1))
    vals = [b % 7 - 3 for b in raw]
    blocks = [[vals[3 * n * j + n * k:3 * n * j + n * k + n] for k in range(3)] for j in range(r + 1)]
    return blocks[0], blocks[1], blocks[2:r]


def nullity(tests, p, width):
    basis = {}
    for t in tests:
        row = [x % p for x in t]
        while True:
            j = max((i for i in range(width) if row[i]), default=-1)
            if j < 0:
                break
            if j not in basis:
                inv = pow(row[j], -1, p)
                basis[j] = [x * inv % p for x in row]
                break
            c = row[j]
            row = [(x - c * y) % p for x, y in zip(row, basis[j])]
    return width - len(basis)


def check(n, r, data=None):
    P, v, others = read(n, r) if data is None else data
    assert len(others) == r - 2
    monomials = list(product(range(n), repeat=3))
    tests = []
    for pt in [P] + others:
        for j in range(3):
            l, h = (j + 1) % 3, (j + 2) % 3
            for i in range(n):
                tests.append([int(m[j] == i) * pt[l][m[l]] * pt[h][m[h]] for m in monomials])
    for j in range(3):
        l, h = (j + 1) % 3, (j + 2) % 3
        for i in range(n):
            tests.append([int(m[j] == i) * (v[l][m[l]] * P[h][m[h]] + P[l][m[l]] * v[h][m[h]])
                          for m in monomials])
    D = r * (1 + 3 * (n - 1))
    expected = n ** 3 - (D - 1)
    for p in (101, 127):
        got = nullity(tests, p, n ** 3)
        assert got == expected, (n, r, p, got)
    return D - 1


def main():
    for n, r in CASES:
        print("%d x %d x %d rank %d: annihilator dimension %d modulo 101 and 127"
              % (n, n, n, r, n ** 3 - check(n, r)), flush=True)
    print("annihilator dimension n^3-(D-1) for 4x4x4 at rank 5 and 5x5x5 at rank 6 (modulo 101 and 127)")


if __name__ == "__main__":
    main()
