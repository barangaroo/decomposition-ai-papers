"""Computational result 14, second implementation: the same integer witnesses, modulo 127.

Independent of three_primal.py.  The witness points (integers 0..100 read from
SHAKE128 on the octets (3, q, n, r, 1), exactly as in the first implementation)
are read by separate code.  Instead of spanning vectors, the program writes the
linear conditions on a trilinear form T on C^3 x C^q x C^n that say: every first
partial derivative of T vanishes at each of the r - 1 points (T annihilates the
affine tangent spaces), and the mixed second derivative at the marked point in the
direction of the all-ones velocity vanishes (T annihilates N_v).  It asserts that
the solution space has dimension exactly 3qn - r(q+n+1) + 1.  Coordinates are
ordered with the last factor slowest, the prime is 127, and elimination pivots on
the highest nonzero coordinate.  Standard library only.
"""
from hashlib import shake_128
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

P = 127
TABLES = [bytes((k * x) % P for x in range(256)) for k in range(P)]
FORMATS = [(4, 4, 5), (6, 6, 8)]
for _v, _cmax in ((2, 1), (3, 8), (4, 5)):
    for _c in range(1, _cmax + 1):
        _r = 3 * _v + 2 * _c
        for _a in range(1, _r * (_v - 1) // (3 * _v + _c) + 1):
            FORMATS.append((_c + 2 * _v, _r - _a, _r))


def read(q, n, r):
    width = q + n
    raw = shake_128(bytes((3, q, n, r, 1))).digest(width * (r - 2))
    blocks = [[0] * width] + [list(raw[j:j + width]) for j in range(0, len(raw), width)]
    return [[[1] + [k % 101 for k in block[s:e]] for s, e in ((0, 2), (2, 1 + q), (1 + q, width))]
            for block in blocks]


def lane_add(row, k, pivot):
    total = int.from_bytes(row, "big") + int.from_bytes(pivot.translate(TABLES[k]), "big")
    return total.to_bytes(len(row), "big").translate(TABLES[1])


def check(q, n, r, data=None):
    pts = read(q, n, r) if data is None else data
    assert len(pts) == r - 1
    dims = [3, q, n]
    monomials = [tuple(reversed(m)) for m in product(*map(range, dims[::-1]))]
    tests = []
    for p in pts:
        assert list(map(len, p)) == dims
        assert all(row[0] == 1 and all(0 <= x < 101 for x in row) for row in p)
        for j in range(3):
            l, h = (j + 1) % 3, (j + 2) % 3
            for i in range(dims[j]):
                tests.append([int(m[j] == i) * p[l][m[l]] * p[h][m[h]] for m in monomials])
    marked = pts[0]
    for j in range(3):
        l, h = (j + 1) % 3, (j + 2) % 3
        for i in range(1, dims[j]):
            tests.append([int(m[j] == i) * (int(m[l] != 0) * marked[h][m[h]]
                                            + int(m[h] != 0) * marked[l][m[l]])
                          for m in monomials])
    width = len(monomials)
    basis = {}
    for t in tests:
        row = bytes(x % P for x in t)
        while True:
            stripped = row.rstrip(b"\0")
            if not stripped:
                break
            j = len(stripped) - 1
            if j not in basis:
                basis[j] = row.translate(TABLES[pow(row[j], -1, P)])
                break
            row = lane_add(row, P - row[j], basis[j])
    nullity = width - len(basis)
    assert nullity == 3 * q * n - r * (q + n + 1) + 1 >= 1, (q, n, r, nullity)
    return len(basis)


if __name__ == "__main__":
    assert len(set(FORMATS)) == len(FORMATS) == 34
    for q, n, r in FORMATS:
        print("3 x %d x %d rank %d boundary rank %d" % (q, n, r, check(q, n, r)), flush=True)
    print("%d formats: annihilator dimension 3qn - r(q+n+1) + 1 (modulo 127)" % len(FORMATS))
