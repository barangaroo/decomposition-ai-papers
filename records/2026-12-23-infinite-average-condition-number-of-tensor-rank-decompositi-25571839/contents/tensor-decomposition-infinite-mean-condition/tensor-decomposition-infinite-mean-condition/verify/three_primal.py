"""Computational result 14, first implementation: direct boundary witnesses for 3 x q x n.

Formats checked (q <= n < r):
  * 3x4x4 at rank 5 and 3x6x6 at rank 8;
  * q = c + 2v, r = 2c + 3v, n = r - a for (v, c) in {(2,1)} u {(3,1..8)} u {(4,1..5)}
    and every a with 1 <= a <= floor(r(v-1)/(c+3v)).
The witness consists of r - 1 integer points of the Segre cone in the chart with
first coordinates one: the marked point has all other coordinates zero and velocity
one in every free coordinate; the other r - 2 points are read from SHAKE128 on the
five octets (3, q, n, r, 1), reduced modulo 101.  The program forms the affine
tangent spaces at the r - 1 points and the second-order vectors N_v at the marked
point (central differences of quadratics, exact) and asserts rank r(q+n+1) - 1
modulo 101.  Rows are eliminated with byte lanes, pivoting on the lowest index.
Standard library only.
"""
from hashlib import shake_128
from itertools import product
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

P = 101
TABLES = [bytes((k * x) % P for x in range(256)) for k in range(P)]
HALF = pow(2, -1, P)
EXCEPTIONAL = [(2, 1)] + [(3, c) for c in range(1, 9)] + [(4, c) for c in range(1, 6)]


def cases():
    yield 4, 4, 5
    yield 6, 6, 8
    for v, c in EXCEPTIONAL:
        r, w = 3 * v + 2 * c, 3 * v + c
        for a in range(1, r * (v - 1) // w + 1):
            yield c + 2 * v, r - a, r


def points(shape, r):
    """The marked point first; rows ordered by summand, then factor, then index."""
    yield [[1] + [0] * (n - 1) for n in shape]
    stream = iter(shake_128(bytes([*shape, r, 1])).digest((r - 2) * (sum(shape) - 3)))
    for _ in range(r - 2):
        yield [[1] + [next(stream) % P for _ in range(n - 1)] for n in shape]


def entries(point):
    return bytes((a * b * c) % P for a, b, c in product(*point))


def vectors(shape, pts):
    for i, pt in enumerate(pts):
        assert len(pt) == 3
        assert all(len(x) == n and x[0] == 1 and all(0 <= t < P for t in x)
                   for x, n in zip(pt, shape))
        yield entries(pt)
        for j, n in enumerate(shape):
            for k in range(1, n):
                modified = list(pt)
                modified[j] = [int(x == k) for x in range(n)]
                yield entries(modified)
                if i == 0:
                    plus, minus = list(modified), list(modified)
                    for l in range(3):
                        if j != l:
                            plus[l] = [1] + [x + 1 for x in pt[l][1:]]
                            minus[l] = [1] + [x - 1 for x in pt[l][1:]]
                    # Exact central difference of a quadratic in the step.
                    yield bytes(((a - b) * HALF) % P for a, b in zip(entries(plus), entries(minus)))


def scaled_add(row, k, pivot):
    # Every lane sum is at most 200, so no byte carries into the next.
    combined = int.from_bytes(row, "little") + int.from_bytes(pivot.translate(TABLES[k]), "little")
    return combined.to_bytes(len(row), "little").translate(TABLES[1])


def check(q, n, r, data=None):
    shape = (3, q, n)
    pts = list(points(shape, r)) if data is None else data
    assert 3 <= q <= n < r and len(pts) == r - 1
    assert r * (q + n + 1) <= 3 * q * n
    basis = {}
    for row in vectors(shape, pts):
        assert len(row) == 3 * q * n
        while True:
            j = len(row) - len(row.lstrip(b"\0"))
            assert j < len(row), (shape, r, "dependent", len(basis))
            if j not in basis:
                basis[j] = row.translate(TABLES[pow(row[j], -1, P)])
                break
            row = scaled_add(row, P - row[j], basis[j])
    assert len(basis) == r * (q + n + 1) - 1
    return len(basis)


if __name__ == "__main__":
    formats = list(cases())
    assert len(formats) == len(set(formats))
    for q, n, r in formats:
        print("3 x %d x %d rank %d boundary rank %d" % (q, n, r, check(q, n, r)), flush=True)
    print("%d formats: boundary rank r(q+n+1)-1 attained (rank modulo 101)" % len(formats))
