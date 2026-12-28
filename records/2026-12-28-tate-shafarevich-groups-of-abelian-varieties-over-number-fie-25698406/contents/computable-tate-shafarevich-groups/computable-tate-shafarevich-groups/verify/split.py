"""Exact Kummer tests for the two elliptic quotients of a genus-two curve."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Refusing optimized Python, which disables assertions.")

# The independent elliptic computations are pilot.py and check_twists.py in this folder.
DATA = {
    1: ((), ()),
    1513: ((17, 89), (-1225, -1088)),
    110057: ((157, 701), (Q(-2598544, 25), Q(69239041, 625))),
}


def roots(d):
    return -d, 0, d


def kummer(d, x, rotate):
    row = [x - e for e in roots(d)]
    if 0 in row:
        row[row.index(0)] = prod(t for t in row if t)
    if rotate:
        row = row[1:] + row[:1]
    return row


def local(a, p):
    """Square class, with 0 encoding the real place."""
    assert a
    a = a.numerator * a.denominator
    if not p:
        return int(a < 0)
    b = 0
    while a % p == 0:
        b ^= 1
        a //= p
    if p == 2:
        return b + 2 * ((a % 8) // 2)
    return b + 2 * int(pow(a, (p - 1) // 2, p) != 1)


def closure(vectors):
    group = {(0, 0)}
    for a, b in vectors:
        group |= {(c ^ a, d ^ b) for c, d in group}
    return group


def local_image(d, p, rotate):
    size = 2 if p == 0 else 8 if p == 2 else 4
    samples = []
    for x in (*roots(d), *range(-32, 64), *(Q(k, 4) for k in range(1, 80, 2))):
        row = kummer(d, x, rotate)
        if not local(prod(row), p):
            samples.append(tuple(local(t, p) for t in row[:2]))
            image = closure(samples)
            assert len(image) <= size
            if len(image) == size:
                return image
    raise AssertionError((d, p, rotate, samples))


def encode(a, basis):
    a = a.numerator * a.denominator
    sign = int(a < 0)
    a = abs(a)
    assert a
    for i, p in enumerate(basis[1:], 1):
        while a % p == 0:
            a //= p
            sign ^= 1 << i
    assert isqrt(a) ** 2 == a
    return sign


def identities(n, mutate):
    # Each cleared polynomial has degree at most three in w = x^2.
    d = 2 * n
    for w in range(1, 5):
        h = 6 * (w + 4 * d) * (w + d) * (w - 2 * d)
        a = Q(w + d, 6)
        b = -Q(w + 4 * d, 3 * w)
        assert a**3 - n**2 * a == Q(h, 36**2)
        assert b**3 - b == Q(4 * h, 81 * w**3)
    labels = []
    for w, e in zip((-4 * d, -d, 2 * d), roots(n)):
        assert Q(w + d, 6) == e
        labels.append(-Q(w + 4 * d, 3 * w))
    expected = roots(1) if mutate else (0, 1, -1)
    assert tuple(labels) == expected, "wrong identification of the two 2-torsion groups"


def check(n, mutate=False):
    identities(n, mutate)
    primes, generators = DATA[n]
    basis = (-1, 2, *primes)
    assert n == prod(primes)
    assert all(p > 2 and all(p % k for k in range(2, p)) for p in primes)
    places = (0, 2, *primes)
    reps = [
        prod(p for i, p in enumerate(basis) if a >> i & 1)
        for a in range(1 << len(basis))
    ]
    sels = set(product(range(len(reps)), repeat=2))
    sizes = []
    for p in places:
        images = local_image(n, p, False) | local_image(1, p, True)
        span = closure(images)
        sizes.append(len(span))
        char = [local(a, p) for a in reps]
        sels = {(a, b) for a, b in sels if (char[a], char[b]) in span}
    rational = []
    for d, rotate, xs in [(n, False, (*roots(n), *generators)), (1, True, roots(1))]:
        for x in xs:
            row = kummer(d, x, rotate)
            assert encode(prod(row), basis) == 0
            rational.append(tuple(encode(a, basis) for a in row[:2]))
    mw = closure(rational)
    assert mw <= sels
    print(
        n,
        "local sizes",
        sizes,
        "Sel",
        len(sels),
        "rational",
        len(mw),
        "Sha[psi]",
        len(sels) // len(mw),
    )
    assert (sizes, len(sels), len(mw)) == (
        ([4, 64], 16, 16) if n == 1 else ([4, 64, 16, 16], 256, 64)
    )
    return sizes, len(sels), len(mw)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", action="store_true")
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    for n in [1] if args.base else DATA:
        check(n, args.mutate)
