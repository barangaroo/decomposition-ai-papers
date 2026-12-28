"""Exact index check for the two rank-two twists. Standard Python, no Sage or PARI."""

from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Checks require assertions. Refusing optimized Python.")

# The rank-two input is external. Prove independence and index one given that rank.
CASES = (
    (1513, ((-1225, 31080), (-1088, 34680)), (8, 5), 7, 5),
    (
        110057,
        ((F(-2598544, 25), F(1457865396, 125)), (F(69239041, 625), F(65826732036, 15625))),
        (16, 14),
        11,
        7,
    ),
)


def height_upper(d, p, bound):
    x, y = map(F, p)
    assert y and y**2 == x**3 - d * d * x
    # x(2P), then x(4P). Compare the height over Q using 27/10 < e.
    for _ in range(2):
        x = (x * x + d * d) ** 2 / (4 * x * (x * x - d * d))
        assert x > d
    assert 4 * x.numerator**3 * 10 ** (48 * bound) < 27 ** (48 * bound)


def add(p, q, d, prime):
    if p is None or q is None:
        return q if p is None else p
    x, y = p
    u, v = q
    if x == u:
        if (y + v) % prime == 0:
            return None
        slope = (3 * x * x - d * d) * pow(2 * y, -1, prime)
    else:
        slope = (v - y) * pow(u - x, -1, prime)
    z = (slope * slope - x - u) % prime
    return (z, (slope * (x - z) - y) % prime)


def multiples(n, p, d, prime):
    value = None
    for _ in range(n):
        value = add(value, p, d, prime)
    return value


def witnesses(d, points, ell, doubled=False):
    """Rule out rational divisibility for each projective coefficient pair."""
    torsion = [None, (0, 0), (d, 0), (-d, 0)] if ell == 2 else [None]
    pairs = [(0, 1)] + [(1, j) for j in range(ell)]
    needed = set(product(pairs, torsion))
    used = []
    for q in range(3, 400, 2):
        if any(q % j == 0 for j in range(2, isqrt(q) + 1)) or (d * ell) % q == 0:
            continue
        if any(t.denominator % q == 0 for p in points for t in p):
            continue

        def reduce_point(p, q=q):
            if p is not None:
                return tuple(t.numerator * pow(t.denominator, -1, q) % q for t in p)

        p, r = map(reduce_point, points)
        if doubled:
            p = add(p, p, d, q)
        group = [None] + [
            (x, y) for x in range(q) for y in range(q) if (y * y - x * x * x + d * d * x) % q == 0
        ]
        if len(group) % ell:
            continue
        image = {multiples(ell, u, d, q) for u in group}
        before = len(needed)
        for pair, t in list(needed):
            a, b = pair
            point = add(multiples(a, p, d, q), multiples(b, r, d, q), d, q)
            if add(point, reduce_point(t), d, q) not in image:
                needed.remove((pair, t))
        if len(needed) < before:
            used.append(q)
        if not needed:
            break
    return needed, used


def square(a):
    a = F(a)
    return (
        a >= 0
        and isqrt(a.numerator) ** 2 == a.numerator
        and isqrt(a.denominator) ** 2 == a.denominator
    )


def rational_add(p, q, d):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    if u == x:
        if v == -y:
            return None
        s = F(3 * x * x - d * d, 2 * y)
    else:
        s = F(v - y, u - x)
    z = s * s - x - u
    return z, s * (x - z) - y


def check_norm(d, points):
    """Count kernel classes directly by the three square tests over Q(sqrt(d))."""
    assert d % 8 == 1
    assert len([n for n in range(3, d + 1, 2) if d % n == 0]) == 3
    p, q = points
    kernel = []
    for i, j, t in product((0, 1), (0, 1), [None, (0, 0), (d, 0), (-d, 0)]):
        a = rational_add(p if i else None, q if j else None, d)
        r = rational_add(a, t, d)
        if r is None or all(square(r[0] - e) or square(d * (r[0] - e)) for e in (d, 0, -d)):
            kernel.append((i, j, t))
    assert kernel == [(0, 0, None), (1, 0, (-d if d == 1513 else 0, 0))]
    print(f"d={d}, classes becoming doubles {len(kernel)}/16, norm index {4 // len(kernel)}")


def check_covers(points):
    """Compute Kummer images by multiplying the four generator square classes."""
    d = 1513
    p, q = points
    triples = [(17, 1, 17), (1, 17, 17), (17, 17, 1)]
    # At infinity, 2 and 89 use W=0. At 17 use x=0, -d and d, respectively.
    assert 17 % 8 == 1 and pow(17, 44, 89) == 1
    for triple, x in zip(triples, [0, -d, d]):
        for z, t in zip((x + d, x, x - d), triple):
            assert z % t == 0 and (z == 0 or pow(z // t, 8, 17) == 1)

    # For all other primes the intersection has smooth genus-one reduction.
    def delta(point):
        x = point[0]
        return x + d, x, x - d

    generators = [delta(p), delta(q), (d, -1, -d), (2 * d, d, 2)]
    classes = [(1, 1, 1)]
    for g in generators:
        classes += [tuple(x * y for x, y in zip(r, g)) for r in classes]
    assert sum(all(square(t) for t in r) for r in classes) == 1
    soluble_over_k = []
    for triple in triples:
        candidates = [tuple(x * y for x, y in zip(r, triple)) for r in classes]
        assert not any(all(square(t) for t in c) for c in candidates)
        # No point in the extra coset can contribute. Its norm has the
        # nontrivial Kummer class of P, whereas rational triples have square norm.
        assert not all(square(t) for t in delta(p))
        if any(all(square(t) or square(d * t) for t in c) for c in candidates):
            soluble_over_k.append(triple)
    assert soluble_over_k == [(17, 17, 1)]
    assert 89 * (117**2 - 83**2) == 89 * 83**2 - 89**2 == d * 20**2
    print(f"d={d}, locally soluble triples {triples}, soluble over Q [], over K {soluble_over_k}")


def check_basis(d, points, bounds, log_lower, stop):
    """Check an input pair has full index under the rank-two hypothesis."""
    for prime, count in ((3, 4), (7, 8)):
        assert (
            1
            + sum(
                (y * y - x**3 + d * d * x) % prime == 0 for x in range(prime) for y in range(prime)
            )
            == count
        )
    assert d % 2 == 1 and gcd(d, 21) == 1
    assert all(d % (k * k) for k in range(2, isqrt(d) + 1))
    for p, h in zip(points, bounds):
        height_upper(d, p, h)
    # e < 11/4. The 2D Hermite bound then gives index < stop.
    assert 11**log_lower < d * 4**log_lower
    assert 64 * bounds[0] * bounds[1] < 3 * (stop * log_lower) ** 2
    for ell in (2, 3, 5):
        if ell < stop:
            failures, places = witnesses(d, points, ell)
            assert not failures, (d, ell, failures)
            print(f"d={d}, index indivisible by {ell}, reductions at {places}")
    check_norm(d, points)
    if d == 1513:
        check_covers(points)
    failures, _ = witnesses(d, points, 2, doubled=True)
    assert ((1, 0), None) in failures, "Doubling P must leave a divisible vector"


if __name__ == "__main__":
    for case in CASES:
        check_basis(*case)
