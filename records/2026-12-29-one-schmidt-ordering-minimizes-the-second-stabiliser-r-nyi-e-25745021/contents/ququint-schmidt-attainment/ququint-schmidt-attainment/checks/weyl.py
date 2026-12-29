"""Expand the invariant polynomial by extracting one coefficient per orbit.

Indices are 5a+b. Values are pairs of Python integers in Z[h], h^2 = 1-h.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from model import P, S

cache = lru_cache(None)
ZERO = (0, 0)
ONE = (1, 0)
# Twice the cosines at multiples of 2 pi / 5.
COS = ( (2, 0), (0, 1), (-1, -1), (-1, -1), (0, 1) )


def plus(c, d):
    return c[0] + d[0], c[1] + d[1]


def times(c, d):
    x, y = c
    a, b = d
    return x*a + y*b, x*b + y*a - y*b


def scale(c, n):
    return c[0]*n, c[1]*n


def divide(c, n):
    assert c[0] % n == 0 and c[1] % n == 0
    return c[0]//n, c[1]//n


def add_label(v, w):
    return 5*((v//5 + w//5) % 5) + (v+w) % 5


NEG = tuple(5*((-a) % 5) + (-b) % 5 for a, b in product(range(5), repeat=2))
GROUP = [tuple(5*((a*x + c*y) % 5) + (b*x + d*y) % 5
               for x, y in product(range(5), repeat=2))
         for a, b, c, d in product(range(5), repeat=4) if (a*d-b*c) % 5 in (1, 4)]


def charge(m):
    return 5*(sum(j//5 for j in m) % 5) + sum(m) % 5


def det(v, w):
    return ((v//5)*w - v*(w//5)) % 5


def canonical(m):
    return tuple(sorted(m))


def dual(m):
    return canonical(NEG[v] for v in m)


def monomials(k, q=0):
    for first in combinations_with_replacement(range(25), k-1):
        last = add_label(q, NEG[charge(first)])
        if not first or last >= first[-1]:
            yield first + (last,)


@cache
def orbits():
    # Every neutral monomial is enumerated, including vanishing coefficients.
    representatives, index, sizes = [], {}, []
    assert len(GROUP) == 240
    for m in monomials(8):
        if m in index:
            continue
        orbit = {canonical(g[j] for j in m) for g in GROUP}
        assert m == min(orbit)
        index.update(dict.fromkeys(orbit, len(representatives)))
        representatives.append(m)
        sizes.append(len(orbit))
    assert len(index) == sum(sizes) == 420732 and len(representatives) == 2045
    return representatives, index, sizes


@cache
def power(m):
    # Coefficient of z_m W_sum(m) in M^len(m). Average multiplication
    # on the two sides to use the real part of the Weyl phase.
    if len(m) < 2:
        return ONE
    q = charge(m)
    value = ZERO
    for i, v in enumerate(m):
        if i and v == m[i-1]:
            continue
        value = plus(value, times(COS[(3*det(q, v)) % 5], power(m[:i] + m[i+1:])))
    return divide(value, 2)


@cache
def splits(m, k, neutral=False):
    # Each distinct submultiset, once. m is sorted.
    result = []
    for ix in combinations(range(len(m)), k):
        if any(i and m[i] == m[i-1] and i-1 not in ix for i in ix):
            continue
        a = tuple(m[i] for i in ix)
        if neutral and charge(a):
            continue
        result.append((a, tuple(m[i] for i in range(len(m)) if i not in ix)))
    return result


@cache
def elementary(m):
    # Newton identities. A trace gives five times the coefficient at zero.
    if not m:
        return ONE
    if charge(m):
        return ZERO
    value = ZERO
    for k in range(1, len(m)+1):
        for a, b in splits(m, k, True):
            value = plus(value, scale(times(power(a), elementary(b)), 5*(-1)**(k-1)))
    return divide(value, len(m))


@cache
def elementary_product(m, factors):
    if not factors:
        return ONE if not m else ZERO
    if len(factors) == 1:
        assert len(m) == factors[0]
        return elementary(m)
    value = ZERO
    for a, b in splits(m, factors[-1], True):
        value = plus(value, times(elementary(a), elementary_product(b, factors[:-1])))
    return value


@cache
def pair_terms(m, k):
    # Weyl labels from the two powers must sum to zero. Antipodes
    # have the same compressed Bloch vector, and label zero gives none.
    result = defaultdict(lambda: ZERO)
    for a, b in splits(m, k):
        v = charge(a)
        if v:
            i = min(v, NEG[v])
            result[i] = plus(result[i], times(power(a), power(b)))
    return [(v, r) for v, r in result.items() if r != ZERO]


def dot4(v, w):
    # Four times the dot product of the odd-space Bloch vectors.
    r = det(v, w)
    if not r:
        return (5, 0) if v == w else (-5, 0)
    return (-1, -2) if r in (1, 4) else (1, 2)


@cache
def dot(m, indices):
    a, b, c, d = indices
    assert len(m) == a+b+c+d
    total = ZERO
    for u, v in splits(m, a+b, True):
        for i, e in pair_terms(u, a):
            for j, f in pair_terms(v, c):
                total = plus(total, times(dot4(i, j), times(e, f)))
    return scale(total, 25)


def reflection_term(m):
    # For a four-tuple x the conjugate labels are -r(x).
    weight = 0
    for x, y in splits(m, 4):
        shift = add_label(charge(x), charge(x))
        if canonical(add_label(j, shift) for j in x) == y:
            weight += 24 // prod(factorial(v) for v in Counter(x).values())
    return 625*weight


def target(m):
    value = (-reflection_term(m), 0)
    for part, c in S.items():
        value = plus(value, scale(elementary_product(m, part), c))
    for indices, coefs in P.items():
        for part, c in coefs.items():
            for u, v in splits(m, sum(part), True):
                value = plus(value, scale(times(elementary_product(u, part),
                                                dot(v, indices)), c))
    return value
