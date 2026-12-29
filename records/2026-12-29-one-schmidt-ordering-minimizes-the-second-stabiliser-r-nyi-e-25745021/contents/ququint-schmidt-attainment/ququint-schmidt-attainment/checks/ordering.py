"""Check the spectral comparison in the five differences of ordered amplitudes."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
import json

from model import ROOT, EDGES, N, ORDER, S, P


def add(*terms):
    out = Counter()
    for scalar, polynomial in terms:
        if scalar:
            out.update({m: scalar * v for m, v in polynomial.items()})
    return {m: v for m, v in out.items() if v}


def mul(*polynomials):
    out = {(): 1}
    for pol in polynomials:
        work = Counter()
        for u, c in out.items():
            for v, d in pol.items():
                work[tuple(sorted(u + v))] += c * d
        out = {m: v for m, v in work.items() if v}
    return out


@lru_cache(None)
def power(i, k):
    # lambda_i = gap_i + ... + gap_4
    return mul(*[{(j,): 1 for j in range(i, 5)}] * k)


@lru_cache(None)
def elementary(k):
    return add(*[(1, mul(*(power(i, 1) for i in indices)))
                 for indices in combinations(range(5), k)])


def coefficient(entries):
    return add(*[(weight, mul(*(elementary(k) for k in part)))
                 for part, weight in entries.items()])


@lru_cache(None)
def edge_form(r, s, h):
    return add(*[(row[h], mul(power(i, r), power(j, s)))
                 for (a, b), row in zip(EDGES, N) for i, j in [(a, b), (b, a)]])


def quadratic():
    # Twice each matrix avoids any divisions in the symmetrization.
    twice = [[{} for j in range(5)] for i in range(5)]
    for (a, b, c, d), entries in P.items():
        scale = coefficient(entries)
        for i in range(5):
            first = mul(scale, edge_form(a, b, i))
            for j in range(5):
                block = mul(first, edge_form(c, d, j))
                twice[i][j] = add((1, twice[i][j]), (1, block))
                twice[j][i] = add((1, twice[j][i]), (1, block))
    return twice


def aligned(order=ORDER):
    counts = Counter()
    for v in product(range(5), repeat=4):
        w = tuple((3 * sum(v) - j) % 5 for j in v)
        counts[tuple(sorted(order[j] for j in v + w))] += 1
    return add(*[(weight, mul(*(power(i, k) for i, k in Counter(m).items())))
                 for m, weight in counts.items()])


def verify(mutate=False):
    # N has a right block of five independent coordinates. The vertex
    # equations on K5 have rank five since r_i+r_j=0 on every edge forces r=0.
    assert all(sum(row[j] for edge, row in zip(EDGES, N) if i in edge) == 0
               for i, j in product(range(5), repeat=2))
    assert N[5:] == [[int(i == j) for j in range(5)] for i in range(5)]
    signs = [1 if (ORDER.index(i) - ORDER.index(j)) % 5 in (2, 3) else -1
             for i, j in EDGES]
    y = signs[5:]
    assert [sum(a*b for a, b in zip(row, y)) for row in N] == signs
    twice = quadratic()
    pol = add((2, coefficient(S)),
              *((y[i]*y[j], twice[i][j]) for i, j in product(range(5), repeat=2)))
    assert pol == add((2, aligned())), 'Wrong aligned polynomial'
    with open(ROOT / 'ordering.json') as stream:
        cert = json.load(stream)
    if mutate:
        cert[next(iter(cert))][0][0][1] = '5'
    rows = 0
    for m in combinations_with_replacement(range(5), 8):
        key = ''.join(map(str, m))
        diag, losses = cert.pop(key, [[], []])
        if diag or losses:
            rows += 1
        terms = []
        for i, weight in diag:
            assert type(i) is int and 0 <= i < 10 and Fraction(weight) >= 0
            terms.append((2*Fraction(weight), N[i]))
        for a, weight in losses:
            assert len(a) == 5 and all(type(j) is int for j in a)
            assert sum(b*c for b, c in zip(a, y)) == 0 and Fraction(weight) >= 0
            terms.append((-2*Fraction(weight), a))
        for i, j in product(range(5), repeat=2):
            candidate = sum(t*a[i]*a[j] for t, a in terms)
            assert candidate == twice[i][j].get(m, 0), ('Ordering mismatch', key, i, j)
    assert not cert and rows == 396
    return rows


def ties():
    """All equality faces of the six permutations up to affine equivalence."""
    opt = aligned()
    orders = [(0, 1) + t for t in permutations((2, 3, 4))]
    affine = [tuple((a*j+b) % 5 for j in range(5))
              for a in range(1, 5) for b in range(5)]
    assert {tuple(p[j] for j in f) for p in orders for f in affine} == set(permutations(range(5)))
    for p in orders:
        diff = add((1, opt), (-1, aligned(p)))
        assert all(w > 0 for w in diff.values())
        for gaps in product((0, 1), repeat=5):
            l = [sum(gaps[i:]) for i in range(5)]
            equal = not any(all(gaps[i] for i in m) for m in diff)
            assert equal == any(all(l[p[i]] == l[ORDER[f[i]]] for i in range(5))
                                for f in affine)


def maximum():
    """Newton's three nonnegative cones for the sharp uniform bound."""
    norm = add(*[(1, power(i, 2)) for i in range(5)])
    b = add((27, aligned()), (-11, mul(norm, norm, norm, norm)))
    for case in range(3):
        a, v, c, d, e = [{(j,): 1} for j in range(5)]
        subst = (
            (add((1, a), (1, d), (1, e)), v, c, d, e),
            (add((1, a), (1, d)), v, c, d, add((1, a), (1, e))),
            (a, v, c, add((1, a), (1, d)), e),
        )[case]
        coeff = add(*[(weight, mul(*(subst[i] for i in m))) for m, weight in b.items()])
        assert len(coeff) == 494 and all(t > 0 for t in coeff.values())
        assert (2,)*8 not in coeff


if __name__ == '__main__':
    import sys
    print('Exact ordering certificate, nonzero matrices', verify('--mutate' in sys.argv))
    maximum()
    ties()
