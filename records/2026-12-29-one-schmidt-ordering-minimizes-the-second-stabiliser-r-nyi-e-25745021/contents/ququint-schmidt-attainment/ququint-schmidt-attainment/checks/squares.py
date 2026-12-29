"""Exact positivity and coefficient checks for the six real Gram matrices."""
from itertools import combinations_with_replacement
from math import isqrt

import numpy as np
from flint import fmpz_mat

from model import load
from weyl import (ZERO, ONE, charge, canonical, dual, elementary_product,
                  monomials, orbits, plus, times)

BLOCKS = [(4, 1, (), 780), (4, 0, (), 740), (3, 1, (2,), 85),
          (3, 0, (2,), 80), (2, 1, (3, 1), 5), (2, 1, (4,), 10)]


def propose_lower(b, scale):
    """Supply an integer triangular matrix. Only the subsequent exact test is used."""
    n = len(b)
    unit = 1 << 52
    lower = np.zeros((n, n), dtype=np.int64)
    for j in range(n):
        x = np.array([b[i][j]*unit//(2*scale) for i in range(j, n)], dtype=np.int64)
        x[0] -= unit//4000
        x -= lower[j:, :j] @ lower[j, :j]
        diag = isqrt(int(x[0]))
        lower[j, j] = diag
        lower[j+1:, j] = x[1:]//diag
    return fmpz_mat(lower.tolist()), unit


def positive(n, upper, corr, scale, den):
    # The Gram matrix is B/(2 scale) + C/(2 den). Diagonals in B
    # and C are doubled. All arithmetic that certifies the sign is exact.
    b = [[0]*n for _ in range(n)]
    correction_norm = [0]*n
    unit = 10**125
    h = (isqrt(5*unit*unit)-unit)//2
    assert h*h + h*unit < unit*unit < (h+1)**2 + (h+1)*unit
    for k, (i, j) in enumerate(combinations_with_replacement(range(n), 2)):
        b[i][j] = b[j][i] = upper[k]*(2 if i == j else 1)
        if k in corr:
            a, t = corr[k]
            bound = max(abs(a*unit+t*h), abs(a*unit+t*(h+1)))
            correction_norm[i] += bound
            correction_norm[j] += bound
    lower, square_unit = propose_lower(b, scale)
    residual = (fmpz_mat(b)*square_unit - (lower*lower.transpose())*(2*scale)).tolist()
    main_den = 2*scale*square_unit
    corr_den = 2*den*unit
    for i, row in enumerate(residual):
        minimum = int(2*row[i] - sum(map(abs, row)))
        # Strict row dominance after subtracting I/10000.
        assert (10000*minimum-main_den)*corr_den > 10000*correction_norm[i]*main_den, \
               ('Gram lower bound failed', n, i)


def read_block(data, spec, scale, den):
    k, q, factor, n = spec
    assert data['degree'] == k and data['charge'] == q
    assert tuple(data['elementary']) == factor and sum(factor)+2*k == 8
    upper = data['upper']
    assert len(upper) == n*(n+1)//2 and all(type(v) is int for v in upper)
    corr = {}
    for j, a, b in data['corrections']:
        assert all(type(i) is int for i in (j, a, b))
        assert 0 <= j < len(upper) and j not in corr
        corr[j] = a, b
    polynomials = []
    for terms in data['polynomials']:
        poly = []
        for mon, a, b in terms:
            assert type(a) is int and type(b) is int
            assert len(mon) == k and all(type(i) is int and 0 <= i < 25 for i in mon)
            m = canonical(mon)
            assert charge(m) == q
            poly.append((m, (a, b)))
        polynomials.append(poly)
    assert len(polynomials) == n
    if k == 4 and q == 0:
        # This makes the quantitative conclusion independently checkable.
        from weyl import det, NEG
        assert all(len(p) == 1 and p[0][1] == ONE for p in polynomials)
        have = {p[0][0] for p in polynomials}
        assert len(have) == n
        assert all(canonical([i, NEG[i], j, NEG[j]]) in have
                   for i in range(1, 25) for j in range(i+1, 25) if det(i, j))
    positive(n, upper, corr, scale, den)
    return polynomials, upper, corr


def contribution():
    cert = load('squares')
    scale, den = cert['scale'], cert['denominator']
    assert scale > 0 and den > 0 and den % scale == 0
    assert len(cert['blocks']) == len(BLOCKS)
    reps, tags, _ = orbits()
    result = [ZERO]*len(reps)
    for block, spec in zip(cert['blocks'], BLOCKS):
        polynomials, upper, corr = read_block(block, spec, scale, den)
        _, _, factors, n = spec
        conjugates = [[(dual(m), c) for m, c in p] for p in polynomials]
        if factors:
            multiplier = [(m, elementary_product(m, factors))
                          for m in monomials(sum(factors))]
        else:
            multiplier = [((), ONE)]
        # In each orbit the two conjugate cross terms have equal totals
        # because -I is in the group. The upper list already counts both.
        for k, (i, j) in enumerate(combinations_with_replacement(range(n), 2)):
            a, b = corr.get(k, ZERO)
            coeff = upper[k]*(den//scale) + a, b
            for m, u in conjugates[i]:
                x = times(u, coeff)
                for t, v in polynomials[j]:
                    c = times(x, v)
                    mt = m + t
                    for e, w in multiplier:
                        pos = tags[canonical(mt+e)]
                        result[pos] = plus(result[pos], times(c, w))
    return result, den
