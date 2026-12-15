#!/usr/bin/env python3
"""Reproduce the geometric certificate table using the two packaged enumerators.

Run with the campaign directory on PYTHONPATH, or place this file beside
check_hyperstar.py and replay_hyperstar.py. All calculations are exact.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from check_hyperstar import rays as enumerate_by_support
from replay_hyperstar import ordered_extremes as enumerate_by_clipping


@dataclass(frozen=True)
class Case:
    dimension: int
    weights_times_100: tuple  # (a, b, c_1, ..., c_k), each multiplied by 100
    tolerance: Fraction
    site_count: int
    sign_tolerance: Fraction
    matrix_scale: int
    matrix: tuple
    ray_counts: tuple
    pair_minima: tuple


CASES = (
    Case(
        10, (210, 196, 275), Fraction(401, 10000), 550,
        Fraction(3520, 90729), 10**9,
        (
            (4473353, 20364669, 32966269, 5774954),
            (20364669, -29099969, 15325452, -8408535),
            (32966269, 15325452, -12017942, -1047203),
            (5774954, -8408535, -1047203, 37422054),
        ),
        (44, 30), (299005, 10401),
    ),
    Case(
        11, (218, 110, 260, 198), Fraction(3, 100), 1104,
        Fraction(1, 35), 10**8,
        (
            (758242, 778821, 243714, 850947, 1050480),
            (778821, 774208, 180809, 853059, 1057273),
            (243714, 180809, -71304, 305611, 89798),
            (850947, 853059, 305611, 939647, -1920643),
            (1050480, 1057273, 89798, -1920643, 120337),
        ),
        (68, 51, 48), (1525076, 103, 206),
    ),
    Case(
        12, (223, 106, 262, 198), Fraction(3, 100), 2136,
        Fraction(17958, 639763), 10**8,
        (
            (1245608, 1252005, 278349, 665719, 702282),
            (1252005, 1233600, 323163, 666291, 699300),
            (278349, 323163, 580372, 17700, 42542),
            (665719, 666291, 17700, 355840, -2707633),
            (702282, 699300, 42542, -2707633, 1679),
        ),
        (76, 57, 54), (4983218, 103, 206),
    ),
)


def dot(first, second):
    assert len(first) == len(second)
    return sum(x * y for x, y in zip(first, second))


def check_spectral_bound(case):
    matrix = case.matrix
    assert list(matrix) == list(zip(*matrix)), "the correction must be symmetric"
    for sign in (-1, 1):
        form = [
            [sign * entry + (case.tolerance * case.matrix_scale if i == j else 0)
             for j, entry in enumerate(row)]
            for i, row in enumerate(matrix)
        ]
        # Successive leading Schur complements have positive pivots iff the
        # symmetric form is positive definite. All pivots are Fractions.
        while form:
            pivot = form[0][0]
            assert pivot > 0, (case.dimension, sign, pivot)
            form = [
                [form[i][j] - form[i][0] * form[0][j] / pivot
                 for j in range(1, len(form))]
                for i in range(1, len(form))
            ]


def minimum_form(case, hub_count, orbit, rays):
    """Evaluate the coefficients of G_j(x,.) and test every possible y."""
    d = case.dimension - hub_count
    slots = (0, d, 1, 2) if hub_count == 1 else (0, 1, 2, d, d + 1)
    minimum = None
    for x in rays:
        if orbit == 0:
            # Same winning leaf, opposite rearrangement in the supported hubs.
            base = (x[0], *(-v for v in x[1:d]), *reversed(x[d:]))
            row = [case.matrix_scale * v for v in base]
            x_star = tuple(x[i] for i in slots)
            for slot, column in zip(slots, zip(*case.matrix)):
                row[slot] += dot(x_star, column)
        else:
            # Reverse only the j supported hubs; all other products may be negative.
            split = d + orbit
            base = (*(-v for v in x[:d]), *reversed(x[d:split]),
                    *(-v for v in x[split:]))
            p, q = case.tolerance.as_integer_ratio()
            row = [q * v + p * t for v, t in zip(base, x)]
        row_minimum = min(dot(row, y) for y in rays)
        if minimum is None or row_minimum < minimum:
            minimum = row_minimum
    return minimum


def check_case(case):
    m = case.dimension
    a, b, *cs = [Fraction(value, 100) for value in case.weights_times_100]
    k = len(cs)
    assert 2**(m-1) + (m-k)*2**(k+1) + 3**k-1 == case.site_count
    assert a >= 2 and cs[0] >= 2
    ell = max((m-3-k*b)/(a-1), (m-3)/(cs[0]-1))
    sign_tolerance = max(0, (2*ell-m+2)/(ell**2+m-1))
    assert 1 <= ell < m-2 and sign_tolerance == case.sign_tolerance < case.tolerance
    check_spectral_bound(case)

    counts, minima = [], []
    for j in range(k+1):
        support = enumerate_by_support(m, k, case.weights_times_100, j)
        clipped = set(enumerate_by_clipping(m, k, a, b, cs, j))
        assert support == clipped, (m, j, "ray sets disagree")
        assert all(gcd(*ray) == 1 for ray in support), (m, j, "nonprimitive ray")
        counts.append(len(support))
        minima.append(minimum_form(case, k, j, support))
    assert tuple(counts) == case.ray_counts, (m, counts)
    assert tuple(minima) == case.pair_minima and min(minima) >= 0, (m, minima)
    print(f"m={m}  sites={case.site_count}  rays={counts}  minima={minima}")


def main():
    for case in CASES:
        check_case(case)
    for n, tolerance, expected in (
        (11, CASES[0].tolerance, 6046560),
        (12, CASES[1].tolerance, 27469),
        (13, CASES[2].tolerance, 18032),
        (14, CASES[2].tolerance, 6675),
    ):
        p, q = tolerance.as_integer_ratio()
        gap = 2*n*q**2 - (n-1)*(q+(n+1)*p)**2
        assert gap == expected and gap > 0, (n, gap)
    print("All three certificates and four strict reduction inequalities pass.")


if __name__ == "__main__":
    main()
