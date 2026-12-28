#!/usr/bin/env python3
"""Sparse range (Theorem 3 of the paper): integer Bernstein check of inequality (3.4).

For every pair 1 <= m <= N <= 800 with 39m < 4N and m^5 > N^3 (6361 pairs) the degree-six
polynomial B(h) of (3.4), in the variable z = h/C on [0, 1], is shown positive by exact
integer Bernstein coefficients with midpoint subdivision. Also checks the partition of all
pairs (N, m), 1 <= N <= 800, 0 <= m <= N, into the four cases of the proof of Corollary 4.
Options: --base (three pairs, one per parameter row), --mutate (continuous mean bound at
(800, 82); must fail).
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as Q
from math import comb, lcm
import sys

if not __debug__:
    sys.exit("Verification requires assertions. Run without -O.")

# Each row fixes a, b and the slope s in the unshifted quadratic test.
ROWS = ((Q(11, 10), Q(1), 515), (Q(23, 20), Q(11, 10), 585),
        (Q(13, 10), Q(5, 4), 825))


def lower_mean(n, m):
    q, d = divmod(m * (m - 1), n - 1)
    return Q(n * (m*m + (n-1-d)*q*q + d*(q+1)**2), m**4)


def coefficients(n, m, row):
    """Power coefficients in t = h/C of beta + 9 h^2 kappa - 108.1 - s(h-y_min)."""
    a, b, slope = ROWS[row]
    c = Q(n, m)
    # w = m*t - 1. Then F/C^2 = m-1 - 3w + m w^2/(m-1).
    d = m - 1
    w2 = (1, -2*m, m*m)
    f = (d*(m+2)+m, -3*d*m-2*m*m, m**3)  # d * F/C^2
    # kappa = C^4/m^2 * [1 + 3 w^2/d + (F/C^2)^2/(d*(m-2))].
    denom = m*m * d**3 * (m-2)
    k = [d**3 * (m-2), 0, 0, 0, 0]
    for i in range(3):
        k[i] += 3*w2[i]*d*d*(m-2)
        for j in range(3):
            k[i+j] += f[i]*f[j]
    assert sum(k) == denom  # h = C gives kappa = C^4.
    p = [slope * lower_mean(n, m) - Q(1081, 10),
         -(384*a*a*b + 144*b*b + slope) * c,
         768*a*b*c**2, -144*b*c**3, -c**6, 0, 0]
    for i, value in enumerate(k):
        p[i+2] += 9*c**6 * value / denom
    return p


def bernstein(p):
    # Convert monomials to degree-six Bernstein coefficients on [0,1].
    # A common positive factor removes all denominators before subdivision.
    d = len(p) - 1
    denom = lcm(*(v.denominator * comb(d, j) for j, v in enumerate(p)))
    a = [v.numerator * (denom // (v.denominator * comb(d, j))) for j, v in enumerate(p)]
    return [sum(comb(i, j) * a[j] for j in range(i+1)) for i in range(d+1)]


def certify(b, depth=0):
    """de Casteljau at 1/2. Use adjacent sums and a common power of two."""
    if min(b) > 0:
        return 1, depth
    assert b[0] > 0 and b[-1] > 0, "nonpositive dyadic endpoint"
    assert depth < 20, "unresolved Bernstein interval"
    left, right = [], []
    while b:
        # The sum at level j is 2^j times the actual coefficient.
        # Give both children the same positive scale 2^6.
        left.append(b[0] << (len(b)-1))
        right.append(b[-1] << (len(b)-1))
        b = [x + y for x, y in zip(b, b[1:])]
    na, da = certify(left, depth+1)
    nb, db = certify(right[::-1], depth+1)
    return na+nb, max(da, db)


def check(n, m, mutate=False):
    assert 1 <= m <= n <= 800 and m**5 > n**3 and 39*m < 4*n and m >= 3
    row = int(n > 10*m) + int(n > 11*m)
    p = coefficients(n, m, row)
    if mutate:
        # Replace the integer overlap bound by its continuous relaxation.
        y = 1 + (Q(n, m)-1)**2/(n-1)
        p[0] += ROWS[row][2] * (y - lower_mean(n, m))
    try:
        pieces, depth = certify(bernstein(p))
    except AssertionError as exc:
        raise AssertionError(f"n={n}, m={m}, row={row+1}: {exc}") from exc
    return row, pieces, depth


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--base", action="store_true")
    mode.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        check(800, 82, mutate=True)
        return
    if args.base:
        # Three pairs already covered by the order-788 record, one in each row.
        for j, pair in enumerate(((788, 80), (788, 75), (788, 65))):
            assert check(*pair)[0] == j
        print("Three previously covered pairs checked.")
        return
    counts, rows = Counter(), Counter()
    depth = leaves = 0
    for n in range(1, 801):
        for m in range(n+1):
            if m == 0:
                counts["empty"] += 1
            elif 39*m >= 4*n:
                counts["dense"] += 1
            elif m**5 <= n**3:
                counts["star"] += 1
            else:
                row, pieces, d = check(n, m)
                rows[row+1] += 1
                leaves += pieces
                depth = max(depth, d)
                counts["sparse"] += 1
    assert counts == {"empty": 800, "dense": 287948, "star": 26091, "sparse": 6361}
    assert sum(rows.values()) == 6361
    print(dict(counts), "rows", dict(sorted(rows.items())), "leaves", leaves, "depth", depth)


if __name__ == "__main__":
    main()
