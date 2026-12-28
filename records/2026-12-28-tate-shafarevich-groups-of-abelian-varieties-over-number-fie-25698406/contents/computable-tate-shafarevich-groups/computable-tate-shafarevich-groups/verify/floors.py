"""Effective comparison in Appendix E of the paper, rule 3, with integer/rational inputs.

After division by the target, each (c, a, b, j) means c P^a L^b (log L)^j,
L = log P. The returned integer t certifies sum < 1 for EVERY L >= 2^t.
No matrix estimates or geometric coefficients are inferred by this module.
"""

if not __debug__:
    raise SystemExit("Verification requires assertions. Refusing optimized Python.")


from fractions import Fraction as Q
from math import ceil, floor


def rational(x):
    if type(x) not in (int, Q):
        raise TypeError("Use integers or exact fractions.")
    return Q(x)


def absorb(c, alpha, degree):
    """A sufficient x for c*x^degree < exp(alpha*x) for all larger x."""
    # For x >= 1, n = ceil(degree)+1 gives x^degree <= x^(n-1).
    # exp(alpha*x) >= (alpha*x/n)^n by exp(y) >= y.
    n = max(0, ceil(degree)) + 1
    return 1 + floor(c * (n / alpha) ** n)


def log_floor_exponent(terms):
    """Raise ValueError if the sum cannot be eventually strictly below one."""
    constant = Q(0)
    varying = []
    for term in terms:
        c, a, b, j = map(rational, term)
        if c < 0:
            raise ValueError("Majorants must be nonnegative.")
        if c == 0:
            continue
        if (a, b, j) > (0, 0, 0):
            raise ValueError("A positive summand eventually grows.")
        if (a, b, j) == (0, 0, 0):
            constant += c
        else:
            varying.append((c, a, b, j))
    if constant >= 1:
        raise ValueError("No strict slack in the constant terms.")
    t = 2
    for c, a, b, j in varying:
        c = c * len(varying) / (1 - constant)
        if a < 0:
            # log L >= 1, log L <= L. Absorb into exp(-a L).
            required = absorb(c, -a, max(b, 0) + max(j, 0))
            t = max(t, required.bit_length())
        elif b < 0 and j > 0:
            # Absorb into exp(-b log L) using log L >= t log 2 > t/2.
            t = max(t, 2 * absorb(c, -b, j))
        else:
            # Either L^(-beta) with a nonpositive log correction,
            # or (log L)^(-beta). Power first, then round upward.
            beta = -b if b < 0 else -j
            required = (1 + floor(c)) ** ceil(1 / beta)
            t = max(t, required.bit_length() if b < 0 else 2 * required)
    return t
