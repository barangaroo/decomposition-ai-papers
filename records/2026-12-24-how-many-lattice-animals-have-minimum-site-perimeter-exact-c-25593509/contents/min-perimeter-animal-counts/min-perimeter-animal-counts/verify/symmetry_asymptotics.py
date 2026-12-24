"""Computational observation 26 (not a proof): exact G and J against the expansions of Theorem 18.

For each grid, each H0 in {50, 300, 1800}, each perimeter parameter p in {d*H0, d*H0 + 1} and each
parity of n, take the smallest n with that perimeter parameter and parity (24 sizes in all). Compute the
exact integers G (translation classes) and J (classes with a nontrivial symmetry) with symmetry.py, and
compare them in 120-digit decimal arithmetic with

    G ~ C X^(-3/2) e^(2R) (1 - 3/(2R) + 3/(4R^2)),    J ~ D X^(-1) e^R (1 - 1/R),    R = sqrt(A X),

using the constants A, C, X and the parity constants D of Theorem 18. Asserts that every relative error
drops by at least five orders of magnitude from H0 = 50 to H0 = 1800 within each parity class, and that
at H0 = 1800 the errors are below 1e-50 (G) and 1e-9 (J). This tests the constants (a wrong parity
constant D gives a relative error of order one); it does not prove the expansions."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))
import time
from functools import lru_cache
from decimal import Decimal as Dec, getcontext
import symmetry

getcontext().prec = 120
exact_counts = lru_cache(None)(symmetry.count)


def pi():
    """pi by Machin's formula in the current decimal precision."""
    getcontext().prec += 10

    def arctan_inv(x):
        x = Dec(x)
        total, term, k, x2 = Dec(0), 1 / x, 0, x * x
        while True:
            t = term / (2 * k + 1)
            if t == 0 or abs(t) < Dec(10) ** (-(getcontext().prec + 2)):
                break
            total += t if k % 2 == 0 else -t
            term /= x2
            k += 1
        return total
    v = 16 * arctan_inv(5) - 4 * arctan_inv(239)
    getcontext().prec -= 10
    return +v


PI = pi()
S3, S2 = Dec(3).sqrt(), Dec(2).sqrt()


def constants(d, p, n):
    if d == 6:
        A, C, shift = PI ** 2, 1 / (8 * S3), Dec(1) / 4
        D = Dec(3) / (4 * S3) if p % 2 == 0 else (Dec(7) if n % 2 else Dec(9)) / (4 * S3)
    else:
        A, C, shift = 8 * PI ** 2 / 9, 1 / (9 * S2), Dec(1) / 3
        D = Dec(1) / 3 if p % 2 else (Dec(5) / 6 if n % 2 else Dec(25) / 18)
    return A, C, D, shift


def sizes():
    out = []
    for d in (4, 6):
        choose = 3 if d == 6 else 4
        for H0 in (50, 300, 1800):
            for p in (d * H0, d * H0 + 1):
                m = ((p - 1) ** 2 + choose) // (2 * d) + 1
                for npar in (0, 1):
                    n = m + ((m - npar) % 2)
                    nominal = p * p + choose - 2 * d * n
                    assert 0 < nominal < 2 * p - 1 and symmetry.perimeter_parameter(d, n) == p
                    out.append((d, H0, p, n, nominal))
    return out


def log10_rel(exact_value, approx):
    return float((abs(Dec(exact_value) / approx - 1)).log10())


def evaluate(d, p, n, nominal, constants_fn=constants):
    G, J, rot, free = exact_counts(d, n)
    assert 0 < J < G and free <= rot <= G and 2 * d * free >= G + J
    A, C, D, shift = constants_fn(d, p, n)
    X = Dec(nominal) / (2 * d) - shift
    R = (A * X).sqrt()
    g = C * (2 * R).exp() * (1 - 3 / (2 * R) + 3 / (4 * R * R)) / (X * X * X).sqrt()
    j = D * R.exp() * (1 - 1 / R) / X
    return log10_rel(G, g), log10_rel(J, j), G, J


def run(constants_fn=constants, quiet=False):
    table = {}
    for d, H0, p, n, nominal in sizes():
        table[(d, H0, p % 2, n % 2)] = (p, n) + evaluate(d, p, n, nominal, constants_fn)
    for d in (4, 6):
        for parity in ((0, 0), (0, 1), (1, 0), (1, 1)):
            eg = [table[(d, H0) + parity][2] for H0 in (50, 300, 1800)]
            ej = [table[(d, H0) + parity][3] for H0 in (50, 300, 1800)]
            assert eg[2] < eg[0] - 5 and ej[2] < ej[0] - 5, (d, parity, eg, ej)
            assert eg[2] < -50 and ej[2] < -9, (d, parity, eg, ej)
    if not quiet:
        for d in (6, 4):
            for H0 in (50, 300, 1800):
                row = [table[(d, H0) + par] for par in ((0, 0), (0, 1), (1, 0), (1, 1))]
                print(f"  grid d={d} H0={H0}: (p, n, log10 rel. error G, log10 rel. error J) = " +
                      "; ".join(f"({r[0]}, {r[1]}, {r[2]:.1f}, {r[3]:.1f})" for r in row))
    return table


if __name__ == "__main__":
    t0 = time.time()
    table = run()
    big = table[(6, 1800, 0, 1)]
    print(f"  example: hexagonal n = {big[1]}: G has {len(str(big[4]))} digits, J has {len(str(big[5]))} digits, "
          f"J/G = {Dec(big[5]) / Dec(big[4]):.3E}")
    print(f"time {time.time() - t0:.1f} s")
    print("SYMMETRY ASYMPTOTICS: ALL CHECKS SUCCEEDED (24 sizes; an observation, not a proof)")
