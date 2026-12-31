"""Independent root counts, binomial identities and numerical enclosure cross-checks."""

import math
import sys
import sympy as s
from flint import arb, ctx

if not __debug__:
    raise SystemExit("Run without -O")
ctx.prec = 160
x = s.Symbol("x")
Q = s.Rational


def roots():
    for lo, hi, ex in [
        (
            0,
            1,
            (6 * (1 - x**4) ** 2 + Q(9, 100) * x**8)
            - Q(5, 2) * x**2 * (Q(11, 10) - x**5) ** 2,
        ),
        (
            1,
            Q(103, 100),
            x**6 * (6 * (x**4 - 1) ** 2 + Q(9, 100))
            - Q(5, 2) * (Q(11, 10) - x**5) ** 2,
        ),
        (
            Q(9, 10),
            1,
            Q(8, 5) * (Q(9, 100) * x**4 + 6 * (x**2 - 1) ** 2)
            - x * (x**5 - Q(4, 5)) ** 2,
        ),
        (
            1,
            Q(5, 4),
            Q(8, 5) * x**3 * (Q(9, 100) + 6 * (x**2 - 1) ** 2) - (x**5 - Q(4, 5)) ** 2,
        ),
    ]:
        p = s.Poly(ex, x)
        assert p.eval(lo) > 0 and p.eval(hi) > 0 and p.count_roots(lo, hi) == 0


def kernels():
    r, j, M = s.symbols("r j M")
    N = M + 2
    d = 2 * j - M
    num = N - d * d + 2 * r * d * (N - 1)
    u = j - (1 + r) * M / 2 - r / 2
    assert s.expand(num - N - r**2 * (N - 1) ** 2 + 4 * u * u) == 0
    a, b = s.symbols("a b")
    assert (
        s.expand(
            (a + b) * (M + 1 - 2 * j) * (j + 1)
            + (a - b) * (2 * j + 1 - M) * (M - j + 1)
            - (a * (N - d**2) - b * d * (N - 1))
        )
        == 0
    )
    count = 0
    for k in range(4, 13):
        q = Q(k, 16)
        a = 1 - q
        R = 2 * q - 1
        for m in range(35):

            def bin(n, j):
                if 0 <= j <= n:
                    return math.comb(n, j) * q**j * a ** (n - j)
                return 0

            for j in range(-2, m + 3):
                y = q * q * (3 - 4 * q) * (
                    a / q * bin(m, j) - bin(m, j - 1)
                ) + a * a * (4 * q - 1) * (q / a * bin(m, j) - bin(m, j + 1))
                val = j - q * m - R / 2
                assert y * (m + 2) * (m + 1) == bin(m + 2, j + 1) * (
                    m + 2 + R**2 * (m + 1) ** 2 - 4 * val**2
                )
                count += 1
    return count


def enclosures():
    # A separate set of comparisons against the constants as stated.
    a = arb
    for h, c in [(".765", ".22"), (".780", ".20"), (".800", ".18"), (".825", ".15")]:
        assert a(h).log() + a(c) * a(3).log() < -a(1) / 40
    assert (3 * a(802) ** a("1.5") + 2) * a(-20).exp() < a(".0002")
    for b, c, t, D, r in [
        ("1", ".22", ".785", ".54", "0"),
        ("1.2", ".20", ".86", ".62", ".06"),
        ("1.5", ".18", ".96", "1", ".12"),
    ]:
        b, c, t, D, r = map(a, (b, c, t, D, r))
        gm = 1 + (800 * c + 1) * r * r
        assert b * (a(".91") - 6 * D / (800 * c * c)) > t + a(".0002")
        # At most b standardized square.
        N = a(146)
        p = a(".375") - a(".5") * (b / N).sqrt() - 1 / (8 * N)
        assert p > a(".322")
        h = (b.sqrt() + 1 / (8 * (a(15) * N / 64).sqrt())) ** 2 / (8 * p * (1 - p))
        low = (a(15) / 16).sqrt() * (a(".5") - h - 1 / (12 * N * p * (1 - p))).exp()
        assert low * gm > a(".80") * b
    # Positive weights, outer range.
    N = a(122)
    p = a(".25") - a(".5") * (a("1.8") / N).sqrt() - 1 / (4 * N)
    L = (a("1.8").sqrt() / 2 + 1 / (4 * N.sqrt())) ** 2 / (2 * p * (1 - p))
    assert (a(3) / 4).sqrt() * (a(".5") - L - 1 / (12 * N * p * (1 - p))).exp() > a(
        ".26"
    )
    for tier in [".15", ".18"]:
        assert a(tier) ** (-a("2.5")) < 115
    # Negative terms, using the endpoints of ranges for z.
    for m, r, low, high in [
        (146, ".25", 1, 6),
        (146, ".25", 6, 25),
        (122, ".352", 9, 18),
        (122, ".41", 18, 25),
    ]:
        N = a(m)
        r = a(r)
        p = (1 - r) / 2 - (a(high) / N).sqrt() / 2 - r / (2 * N)
        fac = N / (N - 1) / (4 * p * (1 - p)).sqrt()
        e = (1 - r * r) / 2 * (1 - 1 / (N - 1)) ** 2
        if m == 146:
            assert e > a(".4")
            assert fac * (a(".1") - (e - a(".4")) * low).exp() < a("1.2")
        elif low == 9:
            assert fac * (a(".5") - e * low - 1).exp() / (e * (low - a("1.8"))) < a(
                ".008"
            )
        else:
            assert fac * (a(".5") - low * e).exp() < a(".008")
    assert a(3) * (a(".5") - 25 * a(".36")).exp() < a(".001")
    assert a("2.3") * a(122).sqrt() * (-244 * a(".22") ** 2).exp() < a(".001")


if __name__ == "__main__":
    roots()
    enclosures()
    print(
        "Sturm counts zero, algebraic identities and interval bounds passed,",
        kernels(),
        "rational kernel examples",
    )
