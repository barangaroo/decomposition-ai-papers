"""Exact checks for the constants and two scalar losses in Section 5 of the paper."""

from fractions import Fraction as Q
from math import comb
import sys

if not __debug__:
    raise SystemExit("Run without -O")


def exp(x):
    """Upper rational bound for exp(x)."""
    x = Q(x)
    term = total = Q(1)
    for n in range(1, 81):
        term *= abs(x) / n
        total += term
    assert abs(x) <= 40
    return 1 / total if x < 0 else total + 2 * term * abs(x) / 81


def loss(x, negative, upper):
    eps = Q(9, 100)
    gamma = Q(2 if "--mutate" in sys.argv else 6)
    if negative:
        t = x**4
        # Multiply the deficit inequality by x^8 on both intervals.
        left = eps * t * t + gamma * (t - 1) ** 2 * (x**8 if upper else 1)
        right = Q(5, 2) * (Q(11, 10) - x**5) ** 2 * x * x
    else:
        t = x**2
        left = (
            (eps * t * t + gamma * (t - 1) ** 2 * (x**4 if upper else 1))
            * Q(8, 5)
            * x**3
        )
        right = (x**5 - Q(4, 5)) ** 2 * x**4
    return left - right


def bern(negative, upper):
    # Both forms have degree at most 16.
    n = 16
    a, b = (Q(0), Q(1)) if negative else (Q(9, 10), Q(1))
    if upper:
        a, b = Q(1), Q(103, 100) if negative else Q(5, 4)
    assert loss(a, negative, upper) >= 0 and loss(b, negative, upper) > 0
    # Determine coefficients by rational interpolation at n+1 points.
    t = [Q(i, n) for i in range(n + 1)]
    mat = [
        [comb(n, k) * s**k * (1 - s) ** (n - k) for k in range(n + 1)]
        + [loss(a + s * (b - a), negative, upper)]
        for s in t
    ]
    for j in range(n + 1):
        pivot = mat[j][j]
        mat[j] = [v / pivot for v in mat[j]]
        for i in range(n + 1):
            if i != j:
                mat[i] = [x - mat[i][j] * y for x, y in zip(mat[i], mat[j])]

    def rec(row, depth):
        assert depth < 16
        if min(row) >= 0:
            return 1
        work = row[:]
        left = []
        right = []
        while work:
            left.append(work[0])
            right.append(work[-1])
            work = [(x + y) / 2 for x, y in zip(work, work[1:])]
        return rec(left, depth + 1) + rec(right[::-1], depth + 1)

    return rec([v[-1] for v in mat], 0)


def main():
    # Equality at the stationary point of the symmetric comparison.
    assert loss(Q(1), True, False) == Q(13, 200)
    assert loss(Q(1), False, True) == Q(13, 125)
    if "--base" in sys.argv:
        # A fair coin sum at its integer mean beats each neighbour.
        for m in range(2, 62, 2):
            assert comb(m, m // 2) > comb(m, m // 2 - 1) == comb(m, m // 2 + 1)
        print("Scalar centre and 30 fair binomial rows passed")
        return
    assert Q("1.10") ** 2 > Q("1.2") and Q("1.03") ** 5 > Q("1.10")
    assert Q(".9") ** 5 < Q(".8") and (Q(5, 4) ** 2 - 1) ** 2 * 6 > Q(5, 4) ** 2
    subdivisions = [bern(i, j) for i in (False, True) for j in (False, True)]
    assert exp("1.5") < Q("4.5")
    assert Q("2.25") * 122 / 121 < Q("2.3")
    assert Q(3) ** 2 * 4 * Q(3, 4) > Q("4.5") ** 2
    for c, h in [("0.22", ".765"), (".20", ".78"), (".18", ".80"), (".15", ".825")]:
        # Raise h * 3^c * exp(1/40) < 1 to the hundredth power.
        assert Q(h) ** 100 * 3 ** int(100 * Q(c)) * exp(Q(5, 2)) < 1
    assert (3 * 802 * 29 + 2) * exp(-20) < Q(".0002")
    for b, c, d, t, g in [
        ("1", ".22", ".54", ".785", 1),
        ("1.2", ".20", ".62", ".86", "1.57"),
        ("1.5", ".18", "1", ".96", "3"),
    ]:
        assert Q(b) * (Q(".91") - 6 * Q(d) / (800 * Q(c) ** 2)) - Q(t) > Q(".0002")
        assert Q(".96") * Q(g) > Q(".8") * Q(b) * exp(Q(".575") * Q(b) - Q(".465"))
    assert 1 + Q(".06") ** 2 * 161 > Q("1.57")
    assert 1 + Q(".12") ** 2 * 145 > 3
    assert 1 + Q(121, 15) > 9
    # Lower bounds on central masses.
    assert (Q(".052") - Q(1, 8 * 146)) ** 2 > Q(3, 8 * 146)
    assert Q(".323") * Q(".677") > Q(".218")
    assert Q(".96") ** 2 < 4 * Q(15, 64)
    assert Q(".0214") ** 2 * (146 * Q(15, 64)) > Q(1, 8) ** 2
    assert 2 * Q("1.225") * Q(".0214") + Q(".0214") ** 2 < Q(".055") and Q(
        "1.225"
    ) ** 2 > Q("1.5")
    assert Q(".25") / (2 * Q(".218")) < Q(".575")
    assert Q(".575") * Q(".055") < Q(".032")
    assert 1 / (12 * 146 * Q(".218")) < Q(".003")
    assert (Q(".063") - Q(1, 4 * 122)) ** 2 > Q(9, 20 * 122)
    assert Q(".187") * Q(".813") > Q(".147")
    assert (Q(".7") - Q(".023")) ** 2 > Q(".45") and Q(".023") ** 2 * 122 > Q(1, 16)
    assert Q(".86") ** 2 < Q(".75")
    assert Q(".86") > Q(".26") * exp(
        Q(".49") / (2 * Q(".147")) + 1 / (12 * 122 * Q(".147")) - Q(".5")
    )
    assert Q(".26") * (9 - Q("1.8")) > Q("1.8")
    # Upper bounds on negative terms.
    assert 1 - Q(1, 121) > Q(".991")
    for rbound, ex in [(Q(1, 4), ".46"), (Q(1, 2), ".36"), (Q(".352"), ".42")]:
        assert Q(".991") ** 2 * (1 - rbound**2) / 2 > Q(ex)
    assert Q(17, 138) < Q(".352") ** 2 and Q(24, 145) < Q(".41") ** 2
    for N, r, z, low, pref in [
        (146, ".25", 6, ".272", "1.14"),
        (146, ".25", 25, ".166", "1.37"),
        (122, ".352", 18, ".129", "1.55"),
        (122, ".41", 25, ".065", "2.1"),
    ]:
        h = (1 - Q(r)) / 2 - Q(r) / (2 * N) - Q(low)
        assert h > 0 and h * h >= Q(z, 4 * N)
        assert 4 * Q(low) * (1 - Q(low)) * Q(pref) ** 2 >= Q(N, N - 1) ** 2
    assert Q("1.14") * exp(".04") < Q("1.2")
    assert Q("1.37") * exp("-.26") < Q("1.2")
    assert Q(".18") ** 5 * 74**2 > 1 and Q(".15") ** 5 * 115**2 > 1
    assert 4 * Q(".03") * Q(".97") * 9 > Q(122, 121) ** 2
    assert 3 * exp(Q(".5") - Q(".36") * 25) < Q(".001")
    assert Q("2.3") * 12 * exp(-2 * 122 * Q(".22") ** 2) < Q(".001")
    assert exp(-1) / Q(".42") < Q(".88")
    assert Q("1.55") * exp("-3.28") * Q(".88") / Q("7.2") < Q(".008")
    assert Q("2.1") * exp("-5.98") < Q(".008")
    assert 115 * Q(".008") < 1
    assert (1 - 115 * Q(".001")) * 25 > Q("1.8")
    print("All rational comparisons passed. Bernstein pieces", subdivisions)


if __name__ == "__main__":
    main()
