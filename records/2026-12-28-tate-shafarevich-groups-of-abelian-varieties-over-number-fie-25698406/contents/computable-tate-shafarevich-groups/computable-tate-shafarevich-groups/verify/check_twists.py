"""Independent conditional BSD checks for E_1513 and E_110057 using only Python."""

from fractions import Fraction as F
from math import ceil, factorial, floor, isqrt

from check_bases import CASES, check_basis, rational_add

if not __debug__:
    raise SystemExit("Checks require assertions. Refusing optimized Python.")

BITS = 96
S = 1 << BITS


def ceil_div(a, b):
    return -(-a // b)


def exp_bounds(lo, hi):
    """Enclose exp([lo,hi]/S), returned in units of 1/S."""
    assert 0 <= lo <= hi <= 33 * S
    assert 2 * S * 33**193 < factorial(193)
    a = b = S
    for k in range(192, 0, -1):
        a = S + a * lo // (k * S)
        b = S + ceil_div(b * hi, k * S)
    return a, b + 1


def scale(d):
    """Enclose c = pi/(sqrt(8) d) by Machin's identity and integer square root."""

    def arctan(m, n):
        return sum(F((-1) ** j, (2 * j + 1) * m ** (2 * j + 1)) for j in range(n))

    lo = 16 * arctan(5, 40) - 4 * arctan(239, 41)
    hi = 16 * arctan(5, 41) - 4 * arctan(239, 40)
    s = isqrt(8 * S * S)
    return floor(lo * S * S / ((s + 1) * d)), ceil(hi * S * S / (s * d))


def theta(d, size):
    """Coefficients of the quadratic twist of eta(4z)^2 eta(8z)^2."""
    p, q = {1513: (17, 89), 110057: (157, 701)}[d]
    assert p * q == d and d % 8 == 1
    chars = []
    for prime in (p, q):
        assert all(prime % k for k in range(2, isqrt(prime) + 1))
        chars.append(
            [0] + [1 if pow(a, (prime - 1) // 2, prime) == 1 else -1 for a in range(1, prime)]
        )
    a = [0] * (size + 1)
    for u in range(1, isqrt(size) + 1, 2):
        sign_u = u if u % 4 == 1 else -u
        a[u * u] += sign_u
        for k in range(1, isqrt(size - u * u) // 2 + 1):
            a[u * u + 4 * k * k] += 2 * sign_u * (-1 if k % 2 else 1)
    for n, v in enumerate(a):
        if v:
            a[n] = v * chars[0][n % p] * chars[1][n % q]
    assert a[1] == 1
    return a


def series(zlo, zhi, a):
    """Bound z sum a_n exp(-nz) at this mesh point, including both tails."""
    n = ceil_div(20 * S, zlo)
    assert n < len(a)
    elo, ehi = exp_bounds(zlo, zhi)
    qlo, qhi = S * S // ehi, ceil_div(S * S, elo)
    assert 0 < qlo <= qhi < S
    v = 0
    for i in range(n, 0, -1):
        v = ((v * qlo) >> BITS) + (a[i] << BITS)
    v = (v * qlo) >> BITS
    # Each floor costs at most 1/S. For changes in q use sum i |a_i| <= 2n^3.
    error = n + 1 + 2 * n**3 * (qhi - qlo)
    geom = ceil_div(S, S - qhi)
    tail = 2 * F(10, 27) ** 20 * ((n + 1) * geom + geom**2)
    low = F(v - error, S) - tail
    high = F(v + error, S) + tail
    return min(zlo * low, zhi * low) / S, max(zlo * high, zhi * high) / S


def second_coefficient(d):
    """Trapezoidal rule on the completed Mellin transform, step 1/4."""
    clo, chi = scale(d)
    a = theta(d, ceil_div(20 * S, clo))
    lo = hi = 0
    j = 1
    while True:
        u = F(j, 4)
        x, y = exp_bounds(S * j // 4, S * j // 4)
        zlo, zhi = x * clo // S, ceil_div(y * chi, S)
        if zlo >= 32 * S:
            break
        v, w = series(zlo, zhi, a)
        lo += u * u * v / 4
        hi += u * u * w / 4
        j += 1
    strip_error = 48 * S / (clo * (F(27, 10) ** 24 - 1))
    truncation = 4 * u * u * F(10, 27) ** 16
    return lo - strip_error - truncation, hi + strip_error + truncation


def period(d):
    """The transformed integrand is increasing, so use left and right sums."""
    n = 8192

    def sample(j):
        poly = 4 * n**6 - 6 * j * j * n**4 + 4 * j**4 * n**2 - j**6
        return isqrt(S * S * n**6 // (d * poly))

    middle = sum(sample(j) for j in range(1, n))
    return F(8 * (sample(0) + middle), n * S), F(8 * (middle + sample(n) + n), n * S)


def height(d, p):
    """Use primitive duplication after 2P. Bound log by the integer bit length."""
    x, y = p
    assert y and y * y == x**3 - d * d * x
    X = rational_add(p, p, d)[0]
    u, v = X.numerator, X.denominator
    assert u > d * v
    for _ in range(5):
        u, v = (u * u + d * d * v * v) ** 2, 4 * u * v * (u * u - d * d * v * v)
    b = u.bit_length()
    l2 = 2 * sum(F(1, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(26))
    u2 = l2 + F(9, 4 * 3**53)
    return (b - 1) * l2 / 4096, (b + F(2, 3)) * u2 / 4096


def regulator(d, p, q):
    a, b = height(d, p)
    c, e = height(d, q)
    f, g = height(d, rational_add(p, (q[0], -q[1]), d))
    v, w = (a + c - g) / 2, (b + e - f) / 2
    return a * c - max(v * v, w * w), b * e - (0 if v <= 0 <= w else min(v * v, w * w))


def main():
    for d, points, *bounds in CASES:
        # Independence forces at least a double zero under BSD. A positive
        # second coefficient then forces exact rank two. See check_bases.py.
        check_basis(d, points, *bounds)
        lo, hi = second_coefficient(d)
        a, b = period(d)
        r, s = regulator(d, *points)
        assert 0 < lo <= hi and 0 < a <= b and 0 < r <= s
        # Torsion order 4, Tamagawa product 2*4*4, so Sha = L*/(2 Omega Reg).
        left, right = lo / (2 * b * s), hi / (2 * a * r)
        value = ceil(left)
        assert value == floor(right) == {1513: 4, 110057: 25}[d]
        # Decimal endpoints are rounded outwards only for display.
        print(
            f"E{d} quotient in [{floor(left * 10**5) / 10**5:.5f}, "
            f"{ceil(right * 10**5) / 10**5:.5f}], integer {value}"
        )


if __name__ == "__main__":
    main()
