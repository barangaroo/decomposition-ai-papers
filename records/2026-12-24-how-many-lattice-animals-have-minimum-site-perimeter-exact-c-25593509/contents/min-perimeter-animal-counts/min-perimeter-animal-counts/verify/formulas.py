"""Exact count formulas of Theorems 1 and 3 (hexagonal and square cells), standard library only.

hex_count(n): number of fixed polyhexes with n cells and minimum perimeter (Theorem 1).
square_count(n): number of fixed polyominoes with n cells and minimum site perimeter (Theorem 3).
Both are evaluated in exact integer / rational arithmetic.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as Fr
from math import isqrt


def ceil_sqrt(m):
    r = isqrt(m)
    return r if r * r == m else r + 1


def mul(a, b, K):
    c = [0] * (K + 1)
    for i, x in enumerate(a[:K + 1]):
        if x:
            for j in range(K + 1 - i):
                c[i + j] += x * b[j]
    return c


def pw(a, e, K):
    r = [1] + [0] * K
    for _ in range(e):
        r = mul(r, a, K)
    return r


def P(K, step=1):
    """prod_{m>=1} (1 - q^(step*m))^(-1), coefficients 0..K."""
    c = [1] + [0] * K
    m = step
    while m <= K:
        for i in range(m, K + 1):
            c[i] += c[i - m]
        m += step
    return c


def B(K, step=1, odd_only=False):
    """prod_{m>=1} (1 + q^(step*m)), optionally over odd m only."""
    c = [1] + [0] * K
    m = 1
    while step * m <= K:
        e = step * m
        for i in range(K, e - 1, -1):
            c[i] += c[i - e]
        m += 2 if odd_only else 1
    return c


def hex_series(K):
    """b(k) = [q^k] prod (1-q^j)^(-6)."""
    return pw(P(K), 6, K)


def square_factors(K):
    """F0 = P(q) B(q^2) prod_{m odd}(1+q^(3m)),  F1 = P(q^4) B(q)^2 B(q^6)."""
    F0 = mul(mul(P(K), B(K, 2), K), B(K, 3, odd_only=True), K)
    b1 = B(K)
    F1 = mul(mul(P(K, 4), mul(b1, b1, K), K), B(K, 6), K)
    return F0, F1


# ---------------------------------------------------------------- hexagonal cells
def hex_p(n):
    return ceil_sqrt(12 * n - 3)


def hex_H(n):
    p = hex_p(n)
    return Fr(p * p + 3, 12) - n


def hex_envelopes(n):
    """Theorem 1 in envelope coordinates: list of deficits s = H - Q(u,v,z) >= 0 over the coset Gamma_p."""
    p, H = hex_p(n), hex_H(n)
    R = isqrt(int(H)) + 3
    out = []
    for iu in range(p // 3 - R - 1, p // 3 + R + 2):
        u = iu - Fr(p, 3)
        for iv in range(p // 3 - R - 1, p // 3 + R + 2):
            v = iv - Fr(p, 3)
            for iz in range(-(p - 1) // 2 - R - 1, -(p - 1) // 2 + R + 2):
                z = iz + Fr(p - 1, 2)
                s = H - (u * u + u * v + v * v + z * z)
                if s >= 0:
                    assert s.denominator == 1, "non-integral deficit"
                    out.append((u, v, z, int(s)))
    return out


def hex_count(n, series=None):
    ks = [e[3] for e in hex_envelopes(n)]
    K = max(ks)
    b = series if series is not None and len(series) > K else hex_series(K)
    return sum(b[k] for k in ks)


def hex_count_geometric(n):
    """Same count, enumerating envelope hexagons by widths A,B,C and truncations l,r directly."""
    p = hex_p(n)
    ks = []
    for A in range(1, p):
        for Bw in range(1, p - A):
            C = p - A - Bw
            S = A + Bw - 1 - C
            for l in range(S + 1):
                r = S - l
                if min(l, r, A - 1 - l, A - 1 - r, Bw - 1 - l, Bw - 1 - r) < 0:
                    continue
                M = A * Bw - l * (l + 1) // 2 - r * (r + 1) // 2
                if M >= n:
                    ks.append(M - n)
    b = hex_series(max(ks))
    return sum(b[k] for k in ks)


# ---------------------------------------------------------------- square cells
def square_p(n):
    return ceil_sqrt(8 * n - 4)


def square_H(n):
    p = square_p(n)
    return Fr(p * p + 4, 8) - n


def square_rectangles(n):
    """Theorem 3: list of (W, Hs, eps, k, c) with W+Hs=p, W,Hs>=2, k=M-n>=0."""
    p = square_p(n)
    out = []
    for W in range(2, p - 1):
        Hs = p - W
        for eps in (0, 1):
            WH = W * Hs
            M = (WH + (1 if eps == 0 else -1) * (WH % 2)) // 2
            k = M - n
            if k < 0:
                continue
            c = sum(1 for i in (0, W - 1) for j in (0, Hs - 1) if (i + j) % 2 == eps)
            out.append((W, Hs, eps, k, c))
    return out


def square_count(n, factors=None):
    if n == 1:
        return 1
    rects = square_rectangles(n)
    K = max(r[3] for r in rects)
    if factors is None or len(factors[0]) <= K:
        factors = square_factors(K)
    F0, F1 = factors
    cache = {}
    tot = 0
    for (W, Hs, eps, k, c) in rects:
        if c not in cache:
            cache[c] = mul(pw(F0, c, K), pw(F1, 4 - c, K), K)
        tot += cache[c][k]
    return tot
