"""Exact integer checks of the arithmetic used in the proofs of Lemma 7, Lemma 12,
Proposition 13, Theorem 3 and Theorem 4 (case split).  This replays the inequalities and the case split on
finite parameter ranges; the paper proves them for all parameters by algebra.  It does
not check the geometric arguments.  Standard library only.
"""
import sys

if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")

EXCEPTIONAL = {(2, 1)} | {(3, c) for c in range(1, 9)} | {(4, c) for c in range(1, 6)}
DIRECT = {(4, 4, 5), (6, 6, 8)}
for _v, _c in EXCEPTIONAL:
    _r, _w = 3 * _v + 2 * _c, 3 * _v + _c
    for _a in range(1, _r * (_v - 1) // _w + 1):
        DIRECT.add((_c + 2 * _v, _r - _a, _r))


def ceil_div(x, y):
    return -(-x // y)


def binary():
    """Lemma 7 applied to binary formats (Theorem 3): thresholds and slot loads."""
    for b in range(3, 12):
        assert (1 << b) // (b + 2) < 2 * b * b          # orders d = b+1 <= 12 need witnesses
    for b in range(4, 3000):
        assert 2 * b**3 - 2 * b**2 - 13 * b - 5 > 0     # ratio of successive bounds below two
    for b in range(12, 3000):
        M = 1 << b
        assert M >= (2 * b * b + 1) * (b + 2)
        h, r = M // (b + 2), (2 * M) // (b + 2)
        assert h >= 2 * b * b and h == r // 2 and r == M * 2 // (b + 2)
        assert r <= M - b
        if b <= 60:
            half = ceil_div(b, 2)
            k, eps = half // 2, half % 2
            if r % 2:
                donor = (h + 1) * b - eps - 2 * k
                receiver = h * b - (1 - eps) + 2 * k
                assert donor - receiver in (0, 1) and donor + receiver == r * b - 1
                assert max(donor, receiver) <= M - r and 2 * k <= h
            else:
                assert h * b <= M - r
            # Step 1: paired and special spaces, then (2b-1) additions of size 2b.
            assert 2 * b * k + b + 2 + (2 * b - 1) * 2 * b < M
            # Step 2: one star at a time with b additions of size 2b.
            assert 2 * b * b < h - 2 * k + b and 2 * k < b
    for d in range(3, 13):
        assert (1 << d) // (d + 1) == (2 * (1 << (d - 1))) // (d + 1)
    return 3000 - 12


def three_way(limit=120):
    """Case split for 3 x q x n with 3 <= q <= n < r and r(q+n+1) <= 3qn (Theorem 4)."""
    counts = {"square-route": 0, "graph-route": 0, "direct": 0, "cubic": 0, "v2-vanishing": 0}
    for q in range(3, limit):
        for n in range(q, limit):
            for r in range(n + 1, 3 * q * n // (n + q + 1) + 1):
                a, b = r - n, r - q
                e = 3 * q * n - r * (n + q + 1)
                assert e >= 0 and 0 < a <= b
                assert e == r * r - 2 * r * (a + b) + 3 * a * b - r
                if 3 * b <= r:
                    if r - 3 * a >= 3:
                        counts["square-route"] += 1
                    else:
                        assert a == b and r == 3 * a + 2 and n == q == 2 * a + 2
                        if a <= 2:
                            assert (q, n, r) in DIRECT
                            counts["direct"] += 1
                        else:
                            counts["graph-route"] += 1
                    continue
                c, v = 3 * b - r, 2 * q - r
                w = c + 3 * v
                assert c > 0 and v >= 2 and r == 2 * c + 3 * v and b == c + v
                assert n < 2 * q - 2 and r < 2 * q
                amax = r * (v - 1) // w
                assert a <= amax and e == r * (v - 1) - a * w
                assert amax >= v - 1 and amax < 2 * (v - 1) and r > w
                m, f = divmod(c, v)
                if (v, c) in EXCEPTIONAL:
                    assert (q, n, r) in DIRECT
                    counts["direct"] += 1
                elif v == 2:
                    assert c >= 2 and 3 * (ceil_div(c, 2) + 2) <= 2 * c + 6
                    assert 3 * (ceil_div(c, 2) + 2) < 2 * c + 6 or c == 3
                    counts["v2-vanishing"] += 1
                else:
                    assert amax >= v or v >= 5
                    counts["cubic"] += 1
    return counts


def cubic(vmax=80, cmax=300):
    """Inequalities in the proofs of Lemma 12 and Proposition 13 (a = floor(r(v-1)/w))."""
    checked = 0
    for v in range(2, vmax):
        for c in range(1, cmax):
            r, w = 3 * v + 2 * c, 3 * v + c
            a = r * (v - 1) // w
            e = r * (v - 1) - a * w
            m, f = divmod(c, v)
            assert v - 1 <= a < 2 * (v - 1)
            assert (a <= v - 1) == (c * (v - 2) < 3 * v)
            assert r - 2 >= 2 * v and r - 2 > 2 * (a - 1) and r + e > 2 * v
            assert w * a <= r * (v - 1)                      # r/a >= w/(v-1)
            assert w > 3 * (v - 1)
            # degrees of summands and marks per summand in the semistability lemma
            M_E = 3 + ceil_div(c, v)
            assert 3 * (m + 2) - M_E >= 2 and v * M_E >= w and v * M_E - w < v
            if v == 2:
                assert a == 1
            if a >= v:
                if v <= 5:
                    assert m >= 1
                for k in range(1, v):
                    # k [v + k - 5 - 2f/v + 2m(v-1)] + 1 >= 0, multiplied by v
                    assert k * (v * (v + k - 5) - 2 * f + 2 * m * (v - 1) * v) + v >= 0
                    # exact form of the difference before simplification, times v
                    lhs = k * r * (v - 1)
                    rhs = v * (k * (v + 2 * f + (v - k)) + 2 * (k - 1) + 1)
                    assert lhs - rhs == v * (k * (v + k - 5 + 2 * m * (v - 1)) + 1) - 2 * f * k
            if a == v - 1 and v >= 5:
                assert 1 <= c <= 4 and f == c and m == 0 and e == c * (v - 1)
                assert r < 6 * a and (c != 1 or r < 5 * a)
                for k in range(1, v):
                    s = v - k
                    base = s * c + (r - 2) * (k - 1) - k * (v + 2 * f) - s * (k - 1) - 1
                    assert base == (s - 2) * c + (k - 2) * v + (k - 2) * (k - 1) - 1
                    if k >= 2:
                        assert base >= 0
                    else:
                        assert base >= -4
                    for d in range(2, 6):
                        extra = (r - 2) * (d - 1) * (k + d - 1) - s * d + 1
                        assert extra >= 0 and (k != 1 or extra > 4)
                for d0 in range(1, 8):
                    for d1 in range(0, d0 + 1):
                        assert (d0 + 1) * (d0 - 1) >= d0 + d1 - 2
            checked += 1
    return checked


def main():
    nb = binary()
    counts = three_way()
    nc = cubic()
    print("binary thresholds and slot loads checked for b = 12..2999 (loads for b <= 60)")
    print("three-way case split for q <= n < 120:", ", ".join("%s %d" % kv for kv in sorted(counts.items())))
    print("cubic-curve inequalities checked for %d pairs (v, c)" % nc)
    print("arithmetic of the proofs replayed on the stated ranges")


if __name__ == "__main__":
    main()
