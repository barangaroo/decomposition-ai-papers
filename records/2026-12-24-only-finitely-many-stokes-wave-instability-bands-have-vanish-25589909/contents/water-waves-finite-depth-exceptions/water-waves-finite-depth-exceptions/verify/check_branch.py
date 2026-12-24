"""Independent numerical recomputation of two limits used in the proofs (mpmath, 200 digits).

Part 1 (Proposition 2, (4.4)). On the auxiliary branch of the collision curve (4.1)
with a -> +infinity, the full matrix chain sum (2.5) over all paths, with arbitrary
top coefficients except P_1 = -2/c, divided by a^(2p-1), tends to
(2 P_1)^p / prod_{0<j<p} 4 c delta_j. The branch point U is found by a root search,
not by the series used in the proof. Checked for p = 2..7 and three values of q.

Part 2 (Theorem A, (5.2)). For q = 2 and q = 3 the positive collision root x_p
satisfies 0 < x_p - (p c - 1/c)^2 / 4 < p^2 q^(-x_p / 2) for 6 <= p <= 50, and the
bounds (4.5) p^2 c^2/4 - p <= x_p <= (p-1)^2/4.

These are numerical illustrations of exact statements proved in the paper; the
assertions use margins far larger than the working precision.
Usage: python3 check_branch.py [--base | --mutate]
"""
import sys
import mpmath as mp

if not __debug__:
    raise RuntimeError("active assertions required")
mp.mp.dps = 200
MUT = "--mutate" in sys.argv


def chain_sum(p, q, a, coeffs):
    c = mp.sqrt((q - 1) / (q + 1))

    def T(j, U):
        return (q**j * U - 1) / (q**j * U + 1)

    def F(V):
        U = 1 / V
        return (1 - T(p, U) / T(0, U)) * a * a - 2 * p * c * a + p * p * c * c - p * T(p, U)

    guess = -p * c / (a * (1 - q ** (-p)))
    V = mp.findroot(F, guess, tol=mp.mpf(10) ** (-80))
    assert V < 0 and abs(V / guess - 1) < mp.mpf(1) / mp.sqrt(a)
    U = 1 / V
    x = a * a / T(0, U)
    b = p * c - a
    assert b < 0
    v0 = (mp.mpf(1), -x / a)
    vp = (mp.mpf(1), (x + p) / b)
    S = {0: v0}
    for j in range(1, p + 1):
        w0 = w1 = mp.mpf(0)
        for i in range(j):
            P, A = coeffs[j - i]
            r, s = S[i]
            # row vector (r, s) times [[A, -P], [-P, 0]]
            w0 += A * r - P * s
            w1 += -P * r
        if j == p:
            return w0 * vp[0] + w1 * vp[1], c
        n = x + j
        d = c * j - a
        Tj = T(j, U)
        off = -d * n if MUT else d * n
        den = 2 * (d * d - n * Tj)
        R = ((n * Tj / den, off / den), (off / den, n * n / den))
        S[j] = (w0 * R[0][0] + w1 * R[1][0], w0 * R[0][1] + w1 * R[1][1])


def part1(ps, qs):
    n = 0
    for q in qs:
        c = mp.sqrt((q - 1) / (q + 1))
        for p in ps:
            coeffs = {1: (-2 / c, mp.mpf(3) / 7)}
            for l in range(2, p + 1):
                coeffs[l] = (mp.mpf(2 * l + 1) / 5, mp.mpf(-(l * l)) / 3)
            delta = [p * (1 - q ** (-j)) / (1 - q ** (-p)) - j for j in range(1, p)]
            assert all(dl > 0 for dl in delta)
            target = (2 * coeffs[1][0]) ** p / mp.fprod(4 * c * dl for dl in delta)
            errs = []
            for e in (8, 12, 16):
                a = mp.mpf(10) ** e
                E, _ = chain_sum(p, q, a, coeffs)
                errs.append(abs(E / a ** (2 * p - 1) / target - 1))
            # relative error O(1/a): at least a factor 10^3 smaller per step, and small at a = 10^16
            assert errs[2] < mp.mpf(10) ** -10 and errs[1] < errs[0] / 1000 and errs[2] < errs[1] / 1000, (p, q, errs)
            n += 1
    return n


def part2(qs, prange):
    n = 0
    for q in qs:
        h = mp.log(q) / 2
        c = mp.sqrt((q - 1) / (q + 1))

        def Om(y):
            return mp.sqrt(y * mp.tanh(h * y))

        for p in prange:
            g = lambda y: Om(y) + Om(y + p) - p * c
            lo, hi = mp.mpf(0), mp.mpf(p) ** 2
            assert g(hi) > 0
            for _ in range(800):
                mid = (lo + hi) / 2
                if g(mid) > 0:
                    hi = mid
                else:
                    lo = mid
            x = (lo + hi) / 2
            xs = (p * c - 1 / c) ** 2 / 4
            gap = x - xs
            assert p * p * c * c / 4 - p <= x <= mp.mpf(p - 1) ** 2 / 4
            assert gap > 0 and gap < p * p * q ** (-x / 2), (q, p, gap)
            n += 1
    return n


if "--base" in sys.argv:
    k = part1([2], [mp.mpf(2)])
    m = part2([mp.mpf(2)], range(6, 9))
    print("base cases:", k, "branch limit and", m, "collision roots checked")
    raise SystemExit
k = part1(range(2, 8), [mp.mpf(2), mp.e ** 2, mp.mpf(11) / 3])
m = part2([mp.mpf(2), mp.mpf(3)], range(6, 51))
assert (k, m) == (18, 90)
print(k, "branch limits (p=2..7, three depths) and", m, "collision-root gaps checked")
