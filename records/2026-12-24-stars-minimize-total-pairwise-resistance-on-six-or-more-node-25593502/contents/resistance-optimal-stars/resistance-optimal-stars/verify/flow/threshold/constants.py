"""Exact checks of the elementary numerical steps of Section 6 (Lemmas 17-23 and the
small-network argument). Standard library only, exact rationals throughout.

This file checks each stated rational inequality, identity or polynomial sign claim of
Section 6 that is not part of the two finite computations (Propositions 18 and 24).
It does not check the reasoning that connects them; that is on paper.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
from fractions import Fraction as F
from math import isqrt

LAM0 = F(88, 45)
checks = 0


def ok(cond, what):
    global checks
    assert cond, what
    checks += 1


def pmul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def pscale(p, c):
    return [c * a for a in p]


def peval(p, v):
    return sum(a * v ** i for i, a in enumerate(p))


def h(r):                      # lower bound for the cost q of a link with r = sqrt(w) <= 1
    return r - (1 - r * r) / 88


# --- exponents: lambda_0 = 88/45 < L_6 < 2, and the six-ring witness
ok(6 ** 88 * 7 ** 45 < 5 ** 88 * 10 ** 45, "(6/5)^88 < (10/7)^45, so lambda_0 < L_6")
ok(10 * 25 < 7 * 36, "10/7 < (6/5)^2, so L_6 < 2")
ok(F(7, 10) * F(6, 5) ** 2 > 1, "ring/star ratio (7/10)(6/5)^lambda exceeds 1 at lambda = 2")
ok(F(6 ** 3 * 35, 12) == 630 and 5 ** 4 == 625, "six-node ring and star values at lambda = 2")

# --- Lemma 17
ok(F(49, 100) ** 3 < F(43, 88) ** 2 / 2, ".49^3 < (43/88)^2/2, so r > .49")
ok(h(F(49, 100)) > F(42, 88), "h(.49) > 42/88")
# (43 + 21 z)^2 - 2*88^2 (1 - z)(.49 + .30 z)^3 has positive coefficients
t = [F(49, 100), F(3, 10)]
cube = pmul(pmul(t, t), t)
poly = padd(pmul([F(43), F(21)], [F(43), F(21)]), pscale(pmul([F(1), F(-1)], cube), -2 * 88 ** 2))
ok(all(c > 0 for c in poly), "Lemma 17 polynomial has positive coefficients")
ok(poly == [F(419567, 15625), F(4396028, 15625), F(5433561, 3125), F(1019304, 625), F(52272, 125)],
   "Lemma 17 polynomial coefficients")
# r^(45/44) >= h(r) on (0, 1]: spot values only (the proof is analytic); 45/44 = 2/lambda_0
for k in range(1, 101):
    rr = F(k, 100)
    # compare r^45 >= h(r)^44 where h(r) > 0
    if h(rr) > 0:
        ok(rr ** 45 >= h(rr) ** 44, f"r^(45/44) >= h(r) at r = {rr}")

# --- small networks (Section 6.2)
ok(F(49, 100) + F(3, 10) / 6 == F(54, 100), "r > .54 at z >= 1/6")
ok(h(F(54, 100)) > F(53, 100), "h(.54) > .53")
ok(F(88, 45) * F(43, 45) * F(24, 25) > F(7, 4), "second-derivative constant > 7/4")
ok(4 * 24 ** 45 < 25 ** 45, "2^(-2/45) > 24/25")
for k in range(0, 48):
    xx = F(k, 100)
    lhs = 1 - (1 - xx) ** 2 / (F(88, 45) * (1 - xx) + F(7, 8) * xx) - F(43, 88) - 2 * xx / 3
    ok(lhs * (F(88, 45) * (1 - xx) + F(7, 8) * xx) == xx * (13661 - 26576 * xx) / 95040,
       f"deletion difference identity at x = {xx}")
    ok(lhs >= 0, f"t >= 43/88 + 2x/3 at x = {xx}")
ok(F(13661, 26576) > F(47, 100), "the root 13661/26576 lies above .47")
for n in (3, 4, 5, 6):
    d = n - 1
    ok(F(43 * (2 * n - 3), 88) + F(2, 3) > d, f"m = 2n-3 impossible at n = {n}")
ok(53 ** 45 > 8 * 50 ** 45, "(53/50)^45 > 8, so y_e > 1/10")
for n, m, c, C in [(5, 6, 253, 250), (6, 7, 635, 630), (6, 8, 639, 630)]:
    ok(c ** 45 * n ** 2 > C ** 45 * m ** 2, f"c^45 n^2 > C^45 m^2 at (n,m) = ({n},{m})")
for n, C in [(4, 80), (5, 250), (6, 630)]:
    ok(F(n ** 3 * (n * n - 1), 12) == C, f"C_n = n^3(n^2-1)/12 at n = {n}")

# --- rings (Lemma 20): 1 + a + a^2 - p (7/3 - 7 rho^2) with a = 5(1 - rho)/6, p = 135/133
p = F(135, 133)
ok(p == 3 / (1 + LAM0), "p = 3/(1 + lambda_0)")
a = [F(5, 6), F(-5, 6)]
quad = padd(padd([F(1)], a), pmul(a, a))
quad = padd(quad, [-p * F(7, 3), F(0), 7 * p])
c0, c1, c2 = quad
ok(c2 > 0 and c1 * c1 - 4 * c2 * c0 == F(-145, 4332), "ring quadratic: discriminant -145/4332")
ok(all(F(m * (11 - m), 12) <= F(7, 3) for m in range(7, 11)), "m(1 - A) <= 7/3 for 7 <= m <= 10")

# --- Lemma 22 (terminal columns)
a7, b7 = F(23, 25), F(43, 50)
for zz in (F(1, 7), F(1, 8)):
    P = 2 * a7 * (1 - 2 * zz) - ((1 - zz) ** 2 + 2 * b7 * (1 - zz)) + zz * zz
    ok(P == -1 + 2 * (a7 - 1) * (1 - 2 * zz) - 2 * (b7 - 1) * (1 - zz), "two forms of P")
ok(-4 * a7 + 2 + 2 * b7 > 0, "P increases with z for n = 7, 8")
ok(F(49, 100) + F(3, 10) / 8 > F(527, 1000), "r > .527 for z >= 1/8")
zz = F(1, 8)
P = -1 + 2 * (a7 - 1) * (1 - 2 * zz) - 2 * (b7 - 1) * (1 - zz)
for y in (F(0), F(1, 3)):
    ok(b7 / 88 - (1 - y) * a7 ** 2 - y * zz ** 2 < 0, "terminal bound concave in r")
    for rr in (F(527, 1000), F(1)):
        val = b7 * h(rr) - (1 - y) * a7 ** 2 * rr * rr + y * P + y * zz * zz * (1 - rr * rr)
        ok(val > F(15, 10000), f"terminal value > .0015 at y = {y}, r = {rr}")
ok(h(F(49, 100)) - F(3, 4) * F(49, 100) ** 2 - F(1, 4) > 0 and h(F(1)) - F(3, 4) - F(1, 4) == 0,
   "degree >= 4 quadratic positive at .49, zero at 1")

# --- Lemma 23 (degree three)
for k in range(0, 101):
    rr = F(k, 100)
    ok(h(rr) - 2 * rr * rr / 3 - F(1, 3) == (1 - rr) * (173 * rr - 91) / 264, f"f identity at r = {rr}")
u0, x0 = F(49, 100) ** 2, F(37, 100)
f049 = (1 - F(49, 100)) * (173 * F(49, 100) - 91) / 264
ok(f049 + (u0 - x0) ** 2 / (3 * x0) > F(3, 1000), "g(.49^2) > .003 at x = .37, z = 0")
ok(F(91, 173) ** 2 < x0, "w < .37 when r < 91/173")
# 2 - 2 s + (2 s^2 - 1/81)/1.11 - 349/264 at its minimum s = 1.11/2
s = F(111, 200)
ok(2 - 2 * s + (2 * s * s - F(1, 81)) / F(111, 100) - F(349, 264) > F(1, 10), "g' > 1/10")
ok(2 * F(49, 100) ** 2 - F(1, 81) > 0, "2w - z^2 > 0")
# min over w >= 0 of w^2/(1+w) - w/2 equals sqrt(2) - 3/2 at w = sqrt(2) - 1; sqrt(2) - 3/2 > -.09
ok(F(141, 100) - F(3, 2) == F(-9, 100) and F(141, 100) ** 2 < 2, "sqrt(2) - 3/2 > -.09")
for k in range(0, 101):     # spot values of w(w - z)/(1 + w) >= w/2 - .09 - z/2 (proof analytic)
    ww = F(k, 100)
    for zz in (F(0), F(1, 9), F(1, 20)):
        ok(ww * (ww - zz) / (1 + ww) >= ww / 2 - F(9, 100) - zz / 2, "donated-edge bound")
table = [(1, F(4, 100), F(52, 100), 66000000, (29318700, -7097580, 577243)),
         (2, F(8, 100), F(104, 100), 33000000, (29081100, -5233740, 418579)),
         (3, F(10, 100), F(163, 100), 22000000, (30640900, -1649060, 66601))]
for m, delta, gamma, mult, (A2, A1, A0) in table:
    ok(delta <= F(1, 10), "delta <= 1/10")
    ok(gamma ** 2 <= 4 * m * (F(m, 9) - delta - delta ** 2), f"AM-GM constant, m = {m}")
    tt = [F(49, 100), F(3, 10)]
    uu = pmul(tt, tt)
    f_t = padd(padd(tt, pscale(padd([F(-1)], uu), F(1, 88))), pscale(padd([F(1)], pscale(uu, 2)), F(-1, 3)))
    val = padd(pscale(padd(f_t, pscale(uu, F(-2, 3))), m),
               pscale(padd(padd([F(2)], pscale(uu, -m)), padd([F(0), F(-2)],
                      pscale([F(9, 50), F(1)], -(3 - m)))), delta))
    val = padd(val, pscale(padd(uu, [F(0), F(0), F(1)]), gamma))
    ok(pscale(val, mult) == [F(A0), F(A1), F(A2)], f"table polynomial, m = {m}")
    ok(A2 > 0 and A1 * A1 < 4 * A2 * A0, f"table polynomial positive, m = {m}")
for zz in (F(0), F(1, 9)):
    uz = (F(49, 100) + F(3, 10) * zz) ** 2
    ok(3 * uz + zz * zz <= 1, "3u + z^2 <= 1")

print("section 6 constants:", checks, "exact checks")
