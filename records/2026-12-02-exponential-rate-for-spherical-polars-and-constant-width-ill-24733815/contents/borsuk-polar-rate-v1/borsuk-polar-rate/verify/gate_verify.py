#!/usr/bin/env python3
"""Clean-room exact verifier for the scalar inequalities behind the
spherical-polar rate draft (Theorems 1 and 2).

Written by the gate referee from the statements in the TeX draft only; the
original check_*/replay_* scripts were run but not read.

All decisive comparisons use fractions.Fraction (exact rationals). Square
roots are never evaluated: inequalities with one square root are decided by
sign tests and exact squaring.

Methods deliberately differ from the draft's description:
  * Theorem 2: adaptive latitude intervals (not fixed 1/2000 steps), a
    monotone (not convexity) bound for q(p^2/m-1+h(p)^2), the pairing maximum
    derived from the angle form cos/sin, and adaptive boxes in d = |z|
    (no quadratic-vertex formula).
  * Theorem 1: direct exact checks of the listed inequalities.
"""
from fractions import Fraction as Fr
import sys

ok_all = True


def check(cond, msg):
    global ok_all
    if not cond:
        ok_all = False
        print("FAIL:", msg)
    return cond


def sqrt_lt(P, m):
    """exact test sqrt(P) < m for rationals, P >= 0."""
    if m <= 0:
        return False
    return P < m * m


def sum_sqrt_lt(P, Q, m):
    """exact test sqrt(P) + sqrt(Q) < m, with P, Q >= 0 rationals."""
    if m <= 0:
        return False
    if not (Q < m * m):
        return False
    # sqrt(P) < m - sqrt(Q)  <=>  P < m^2 - 2 m sqrt(Q) + Q
    #                        <=>  2 m sqrt(Q) < m^2 + Q - P
    rhs = m * m + Q - P
    if rhs <= 0:
        return False
    return 4 * m * m * Q < rhs * rhs


def a_plus_b_sqrt_le(a, b, G, X):
    """exact test a + b*sqrt(G) <= X with b >= 0, G >= 0."""
    rhs = X - a
    if rhs < 0:
        return False
    return b * b * G <= rhs * rhs


# ---------------------------------------------------------------- Theorem 2
mstar = Fr(49999999, 10**8)
t9 = 1 + Fr(1, 10**9)
check(mstar < 1 - t9 * t9 / 2, "m_* below 1-(1+1e-9)^2/2")
p0 = Fr(707, 1000)
check(p0 * p0 <= mstar, "sqrt(m_*) >= .707 so latitude range is covered")
k = Fr(913, 1000)
c205 = Fr(205, 1000)


def h(p):
    hk = (1 - k) / c205
    if p <= k:
        return (1 - p) / c205
    return hk + (c205 - hk) * (p - k) / (1 - k)


# h nonnegative and decreasing (piecewise affine: check knots)
check(h(p0) >= h(k) >= h(Fr(1)) >= 0, "h decreasing and nonnegative")
# acuteness of lifted cone: bilinear kernel on rectangles, check corners
pts = [p0, k, Fr(1)]
kmin = min(a * b + h(a) * h(b) - 1 for a in pts for b in pts)
check(kmin >= 0, "lifted kernel p p' + h h' - 1 >= 0 at corners")
print("Thm2 acuteness: min corner kernel =", kmin, "=", float(kmin))

q2 = Fr(356, 1000)
X = Fr(138819, 100000)
D = Fr(1, 2)


def pair_ok(r, tau, m=mstar):
    """Certify: a maximizer of latitude <= r on theta and an opposite
    maximizer cannot both have support > sqrt(tau)."""
    a = r * r / m - 1
    b = 1 / m - 1
    if a <= tau or b <= tau:
        return True
    if not (0 < tau <= 1):
        return False
    V2 = (a - tau) / (1 + a)
    W2 = (b - tau) / (1 + b)
    if V2 > W2:
        return False
    g = (1 - tau) / (1 + tau)
    R2 = g * g * (1 - V2) + V2       # unconstrained max^2 at v = V
    if V2 <= W2 * R2:                # optimal w* = V/R is <= W
        return sqrt_lt(R2, m)
    P = g * g * (1 - V2) * (1 - W2)
    Q = V2 * W2
    return sum_sqrt_lt(P, Q, m)


def find_tau(r):
    """bisection over dyadic rationals for a small certified tau."""
    lo, hi = Fr(0), Fr(1)
    if not pair_ok(r, hi):
        return None
    for _ in range(40):
        mid = (lo + hi) / 2
        if pair_ok(r, mid):
            hi = mid
        else:
            lo = mid
    return hi


def box_ok(l, r, d0, d1, tau):
    # branch tau: (1-d^2)(1+tau) <= (1-d0^2)(1+tau)
    if (1 - d0 * d0) * (1 + tau) <= X:
        return True
    # branch U: (1-d^2)(1+U^2) = 1-d^2 + (sqrt(q(A+h^2)) + d h(p))^2
    #   <= 1 - d0^2 + (sqrt(G) + d1 h(l))^2,  G = q (r^2/m - 1 + h(l)^2)
    hl = h(l)
    G = q2 * (r * r / mstar - 1 + hl * hl)
    a = 1 - d0 * d0 + G + d1 * d1 * hl * hl
    return a_plus_b_sqrt_le(a, 2 * d1 * hl, G, X)


def d_cover(l, r, tau, d0, d1, depth=0):
    """returns number of d-boxes or None."""
    if box_ok(l, r, d0, d1, tau):
        return 1
    if depth > 30:
        return None
    mid = (d0 + d1) / 2
    n1 = d_cover(l, r, tau, d0, mid, depth + 1)
    if n1 is None:
        return None
    n2 = d_cover(l, r, tau, mid, d1, depth + 1)
    if n2 is None:
        return None
    return n1 + n2


def p_cover(l, r, depth=0, stats=None):
    tau = find_tau(r)
    if tau is not None:
        nb = d_cover(l, r, tau, Fr(0), D, 0)
        if nb is not None and nb <= 64:
            stats["intervals"] += 1
            stats["boxes"] += nb
            stats["maxtau"] = max(stats["maxtau"], tau)
            return True
    if depth > 24:
        print("cannot certify latitude interval", float(l), float(r))
        return False
    mid = (l + r) / 2
    return p_cover(l, mid, depth + 1, stats) and p_cover(mid, r, depth + 1, stats)


stats = {"intervals": 0, "boxes": 0, "maxtau": Fr(0)}
okp = p_cover(p0, Fr(1), 0, stats)
check(okp, "inequality (6) on all of [.707,1] x [0,1/2]")
print("Thm2 inequality (6): latitude intervals =", stats["intervals"],
      " d-boxes =", stats["boxes"], " pass =", okp)

fourq = 4 * q2 * (1 - q2)
check(q2 < Fr(1, 2), "q < 1/2")
check(Fr(9, 16) < fourq, "(3/4)^2 < 4q(1-q): discarded strip is smaller")
C4 = X * X / fourq
print("Thm2 C_*^4 =", C4)
check(C4 == Fr(19270714761, 9170560000), "C_*^4 matches draft")
lo, hi = Fr(1203997240, 10**9), Fr(1203997241, 10**9)
check(lo**4 < C4 < hi**4, "1.203997240 < C_* < 1.203997241")
check(C4 < Fr(1204, 1000)**4, "C_* < 1.204")
check(C4 < Fr(1203997241, 10**9)**4, "C_* < 1.203997241")

# ---------------------------------------------------------------- Theorem 1
t8 = 1 + Fr(1, 10**8)
m = 1 - t8 * t8 / 2
M = 1 / m - 1
a = Fr(531, 1000)
tau = Fr(4027, 10000)
q = Fr(3596, 10000)
sa, s1 = Fr(527, 1000), Fr(2376, 10000)


def s(A):
    return sa + (s1 - sa) * (A - a) / (1 - a)


check(tau < a, "tau < a")
cc = (1 - tau) ** 2 / (1 + tau)
check(cc < 1 + tau, "mixed fraction increasing in A")
check((cc + a - tau) / (1 + a) < m * m, "mixed fraction at A=a below m^2")
for A in (a, M):
    for B in (a, M):
        sab = s(A) * s(B)
        check(sab < 1, "s s' < 1")
        check((1 - sab) ** 2 < m * m * (1 + A) * (1 + B),
              "corner positivity at %s,%s" % (float(A), float(B)))
for A in (a, M):
    check(0 < s(A) < 1, "0<s<1")
    check(q * A + (q + tau) * s(A) ** 2 < tau, "(2) at endpoint %s" % float(A))
fq1 = 4 * q * (1 - q)
check(Fr(9, 16) < fq1, "(3/4)^2 < 4q(1-q) thm1")
C14 = (1 + tau) ** 2 / fq1
print("Thm1 C^4 =", C14)
check(C14 == Fr(196756729, 92115136), "C^4 matches draft")
check(Fr(1208925808, 10**9)**4 < C14 < Fr(1208925809, 10**9)**4,
      "1.208925808 < C < 1.208925809")

# ---------------------------------------------- comparison with 1.22304666
check(Fr(19270714761, 9170560000) < Fr(122304666, 10**8)**4,
      "C_* < 1.22304666 (October polar rate)")
check(Fr(1166374, 10**6)**4 < C4, "1.166374 (unverified Borsuk claim) < C_*")

print("ALL EXACT CHECKS PASS" if ok_all else "SOME CHECK FAILED")
sys.exit(0 if ok_all else 1)
