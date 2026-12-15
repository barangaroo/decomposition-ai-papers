#!/usr/bin/env python3
"""Clean-room interval verifier for Psi_T at alpha = 1067/250 = 4.268 (v1 certificate).

Arithmetic: Python `decimal` with directed rounding only.
  DF = ROUND_FLOOR context (used for every lower endpoint)
  DC = ROUND_CEILING context (used for every upper endpoint)
No Fraction, no float in any rigorous quantity.

Psi_T = -sum_{k=1}^T mu_k^2/k - 2 alpha E log(1 - R1 R2 R3)
mu_k  = sum_{j=0}^k (-1)^j C(k,j) M_j,  M_j = exp((3 alpha/2)(nu_j - 1)),
nu_j  = E (1 - R R')^j,  R in {1/20 (1/4), 2/5 (1/2), 17/20 (1/4)}.

Usage: python3 -I psi_decimal.py PREC TMAX
"""
import sys
import decimal
from decimal import Decimal as D, Context, ROUND_FLOOR, ROUND_CEILING, Inexact, Rounded
from math import comb

PREC = int(sys.argv[1]) if len(sys.argv) > 1 else 130
TMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 128
DF = Context(prec=PREC, rounding=ROUND_FLOOR, Emin=-10**9, Emax=10**9)
DC = Context(prec=PREC, rounding=ROUND_CEILING, Emin=-10**9, Emax=10**9)

# SAFETY: any arithmetic that falls back to the default context and is not exact raises.
# (Unary minus and binary operators on Decimal use the default context; at prec 28 they
# silently round long operands. An earlier draft of this script had exactly that bug.)
decimal.getcontext().traps[Inexact] = True
decimal.getcontext().traps[Rounded] = True

ALPHA = D("4.268")                 # = 1067/250 exactly
C3A2 = D("6.402")                  # 3*alpha/2 exactly
TWO_ALPHA = D("8.536")             # 2*alpha exactly
ZERO, ONE = D(0), D(1)

# four equally likely labels (r0..r3) = (1/20, 17/20, 2/5, 2/5), all exact decimals
R = [D("0.05"), D("0.85"), D("0.4"), D("0.4")]

# ---------- nu_j enclosures -------------------------------------------------
# a_{il} = 1 - r_i r_l is an exact short decimal in (0,1).
A = [ONE - ri * rl for ri in R for rl in R]          # exact (few digits)
assert all(ZERO < a < ONE for a in A)
nu_lo = [ONE]
nu_hi = [ONE]
plo = list(A)   # running lower bounds of a^j
phi = list(A)   # running upper bounds of a^j
for j in range(1, TMAX + 1):
    if j > 1:
        plo = [DF.multiply(p, a) for p, a in zip(plo, A)]
        phi = [DC.multiply(p, a) for p, a in zip(phi, A)]
    slo = ZERO
    shi = ZERO
    for p in plo:
        slo = DF.add(slo, p)
    for p in phi:
        shi = DC.add(shi, p)
    nu_lo.append(DF.divide(slo, D(16)))
    nu_hi.append(DC.divide(shi, D(16)))

# x_j = (3a/2)(nu_j - 1) <= 0, monotone increasing in nu_j
x_lo = [DF.multiply(C3A2, DF.subtract(nl, ONE)) for nl in nu_lo]
x_hi = [DC.multiply(C3A2, DC.subtract(nh, ONE)) for nh in nu_hi]
x_lo[0] = x_hi[0] = ZERO
assert all(xh <= ZERO for xh in x_hi)


# ---------- exp enclosure ---------------------------------------------------
def exp_pos_lo(t):
    """Lower bound of e^t, t >= 0 exact decimal: Taylor partial sum, terms rounded down."""
    s = ONE
    term = ONE
    n = 0
    eps = D(10) ** (-(PREC + 20))
    while True:
        n += 1
        term = DF.divide(DF.multiply(term, t), D(n))
        s = DF.add(s, term)
        if n > DC.add(DC.multiply(D(2), t), D(10)) and term < DF.multiply(eps, s):
            return s


def exp_pos_hi(t):
    """Upper bound of e^t, t >= 0: Taylor partial sum (terms rounded up) to N,
    plus remainder sum_{n>N} t^n/n! <= t^{N+1}/(N+1)! * (N+2)/(N+2-t)  (t < N+2)."""
    s = ONE
    term = ONE   # upper bound on t^n/n!
    n = 0
    eps = D(10) ** (-(PREC + 20))
    while True:
        n += 1
        term = DC.divide(DC.multiply(term, t), D(n))
        s = DC.add(s, term)
        if n > DC.add(DC.multiply(D(2), t), D(10)) and term < DF.multiply(eps, s):
            N = n
            nxt = DC.divide(DC.multiply(term, t), D(N + 1))      # >= t^{N+1}/(N+1)!
            assert t < N + 2
            fac = DC.divide(D(N + 2), DF.subtract(D(N + 2), t))   # >= (N+2)/(N+2-t)
            return DC.add(s, DC.multiply(nxt, fac))


M_lo, M_hi = [], []
for j in range(TMAX + 1):
    if j == 0:
        M_lo.append(ONE); M_hi.append(ONE); continue
    t_big = x_lo[j].copy_negate()      # exact negation; e^{x_lo} = 1/e^{t_big}
    t_small = x_hi[j].copy_negate()
    lo = DF.divide(ONE, exp_pos_hi(t_big))
    hi = DC.divide(ONE, exp_pos_lo(t_small))
    assert ZERO < lo <= hi <= ONE
    M_lo.append(lo); M_hi.append(hi)

# ---------- mu_k enclosures -------------------------------------------------
L, U = [None], [None]
for k in range(1, TMAX + 1):
    lo = ZERO
    hi = ZERO
    for j in range(k + 1):
        c = comb(k, j)
        if j % 2 == 0:
            lo = DF.add(lo, DF.multiply(D(c), M_lo[j]))
            hi = DC.add(hi, DC.multiply(D(c), M_hi[j]))
        else:
            lo = DF.subtract(lo, DC.multiply(D(c), M_hi[j]))
            hi = DC.subtract(hi, DF.multiply(D(c), M_lo[j]))
    L.append(lo); U.append(hi)

# ---------- E log(1 - R1R2R3) lower bound -----------------------------------
H = 600


def log1m_lo(z):
    """Lower bound of log(1-z), 0<=z<1 exact decimal:
    log(1-z) = -sum_{h<=H} z^h/h - sum_{h>H} z^h/h  and
    sum_{h>H} z^h/h <= z^{H+1}/((H+1)(1-z))."""
    s = ZERO
    p = ONE
    for h in range(1, H + 1):
        p = DC.multiply(p, z)
        s = DC.add(s, DC.divide(p, D(h)))
    p = DC.multiply(p, z)
    tail = DC.divide(p, DF.multiply(D(H + 1), ONE - z))   # 1-z exact
    return DC.add(s, tail).copy_negate()


def log1m_hi(z):
    """Upper bound: -sum_{h<=H} z^h/h with terms rounded down."""
    s = ZERO
    p = ONE
    for h in range(1, H + 1):
        p = DF.multiply(p, z)
        s = DF.add(s, DF.divide(p, D(h)))
    return s.copy_negate()


Elo = ZERO
Ehi = ZERO
for ri in R:
    for rj in R:
        for rl in R:
            z = ri * rj * rl          # exact (<= 6 significant digits)
            Elo = DF.add(Elo, log1m_lo(z))
            Ehi = DC.add(Ehi, log1m_hi(z))
Elo = DF.divide(Elo, D(64))
Ehi = DC.divide(Ehi, D(64))
# clause-replacement correction  C = -2 alpha E log(...)  in [W_lo, W_hi]
W_hi = DC.multiply(TWO_ALPHA.copy_negate(), Elo)
W_lo = DF.multiply(TWO_ALPHA.copy_negate(), Ehi)


# ---------- Psi_T -----------------------------------------------------------
def psi_bounds(T):
    # site part S = -sum mu_k^2/k, using 0 <= mu_k (mu_k = E(1-A_v)^k)
    s_lo = ZERO   # lower bound of sum mu_k^2/k
    s_hi = ZERO
    for k in range(1, T + 1):
        l = max(ZERO, L[k])
        u = U[k]
        assert u >= ZERO
        s_lo = DF.add(s_lo, DF.divide(DF.multiply(l, l), D(k)))
        s_hi = DC.add(s_hi, DC.divide(DC.multiply(u, u), D(k)))
    V_hi, V_lo = s_lo.copy_negate(), s_hi.copy_negate()
    return V_lo, V_hi, DF.add(V_lo, W_lo), DC.add(V_hi, W_hi)


def fmt(x, n=25):
    return format(x, "." + str(n) + "e")


print("PREC", PREC, "TMAX", TMAX, "H", H)
maxw = max(DC.subtract(U[k], L[k]) for k in range(1, TMAX + 1))
print("max width of mu_k enclosure:", fmt(maxw, 3))
print("min L_k:", fmt(min(L[k] for k in range(1, TMAX + 1)), 6),
      " max U_k:", fmt(max(U[k] for k in range(1, TMAX + 1)), 6))
print("M_j width max:", fmt(max(DC.subtract(M_hi[j], M_lo[j]) for j in range(TMAX + 1)), 3))
print("E log(1-R1R2R3) in [", fmt(Elo, 30), ",", fmt(Ehi, 30), "]")
print("correction -2a E log in [", fmt(W_lo, 30), ",", fmt(W_hi, 30), "]")
for T in [t for t in (64, 128, 256, 512) if t <= TMAX]:
    V_lo, V_hi, P_lo, P_hi = psi_bounds(T)
    print("T=%d" % T)
    print("  site part   in [", fmt(V_lo, 30), ",", fmt(V_hi, 30), "]")
    print("  Psi_T       in [", fmt(P_lo, 30), ",", fmt(P_hi, 30), "]")
    print("  Psi_T upper bound (exact decimal):", P_hi)
    print("  Psi_T <= -1e-5 ?", P_hi <= D("-0.00001"))
