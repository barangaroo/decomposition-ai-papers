"""Clean-room rigorous upper bound on Psi_v2 (alpha = 853357/200000).

Psi_v2(alpha) = - sum_{h=1}^{192} c_h * S_h^2 + 2*alpha * sum_{h>=1} m_h^3 / h
  m_a   = E R^a,  R ~ rho(r) = (140/1989)(1-r)^{1/3}(24-34r+37r^2) on (0,1)
  nu_j  = sum_l (-1)^l C(j,l) m_l^2               (= E(1-RR')^j)
  M_j   = exp(lam*(nu_j-1)),  lam = 3*alpha/2
  S_h   = sum_j (-1)^j C(h,j) M_j
  c_h   = coefficients of the author's polynomial P (verified minorant, load_poly.py)

All bounds are exact rationals or integers at scale 2^W with directed rounding.
Usage: python3 -I psi_v2.py [alpha_num alpha_den] [W] [N]
"""
import sys, time
from fractions import Fraction
from math import comb

import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from load_poly import check


def fdiv(a, b):  # floor
    return a // b


def cdiv(a, b):  # ceil
    return -((-a) // b)


# ---------------- moments, exact ----------------
# u_h = B(h+1,4/3)/B(1,4/3) = prod_{i<h} (1+i)/(7/3+i) = prod (3+3i)/(7+3i)
# B(1,4/3) = 3/4.  m_h = (140/1989)*(3/4)*[24 u_h - 34 u_{h+1} + 37 u_{h+2}]

def u_exact(H):
    u = [Fraction(1)]
    for i in range(H):
        u.append(u[-1] * Fraction(3 + 3 * i, 7 + 3 * i))
    return u


def m_exact(H):
    u = u_exact(H + 2)
    k = Fraction(140, 1989) * Fraction(3, 4)
    return [k * (24 * u[h] - 34 * u[h + 1] + 37 * u[h + 2]) for h in range(H + 1)]


def f_factor(h):
    """m_h = f_h * u_h exactly, f_h rational >= 0."""
    q1 = Fraction(3 * h + 3, 3 * h + 7)
    q2 = q1 * Fraction(3 * h + 6, 3 * h + 10)
    return Fraction(105, 1989) * (24 - 34 * q1 + 37 * q2)


# ---------------- exp enclosure ----------------

def exp_lo_hi(xl, xu, W, s=12, n=None):
    """Given integers xl <= xu <= 0 meaning xl/2^W..xu/2^W, return integers (L,U) at scale 2^W with
    L/2^W <= exp(xl/2^W) <= exp(x) <= exp(xu/2^W) <= U/2^W for any x in [xl,xu]/2^W.
    Method: y = x/2^s exact at scale 2^(W+s); Taylor partial sums with Lagrange remainder sign
    (y<=0: odd n -> lower bound, even n -> upper bound); directed fixed-point rounding; then s squarings."""
    V = W + s + 64  # working scale bits
    one = 1 << V

    def series(a, lower):
        # a = |y| * 2^V exactly (integer since a = -x * 2^(V-W-s)), y=-a/2^V
        # term_k = a^k/(k! 2^{Vk}) ; sum_{k<=n} (-1)^k term_k
        # lower bound: n odd, positive terms rounded down, negative terms rounded up (in magnitude)
        # upper bound: n even, positive terms rounded up, negative terms magnitude rounded down
        tl = one  # lower bound of term magnitude
        tu = one  # upper bound
        total = one
        k = 0
        while True:
            k += 1
            tl = fdiv(tl * a, one * k)
            tu = cdiv(tu * a, one * k)
            if k % 2 == 1:
                total -= (tu if lower else tl)
            else:
                total += (tl if lower else tu)
            if tu == 0 or (tu < 4 and k > 8):
                # stop at required parity
                if (k % 2 == 1) == lower:
                    break
        return total  # at scale 2^V

    def to_W_and_square(val, lower):
        # val at scale 2^V; square s times staying at scale 2^V with directed rounding, then reduce to W
        for _ in range(s):
            if lower:
                val = fdiv(val * val, one)
            else:
                val = cdiv(val * val, one)
        sh = V - W
        return fdiv(val, 1 << sh) if lower else cdiv(val, 1 << sh)

    al = (-xl) << (V - W - s)
    au = (-xu) << (V - W - s)
    L = to_W_and_square(series(al, True), True)
    U = to_W_and_square(series(au, False), False)
    return L, U


# ---------------- correction ----------------

def correction_upper(Nc, W2=320):
    """Upper bound (Fraction) on sum_{h>=1} m_h^3/h.
    Finite part h=1..Nc-1: u_h upper via ceil recurrence at scale 2^W2, m_h <= ceil(f_h * u_h).
    Tail h>=Nc: m_h <= (315/221) u_h (since 24-34r+37r^2 <= 27 on [0,1]) and
      sum_{h>=N} u_h^3/h <= u_N^3 / (N t_N (3-3 t_N)),  t_N = (4/3)/(N+7/3)   (see NOTES.md)."""
    one = 1 << W2
    uu = one  # u_0 upper
    total = Fraction(0)
    acc = 0  # integer at scale 2^(3*W2) times lcm... do with Fractions of dyadics per term
    terms_num = 0
    S3 = 3 * W2
    # accumulate sum of ceil(m^3 * 2^S3 / h) as integer at scale 2^S3
    for h in range(1, Nc):
        uu = cdiv(uu * (3 * h), (3 * h + 4))  # u_h = u_{h-1} * (3(h-1)+3)/(3(h-1)+7) = u_{h-1}*3h/(3h+4)
        f = f_factor(h)
        mu = cdiv(uu * f.numerator, f.denominator)
        acc += cdiv(mu ** 3, h)
    # u_Nc upper
    uN = cdiv(uu * (3 * Nc), (3 * Nc + 4))
    finite = Fraction(acc, 1 << S3)
    N = Nc
    tN = Fraction(4, 3) / (N + Fraction(7, 3))
    K = 1 / (N * tN * (3 - 3 * tN))
    tail = Fraction(315, 221) ** 3 * Fraction(uN, one) ** 3 * K
    return finite, tail


def correction_lower(Nc, W2=320):
    """Lower bound on sum_{h>=1} m_h^3/h by truncation (terms >= 0)."""
    one = 1 << W2
    ul = one
    acc = 0
    for h in range(1, Nc):
        ul = fdiv(ul * (3 * h), (3 * h + 4))
        f = f_factor(h)
        ml = fdiv(ul * f.numerator, f.denominator)
        acc += fdiv(ml ** 3, h)
    return Fraction(acc, 1 << (3 * W2))


# ---------------- site ----------------

def nu_exact(J, m):
    m2 = [x * x for x in m[:J + 1]]
    out = []
    for j in range(J + 1):
        s = Fraction(0)
        for l in range(j + 1):
            t = comb(j, l) * m2[l]
            s = s + t if l % 2 == 0 else s - t
        out.append(s)
    return out


def site_lower(alpha, P, nu, W):
    """Rigorous lower bound (Fraction) on sum_h c_h S_h^2, plus diagnostics."""
    lam = Fraction(3, 2) * alpha
    D = len(P) - 1
    ML, MU = [], []
    for j in range(D + 1):
        x = lam * (nu[j] - 1)
        assert x <= 0
        xl = fdiv(x.numerator << W, x.denominator)
        xu = cdiv(x.numerator << W, x.denominator)
        L, U = exp_lo_hi(xl, xu, W)
        ML.append(L)
        MU.append(U)
    SL, SU = [], []
    for h in range(D + 1):
        lo = hi = 0
        for j in range(h + 1):
            c = comb(h, j)
            if j % 2 == 0:
                lo += c * ML[j]
                hi += c * MU[j]
            else:
                lo -= c * MU[j]
                hi -= c * ML[j]
        SL.append(lo)
        SU.append(hi)
    one2 = 1 << (2 * W)
    total = Fraction(0)
    maxwidth = 0
    for h in range(1, D + 1):
        c = P[h]
        lo, hi = SL[h], SU[h]
        maxwidth = max(maxwidth, hi - lo)
        if c >= 0:
            sq = 0 if lo <= 0 <= hi else min(lo * lo, hi * hi)
        else:
            sq = max(lo * lo, hi * hi)
        total += c * Fraction(sq, one2)
    return total, SL, SU, maxwidth


def main():
    if len(sys.argv) >= 3:
        alpha = Fraction(int(sys.argv[1]), int(sys.argv[2]))
    else:
        alpha = Fraction(853357, 200000)
    W = int(sys.argv[3]) if len(sys.argv) >= 4 else 1600
    Nc = int(sys.argv[4]) if len(sys.argv) >= 5 else 20000
    t0 = time.time()
    P, R, rep = check()
    assert rep["seed_R_equals_lean_R"] and rep["P0_is_zero"] and rep["deriv_identity_exact"]
    D = len(P) - 1
    m = m_exact(D + 2)
    assert m[0] == 1, m[0]
    # cross-check f_factor against exact m
    u = u_exact(D + 2)
    for h in range(D + 1):
        assert m[h] == f_factor(h) * u[h]
    nu = nu_exact(D, m)
    assert nu[0] == 1
    print("moments/nu done", round(time.time() - t0, 1), "s", flush=True)
    sl, SL, SU, mw = site_lower(alpha, P, nu, W)
    print("site done", round(time.time() - t0, 1), "s; max S width 2^%d * 2^-W" % mw.bit_length(), flush=True)
    fin, tail = correction_upper(Nc)
    corr_up = fin + tail
    psi_up = -sl + 2 * alpha * corr_up
    corr_lo = correction_lower(Nc)
    # site upper bound for a rigorous lower bound on Psi
    one2 = 1 << (2 * W)
    su = Fraction(0)
    for h in range(1, D + 1):
        c = P[h]
        lo, hi = SL[h], SU[h]
        if c >= 0:
            sq = max(lo * lo, hi * hi)
        else:
            sq = 0 if lo <= 0 <= hi else min(lo * lo, hi * hi)
        su += c * Fraction(sq, one2)
    psi_lo = -su + 2 * alpha * corr_lo
    print("alpha", alpha, float(alpha))
    print("site_sum_lower (sum c_h S_h^2)", float(sl))
    print("site_sum_upper", float(su))
    print("correction finite (h<%d) upper" % Nc, float(fin))
    print("correction tail upper", float(tail))
    print("correction lower", float(corr_lo))
    print("PSI_UPPER", float(psi_up))
    print("PSI_LOWER", float(psi_lo))
    print("PSI_UPPER_negative", psi_up < 0)
    # dyadic rational bound written with 2^-80 denominator rounded up, for comparison
    num80 = cdiv(psi_up.numerator << 80, psi_up.denominator)
    print("PSI_UPPER <= %d / 2^80" % num80)
    print("PSI_LOWER >= %d / 2^80" % fdiv(psi_lo.numerator << 80, psi_lo.denominator))
    print("elapsed", round(time.time() - t0, 1))
    return psi_up, psi_lo


if __name__ == "__main__":
    main()
