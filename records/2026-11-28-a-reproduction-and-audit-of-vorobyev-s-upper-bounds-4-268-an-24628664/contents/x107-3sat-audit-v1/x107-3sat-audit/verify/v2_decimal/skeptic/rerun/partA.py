"""Part A: own degree-(2d+2) polynomial minorant P of -log(1-x), with
P(0)=0, P' = 2R - (1-x)R^2 (so P <= -log(1-x) on [0,1) for ANY polynomial R),
R chosen by (non-rigorous) high-precision optimisation, then the v2
functional Psi(P) = -sum_h c_h s_h^2 + 2 alpha C bounded rigorously with
decimal interval arithmetic.

usage: python3.12 -I partA.py [alpha_num alpha_den] [d] [P] [H]
"""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from decimal import Decimal, getcontext, localcontext
import ivl


def choose_R(w, d, prec=520):
    """w[h] (Decimal, h=0..2d+2) ~ s_h^2.  Maximise
    L(R) = l(2R - (1-x)R^2),  l(x^n) = w_{n+1}/(n+1),
    i.e. R = G^{-1} b with b_i = l(x^i), G_ij = b_{i+j} - b_{i+j+1}."""
    getcontext().prec = prec
    nb = 2 * d + 2
    b = [w[n + 1] / Decimal(n + 1) for n in range(nb)]
    n = d + 1
    G = [[b[i + j] - b[i + j + 1] for j in range(n)] for i in range(n)]
    # Cholesky
    Lm = [[Decimal(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = G[i][j] - sum(Lm[i][t] * Lm[j][t] for t in range(j))
            if i == j:
                assert s > 0, ("G not positive definite at", i)
                Lm[i][i] = s.sqrt()
            else:
                Lm[i][j] = s / Lm[j][j]
    y = [Decimal(0)] * n
    for i in range(n):
        y[i] = (b[i] - sum(Lm[i][t] * y[t] for t in range(i))) / Lm[i][i]
    r = [Decimal(0)] * n
    for i in reversed(range(n)):
        r[i] = (y[i] - sum(Lm[t][i] * r[t] for t in range(i + 1, n))) / Lm[i][i]
    opt = sum(bi * ri for bi, ri in zip(b, r))
    return r, opt


def poly_from_R(Rq):
    """Exact Fractions c_0..c_{2d+2} of P with P(0)=0, P' = 2R - (1-x)R^2."""
    d = len(Rq) - 1
    R2 = [Fraction(0)] * (2 * d + 1)
    for i, ri in enumerate(Rq):
        for j, rj in enumerate(Rq):
            R2[i + j] += ri * rj
    dP = [Fraction(0)] * (2 * d + 2)
    for i, ri in enumerate(Rq):
        dP[i] += 2 * ri
    for i, v in enumerate(R2):
        dP[i] -= v          # -R^2
        dP[i + 1] += v      # + x R^2
    c = [Fraction(0)] + [dP[j] / (j + 1) for j in range(len(dP))]
    return c


def main():
    args = sys.argv[1:]
    alpha = Fraction(int(args[0]), int(args[1])) if len(args) >= 2 else ivl.ALPHA_V2
    d = int(args[2]) if len(args) >= 3 else 95
    P = int(args[3]) if len(args) >= 4 else 600
    H = int(args[4]) if len(args) >= 5 else 20000
    T = 2 * d + 2
    S = 10 ** P
    t0 = time.time()
    slo, shi, (rlo, rhi), (elo, ehi) = ivl.side_moments(alpha, P, T)
    wlo, whi = ivl.squares(slo, shi, P)
    t1 = time.time()
    width_s = max(shi[h] - slo[h] for h in range(T + 1))
    Clo, Chi, tail = ivl.correction(H)
    t2 = time.time()
    cprec = max(520, P)
    getcontext().prec = cprec
    wmid = [(Decimal(wlo[h]) + Decimal(whi[h])) / 2 / Decimal(S) for h in range(T + 1)]
    r, opt = choose_R(wmid, d, cprec)
    # round R to 100 significant digits, then exact Fractions
    with localcontext() as ctx:
        ctx.prec = 100 if d <= 95 else cprec   # any rounding keeps rigour; high degree needs more digits for quality
        Rq = [Fraction(+ri) for ri in r]
    c = poly_from_R(Rq)
    assert c[0] == 0 and len(c) == T + 1
    # exact verification of the defining identity at a few rational points
    # P'(x) via c, vs 2R - (1-x)R^2
    for xq in (Fraction(1, 3), Fraction(7, 10), Fraction(99, 100)):
        dPx = sum(h * c[h] * xq ** (h - 1) for h in range(1, T + 1))
        Rx = sum(ri * xq ** i for i, ri in enumerate(Rq))
        assert dPx == 2 * Rx - (1 - xq) * Rx * Rx
    # rigorous enclosure of sum_h c_h s_h^2
    Llo = Fraction(0)
    Lhi = Fraction(0)
    for h in range(1, T + 1):
        if c[h] >= 0:
            Llo += c[h] * Fraction(wlo[h], S)
            Lhi += c[h] * Fraction(whi[h], S)
        else:
            Llo += c[h] * Fraction(whi[h], S)
            Lhi += c[h] * Fraction(wlo[h], S)
    Psi_hi = -Llo + 2 * alpha * Chi
    Psi_lo = -Lhi + 2 * alpha * Clo
    # Taylor truncation with same moments, T = 2d+2 (for comparison)
    TayLo = sum(Fraction(wlo[h], S * h) for h in range(1, T + 1))
    TayHi = sum(Fraction(whi[h], S * h) for h in range(1, T + 1))
    maxc = max(abs(x) for x in c)
    sumabs = sum(abs(c[h]) * Fraction(whi[h] - wlo[h], S) for h in range(1, T + 1))
    out = {
        "alpha": str(alpha), "deg_R": d, "deg_P": T, "P_digits": P, "H": H,
        "time_s_side_moments": round(t1 - t0, 1), "time_s_correction": round(t2 - t1, 1),
        "max_width_s_h_ulps": width_s,
        "max_width_s_h_log10": len(str(width_s)) - 1 - P,
        "max_abs_c_h_log10": len(str(int(maxc))) - 1 if maxc >= 1 else None,
        "contribution_of_widths_to_L": "%.3e" % float(sumabs),
        "C_lo": "%.40e" % float(0) if False else str(Decimal(Clo.numerator) / Decimal(Clo.denominator)),
        "C_hi": str(Decimal(Chi.numerator) / Decimal(Chi.denominator)),
        "C_tail_bound": "%.3e" % float(tail),
        "L_lo": str(Decimal(Llo.numerator) / Decimal(Llo.denominator)),
        "L_hi": str(Decimal(Lhi.numerator) / Decimal(Lhi.denominator)),
        "L_opt_estimate": str(+opt),
        "Psi_poly_lo": "%.15e" % float(Psi_lo),
        "Psi_poly_hi": "%.15e" % float(Psi_hi),
        "Psi_poly_hi_exact_upper_rational_numerator_digits": len(str(Psi_hi.numerator)),
        "Psi_poly_hi_lt_zero": Psi_hi < 0,
        "Psi_Taylor_T_lo": "%.15e" % float(-TayHi + 2 * alpha * Clo),
        "Psi_Taylor_T_hi": "%.15e" % float(-TayLo + 2 * alpha * Chi),
        "s_1_to_5": ["%.20f" % (slo[h] / S) for h in range(1, 6)],
        "s_T": "%.6e" % (slo[T] / S),
    }
    # rigorous dyadic upper bound for Psi (for comparing with author's -711954580248631/2^80)
    import math
    up80 = math.ceil(Psi_hi * 2 ** 80)
    out["Psi_poly_hi_ceil_times_2^80"] = up80
    out["Psi_poly_hi_le_ceil_over_2^80"] = Fraction(up80, 2 ** 80) >= Psi_hi
    tag = "%s_%s_d%d" % (alpha.numerator, alpha.denominator, d)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "partA_%s.json" % tag), "w") as f:
        json.dump(out, f, indent=1)
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "partA_poly_%s.txt" % tag), "w") as f:
        f.write("# R coefficients (exact decimals), R(x)=sum R_i x^i; P(0)=0, P'=2R-(1-x)R^2\n")
        for i, ri in enumerate(Rq):
            f.write("R %d %s\n" % (i, str(Decimal(ri.numerator) / Decimal(ri.denominator))))
    for kk, v in out.items():
        print(kk, ":", v)


if __name__ == "__main__":
    main()
