"""Skeptic's independent re-check of V4 (v2 functional), written without reusing ivl.py.

Arithmetic: Python decimal floating point with explicit directed-rounding contexts
(ROUND_FLOOR for lower ends, ROUND_CEILING for upper ends).  exp() is taken from the
decimal module, which documents exp as correctly rounded (ROUND_HALF_EVEN) at the context
precision; the true value therefore lies within 0.5 ulp of the result, and we widen to
[next_minus(result), next_plus(result)].  Everything else is directed-rounded add/sub/mul/div.

Moments: Lean closed form (Quadratic.lean l.100) m_h = u(1,10/3,h) (81h^2+299h+442)/442,
u(1,10/3,h) = prod_{i<h} (1+i)/(1+10/3+i), evaluated by the ratio recurrence
m_{h+1}/m_h = 3(h+1) q(h+1) / ((3h+13) q(h)), q(h) = 81h^2+299h+442  (all integers).
Cross-checked exactly against the Beta form (140/1989)(24B_h-34B_{h+1}+37B_{h+2}) for h<=40.

usage: python3.12 -I indep.py MODE ...
  MODE taylor Tmax prec           -> Taylor Psi_T for all T<=Tmax, first rigorous negative T
  MODE poly <Rfile|seed.json> prec -> Psi(P) for P from R (V4 txt format or author seed json)
  MODE corr H                      -> correction C, own tail bound, tail estimates
"""
import sys, json, math, time
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN
from fractions import Fraction
try:
    sys.set_int_max_str_digits(0)
except AttributeError:
    pass

ALPHA = Fraction(853357, 200000)


def ctxs(p):
    return (Context(prec=p, rounding=ROUND_FLOOR, Emax=999999, Emin=-999999),
            Context(prec=p, rounding=ROUND_CEILING, Emax=999999, Emin=-999999),
            Context(prec=p, rounding=ROUND_HALF_EVEN, Emax=999999, Emin=-999999))


def frac_to_ivl(q, L, U):
    n, d = Decimal(q.numerator), Decimal(q.denominator)
    return L.divide(n, d), U.divide(n, d)


def moments(N, p):
    L, U, _ = ctxs(p)
    lo = [Decimal(1)]; hi = [Decimal(1)]
    q = lambda h: 81 * h * h + 299 * h + 442
    for h in range(N):
        num = Decimal(3 * (h + 1) * q(h + 1)); den = Decimal((3 * h + 13) * q(h))
        lo.append(L.divide(L.multiply(lo[-1], num), den))
        hi.append(U.divide(U.multiply(hi[-1], num), den))
    return lo, hi


def moment_exact_beta(h):
    B = [Fraction(3, 4)]
    for i in range(h + 2):
        B.append(B[-1] * Fraction(3 * i + 3, 3 * i + 7))
    return Fraction(140, 1989) * (24 * B[h] - 34 * B[h + 1] + 37 * B[h + 2])


def moment_exact_lean(h):
    u = Fraction(1)
    for i in range(h):
        u *= Fraction(1 + i) / (1 + Fraction(10, 3) + i)
    return u * (81 * h * h + 299 * h + 442) / 442


def fwd_diff(lo, hi, K, L, U):
    """y_k = sum_l (-1)^l C(k,l) x_l, k=0..K, by repeated differences, outward rounded."""
    a, b = list(lo[:K + 1]), list(hi[:K + 1])
    ylo, yhi = [a[0]], [b[0]]
    for k in range(1, K + 1):
        a, b = ([L.subtract(a[i], b[i + 1]) for i in range(len(a) - 1)],
                [U.subtract(b[i], a[i + 1]) for i in range(len(b) - 1)])
        ylo.append(a[0]); yhi.append(b[0])
    return ylo, yhi


def side(T, p):
    L, U, N = ctxs(p)
    mlo, mhi = moments(T, p)
    qlo = [L.multiply(x, x) for x in mlo]; qhi = [U.multiply(x, x) for x in mhi]
    rlo, rhi = fwd_diff(qlo, qhi, T, L, U)
    one = Decimal(1)
    rlo = [max(x, Decimal(0)) for x in rlo]; rhi = [min(x, one) for x in rhi]
    a = Fraction(3, 2) * ALPHA
    alo, ahi = frac_to_ivl(a, L, U)
    elo, ehi = [], []
    for j in range(T + 1):
        # exponent x = a (rho_j - 1) <= 0 ; x_lo uses rho_lo, x_hi uses rho_hi
        xlo = L.multiply(ahi, L.subtract(rlo[j], one))   # (rho-1)<=0 so times a_hi is lower
        xhi = U.multiply(alo, U.subtract(rhi[j], one))
        if xhi > 0:
            xhi = Decimal(0)
        e2 = N.exp(xhi)                      # correctly rounded: true in [next_minus, next_plus]
        E2lo = N.next_minus(e2)
        # exp(xlo) = exp(xhi) exp(-(xhi-xlo)) >= exp(xhi) (1 - (xhi-xlo))
        dlt = U.subtract(xhi, xlo)
        elo.append(max(L.multiply(E2lo, L.subtract(one, dlt)), Decimal(0)))
        ehi.append(min(N.next_plus(e2), one))
    slo, shi = fwd_diff(elo, ehi, T, L, U)
    slo = [max(x, Decimal(0)) for x in slo]; shi = [min(x, one) for x in shi]
    return slo, shi


def correction(H, p=60):
    L, U, _ = ctxs(p)
    mlo, mhi = moments(H, p)
    slo = Decimal(0); shi = Decimal(0)
    part = {}
    for h in range(1, H + 1):
        slo = L.add(slo, L.divide(L.multiply(L.multiply(mlo[h], mlo[h]), mlo[h]), Decimal(h)))
        shi = U.add(shi, U.divide(U.multiply(U.multiply(mhi[h], mhi[h]), mhi[h]), Decimal(h)))
        if h in (512, 1000, 2000, 5000, 10000, H):
            part[h] = (Fraction(slo), Fraction(shi))
    # own tail bound for h > H:
    #  m_h = u(1,10/3,h) q(h)/442 and m_{h+1}/m_h = 3(h+1)q(h+1)/((3h+10)q(h)).
    #  For h >= H the ratio is <= ((h+1)/(h+2))^{4/3}?  We do NOT rely on that; instead
    #  bound directly: m_h <= m_H * prod_{i=H}^{h-1} rho_i with rho_i the exact ratio, and
    #  check numerically-exactly that rho_i <= (i/(i+1))^{4/3} * (1 + 3/i^2)?  Too fiddly;
    #  use the clean bound  m_h <= (27*140/1989) B_h,  B_h = B(h+1,4/3) <= Gamma(4/3) h^{-4/3}
    #  (Wendel: Gamma(x+1)/Gamma(x+1+s) <= x^{-s}... for s in (0,1) only), so we use instead
    #  B_h = (1/h^{4/3}) * c_h with c_h decreasing to Gamma(4/3): verify B_H * H^{4/3} upper
    #  and the monotonicity argument of derivation.txt (re-derived in SKEPTIC.md).
    K = Fraction(27 * 140, 1989)
    # B_H upper by exact recurrence in Fraction is too large; use decimal upper.
    B = Decimal(3) / Decimal(4)
    Bh = Decimal(3) / Decimal(4)
    for i in range(H):
        Bh = U.divide(U.multiply(Bh, Decimal(3 * i + 3)), Decimal(3 * i + 7))
    BH = Fraction(Bh)
    tail = K ** 3 * BH ** 3 * (H + Fraction(7, 3)) ** 4 / (4 * Fraction(H) ** 4)
    return part, tail


def poly_from_R(R):
    d = len(R) - 1
    R2 = [Fraction(0)] * (2 * d + 1)
    for i in range(d + 1):
        if R[i] == 0:
            continue
        for j in range(d + 1):
            R2[i + j] += R[i] * R[j]
    Q = [Fraction(0)] * (2 * d + 2)        # Q = 2R - R^2 + x R^2
    for i in range(d + 1):
        Q[i] += 2 * R[i]
    for i in range(2 * d + 1):
        Q[i] -= R2[i]; Q[i + 1] += R2[i]
    c = [Fraction(0)] + [Q[n] / (n + 1) for n in range(len(Q))]
    # full identity check: derivative of c equals Q coefficientwise (trivial) and
    # (1/(1-x)) - Q = (1-(1-x)R)^2/(1-x)  <=>  1 - (1-x)Q == (1-(1-x)R)^2  as polynomials
    def mul(A, Bp):
        out = [Fraction(0)] * (len(A) + len(Bp) - 1)
        for i, x in enumerate(A):
            if x:
                for j, y in enumerate(Bp):
                    out[i + j] += x * y
        return out
    omx = [Fraction(1), Fraction(-1)]
    lhs = mul(omx, Q); lhs = [-x for x in lhs]; lhs[0] += 1
    t = mul(omx, R); t = [-x for x in t]; t[0] += 1
    rhs = mul(t, t)
    n = max(len(lhs), len(rhs))
    lhs += [Fraction(0)] * (n - len(lhs)); rhs += [Fraction(0)] * (n - len(rhs))
    assert lhs == rhs, "identity 1-(1-x)P' = (1-(1-x)R)^2 fails"
    return c


def load_R(path):
    if path.endswith(".json"):
        d = json.load(open(path)); sc = int(d["scale"])
        return [Fraction(int(x), sc) for x in d["coefficients"]]
    R = []
    for line in open(path):
        if line.startswith("R "):
            _, i, v = line.split()
            assert int(i) == len(R)
            R.append(Fraction(Decimal(v)))
    return R


def main():
    mode = sys.argv[1]
    t0 = time.time()
    for h in range(41):
        assert moment_exact_beta(h) == moment_exact_lean(h)
    if mode == "corr":
        H = int(sys.argv[2])
        part, tail = correction(H)
        out = {"H": H, "own_tail_bound_after_H": "%.4e" % float(tail)}
        for h, (a, b) in part.items():
            out["partial_%d" % h] = ["%.22e" % float(a), str(Decimal(b.numerator) / Decimal(b.denominator))[:40]]
        a, b = part[H]
        out["C_lo"] = str(Context(prec=30, rounding=ROUND_FLOOR).divide(Decimal(a.numerator), Decimal(a.denominator)))
        out["C_hi"] = str(Context(prec=30, rounding=ROUND_CEILING).divide(Decimal((b + tail).numerator), Decimal((b + tail).denominator)))
        out["2alphaC_hi"] = str(Context(prec=30, rounding=ROUND_CEILING).divide(Decimal((2 * ALPHA * (b + tail)).numerator), Decimal((2 * ALPHA * (b + tail)).denominator)))
        p512 = part[512][0]
        out["sum_{513..H} (lo, labelled as lower bound of tail after 512)"] = "%.6e" % float(a - part[512][1])
        out["2alpha * sum_{1..512} hi"] = str(Decimal((2 * ALPHA * part[512][1]).numerator) / Decimal((2 * ALPHA * part[512][1]).denominator))[:40]
        print(json.dumps(out, indent=1))
        return
    if mode == "taylor":
        T = int(sys.argv[2]); p = int(sys.argv[3])
        slo, shi = side(T, p)
        part, tail = correction(20000)
        Clo, Chi = part[20000][0], part[20000][1] + tail
        Lc, Uc, _ = ctxs(p)
        acc_lo = Decimal(0); acc_hi = Decimal(0)
        first = None; rows = {}
        A_hi = 2 * ALPHA * Chi; A_lo = 2 * ALPHA * Clo
        for k in range(1, T + 1):
            acc_lo = Lc.add(acc_lo, Lc.divide(Lc.multiply(slo[k], slo[k]), Decimal(k)))
            acc_hi = Uc.add(acc_hi, Uc.divide(Uc.multiply(shi[k], shi[k]), Decimal(k)))
            hi = -Fraction(acc_lo) + A_hi; lo = -Fraction(acc_hi) + A_lo
            if first is None and hi < 0:
                first = k
            if k in (192, 512, 1024, 2048, 4096, 4229, 4230, 5120, T):
                w = shi[k] - slo[k]
                rows[k] = ["%.10e" % float(lo), "%.10e" % float(hi), "width_s %.1e" % float(w)]
        print(json.dumps({"T": T, "prec": p, "first_rigorous_negative_T": first, "rows": rows,
                          "time": round(time.time() - t0, 1)}, indent=1))
        return
    if mode == "poly":
        R = load_R(sys.argv[2]); p = int(sys.argv[3])
        c = poly_from_R(R)
        T = len(c) - 1
        slo, shi = side(T, p)
        part, tail = correction(20000)
        Clo, Chi = part[20000][0], part[20000][1] + tail
        Llo = Fraction(0); Lhi = Fraction(0)
        for h in range(1, T + 1):
            a = Fraction(slo[h]) ** 2; b = Fraction(shi[h]) ** 2
            if c[h] >= 0:
                Llo += c[h] * a; Lhi += c[h] * b
            else:
                Llo += c[h] * b; Lhi += c[h] * a
        hi = -Llo + 2 * ALPHA * Chi; lo = -Lhi + 2 * ALPHA * Clo
        up80 = math.ceil(hi * 2 ** 80)
        print(json.dumps({"deg_P": T, "prec": p, "max_abs_c_log10": round(math.log10(float(max(abs(x) for x in c))), 1),
                          "L_lo": str(Decimal(Llo.numerator) / Decimal(Llo.denominator))[:80],
                          "L_hi": str(Decimal(Lhi.numerator) / Decimal(Lhi.denominator))[:80],
                          "Psi_lo": "%.13e" % float(lo), "Psi_hi": "%.13e" % float(hi),
                          "Psi_hi_lt_0": hi < 0, "ceil(Psi_hi*2^80)": up80,
                          "max_width_s": "%.1e" % float(max(shi[h] - slo[h] for h in range(T + 1))),
                          "time": round(time.time() - t0, 1)}, indent=1))


if __name__ == "__main__":
    main()
