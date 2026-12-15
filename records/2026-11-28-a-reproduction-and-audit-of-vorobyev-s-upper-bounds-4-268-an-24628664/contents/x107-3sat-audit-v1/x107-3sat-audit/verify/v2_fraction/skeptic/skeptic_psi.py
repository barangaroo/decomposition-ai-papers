"""Skeptic's independent recomputation of Psi_v2 (no code shared with ../psi_v2.py or ../load_poly.py).

Differences from the audited verifier:
  * own parser of Lean Data.lean (counts every '(... : Q)/...' token on every line, not one per line)
  * moments from Beta integrals B(n+1,b) = n!/prod_{i=0}^{n}(b+i), not from the u_h/f_h recurrence
  * exp via the decimal module (libmpdec, documented correctly rounded, ROUND_HALF_EVEN) at PREC digits,
    inputs rounded outward, outputs widened by 3 ulp; everything after that in exact Fractions
  * correction: finite part with directed integer rounding on B_h, tail by a different proved bound:
      u_h/u_N <= ((N+7/3)/(h+7/3))^(4/3)  =>  sum_{h>=N} m_h^3/h <= (315/221)^3 u_N^3 (N+7/3)^4 (1/N^5 + 1/(4N^4))
Usage: python3 -I skeptic_psi.py num den [PREC] [N]
"""
import re, sys
from fractions import Fraction
from math import comb
import decimal
from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_EVEN

DATA = "<deposit>/lit/repo/bound-4266785/lean/SatFinal/PolynomialNumerics/Data.lean"
TOK = re.compile(r"\(\s*(-?)\s*0x([0-9a-fA-F]+)\s*:\s*ℚ\s*\)\s*/\s*0x([0-9a-fA-F]+)")


def parse(name):
    txt = open(DATA, encoding="utf-8").read()
    i = txt.index("def %s : Array ℚ := ⟨[" % name)
    j = txt.index("]⟩", i)
    body = txt[i:j].split(":= ⟨[", 1)[1]
    toks = TOK.findall(body)
    # every comma-separated item must be a token
    items = [s for s in body.split(",") if s.strip()]
    assert len(items) == len(toks), (name, len(items), len(toks))
    return [Fraction((-1 if s else 1) * int(a, 16), int(b, 16)) for s, a, b in toks]


def minorant_check(P, R):
    # P' == 2R - (1-x)R^2 ; P(0)=0
    n = 2 * len(R) + 2
    R2 = [Fraction(0)] * n
    for i, a in enumerate(R):
        for k, b in enumerate(R):
            R2[i + k] += a * b
    rhs = [Fraction(0)] * (n + 1)
    for i, a in enumerate(R):
        rhs[i] += 2 * a
    for i, a in enumerate(R2):
        rhs[i] -= a
        rhs[i + 1] += a
    dP = [Fraction(0)] * (n + 1)
    for i in range(1, len(P)):
        dP[i - 1] = i * P[i]
    return P[0] == 0 and dP == rhs


def betas(H):
    """B_h = B(h+1, 4/3) exactly for h = 0..H."""
    b = Fraction(4, 3)
    out = []
    prod = b  # prod_{i=0}^{h} (b+i)
    fact = 1
    for h in range(H + 1):
        if h > 0:
            fact *= h
            prod *= (b + h)
        out.append(Fraction(fact) / prod)
    return out


def moments(H):
    B = betas(H + 2)
    k = Fraction(140, 1989)
    return [k * (24 * B[h] - 34 * B[h + 1] + 37 * B[h + 2]) for h in range(H + 1)]


def frac_to_dec(x, ctx_round, prec):
    c = Context(prec=prec, rounding=ctx_round)
    return c.divide(Decimal(x.numerator), Decimal(x.denominator))


def exp_bounds(x, prec):
    """x Fraction <= 0; returns Fractions lo <= exp(x) <= hi."""
    xl = frac_to_dec(x, ROUND_FLOOR, prec + 10)
    xu = frac_to_dec(x, ROUND_CEILING, prec + 10)
    assert Fraction(xl) <= x <= Fraction(xu)
    c = Context(prec=prec, rounding=ROUND_HALF_EVEN, Emax=999999, Emin=-999999)
    el = c.exp(xl)
    eu = c.exp(xu)
    # widen by 3 ulp at this precision (correct rounding gives <= 0.5 ulp)
    ulp_l = Decimal(1).scaleb(el.adjusted() - prec + 1)
    ulp_u = Decimal(1).scaleb(eu.adjusted() - prec + 1)
    lo = Fraction(el) - 3 * Fraction(ulp_l)
    hi = Fraction(eu) + 3 * Fraction(ulp_u)
    return lo, hi


def correction(N, W=400):
    """Rigorous [lo, hi] for sum_{h>=1} m_h^3/h."""
    one = 1 << W
    b3 = Fraction(4, 3)
    # B_h fixed point lower/upper: B_0 = 3/4, B_h = B_{h-1} * h/(h+4/3) = B_{h-1} * 3h/(3h+4)
    BL = [(3 * one) // 4]
    BU = [-((-3 * one) // 4)]
    for h in range(1, N + 3):
        BL.append((BL[-1] * 3 * h) // (3 * h + 4))
        BU.append(-((-BU[-1] * 3 * h) // (3 * h + 4)))
    S3 = 3 * W
    lo = 0
    hi = 0
    for h in range(1, N):
        # m_h * 1989/140 = 24 B_h - 34 B_{h+1} + 37 B_{h+2}
        ml = 24 * BL[h] - 34 * BU[h + 1] + 37 * BL[h + 2]
        mu = 24 * BU[h] - 34 * BL[h + 1] + 37 * BU[h + 2]
        ml = max(ml, 0) * 140 // 1989
        mu = -((-mu * 140) // 1989)
        lo += (ml ** 3) // h
        hi += -((-(mu ** 3)) // h)
    # tail: u_N = B_N * 4/3
    uN = Fraction(BU[N], one) * b3
    NN = Fraction(N) + Fraction(7, 3)
    tail = Fraction(315, 221) ** 3 * uN ** 3 * NN ** 4 * (Fraction(1, N ** 5) + Fraction(1, 4 * N ** 4))
    return Fraction(lo, 1 << S3), Fraction(hi, 1 << S3) + tail, tail


def psi(alpha, P, nu, corr, prec):
    lam = Fraction(3, 2) * alpha
    D = len(P) - 1
    ML, MU = [], []
    for j in range(D + 1):
        lo, hi = exp_bounds(lam * (nu[j] - 1), prec)
        ML.append(lo)
        MU.append(hi)
    site_lo = Fraction(0)
    site_hi = Fraction(0)
    widths = []
    Sl_prev = None
    for h in range(1, D + 1):
        sl = sum((comb(h, j) * (ML[j] if j % 2 == 0 else -MU[j])) for j in range(h + 1))
        su = sum((comb(h, j) * (MU[j] if j % 2 == 0 else -ML[j])) for j in range(h + 1))
        assert 0 < sl <= su < 1, h
        widths.append(su - sl)
        c = P[h]
        if c >= 0:
            site_lo += c * sl * sl
            site_hi += c * su * su
        else:
            site_lo += c * su * su
            site_hi += c * sl * sl
    clo, chi, _ = corr
    return (-site_hi + 2 * alpha * clo, -site_lo + 2 * alpha * chi, site_lo, site_hi, max(widths))


def main():
    num, den = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (853357, 200000)
    prec = int(sys.argv[3]) if len(sys.argv) > 3 else 700
    N = int(sys.argv[4]) if len(sys.argv) > 4 else 20000
    alpha = Fraction(num, den)
    P = parse("coefficients")
    R = parse("squareCoefficients")
    print("len P", len(P), "len R", len(R), "minorant identity", minorant_check(P, R))
    m = moments(len(P) + 2)
    assert m[0] == 1
    nu = []
    for j in range(len(P)):
        nu.append(sum((-1) ** l * comb(j, l) * m[l] ** 2 for l in range(j + 1)))
    assert nu[0] == 1 and all(0 <= v <= 1 for v in nu)
    corr = correction(N)
    print("correction in [%.15e, %.15e], tail bound %.3e" % (float(corr[0]), float(corr[1]), float(corr[2])))
    lo, hi, slo, shi, w = psi(alpha, P, nu, corr, prec)
    print("alpha", alpha)
    print("site sum in [%.15f, %.15f] (width %.3e); max S width %.3e" % (float(slo), float(shi), float(shi - slo), float(w)))
    print("PSI in [%.12e, %.12e]" % (float(lo), float(hi)))
    print("PSI_UPPER*2^80 ceil:", -((-(hi.numerator << 80)) // hi.denominator))
    print("PSI_LOWER*2^80 floor:", (lo.numerator << 80) // lo.denominator)
    print("PSI_UPPER < 0:", hi < 0, " PSI_LOWER > 0:", lo > 0)


if __name__ == "__main__":
    main()
