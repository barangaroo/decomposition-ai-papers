"""After own numbers were final: evaluate the AUTHOR's polynomial (R from
certificate/polynomial-seed.json, read as data only) against V4's own
independent interval enclosures of s_h and C.
usage: python3.12 -I author_poly_check.py <path to polynomial-seed.json> <path to polynomial-certificate.json>
"""
import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from decimal import Decimal, getcontext
import ivl
from partA import poly_from_R

seed = json.load(open(sys.argv[1]))
cert = json.load(open(sys.argv[2]))
scale = int(seed["scale"])
Rq = [Fraction(int(c), scale) for c in seed["coefficients"]]
c = poly_from_R(Rq)
T = len(c) - 1
alpha = ivl.ALPHA_V2
P = 600
S = 10 ** P
slo, shi, _, _ = ivl.side_moments(alpha, P, T)
wlo, whi = ivl.squares(slo, shi, P)
Clo, Chi, tail = ivl.correction(20000)
Llo = Lhi = Fraction(0)
for h in range(1, T + 1):
    a, b = Fraction(wlo[h], S), Fraction(whi[h], S)
    if c[h] >= 0: Llo += c[h] * a; Lhi += c[h] * b
    else: Llo += c[h] * b; Lhi += c[h] * a
getcontext().prec = 120
D = lambda q: Decimal(q.numerator) / Decimal(q.denominator)
Psi_hi = -Llo + 2 * alpha * Chi
Psi_lo = -Lhi + 2 * alpha * Clo
out = {
    "deg_P": T, "deg_R": len(Rq) - 1,
    "max_abs_c_log10": round(math.log10(float(max(abs(x) for x in c))), 1),
    "V4_site_lo": str(D(Llo)), "V4_site_hi": str(D(Lhi)),
    "author_site_420digit": cert["independent_decimal_check"]["site"][:120],
    "author_site_rational_lower": str(D(Fraction(cert["site_polynomial_lower"]))),
    "author_site_rational_upper": str(D(Fraction(cert["site_polynomial_upper"]))),
    "V4_2alphaC_lo": str(D(2 * alpha * Clo)), "V4_2alphaC_hi": str(D(2 * alpha * Chi)),
    "author_correction_420digit": cert["independent_decimal_check"]["correction"][:60],
    "author_correction_upper_rational": str(D(Fraction(cert["correction_upper"]))),
    "V4_Psi_authorP_lo": "%.15e" % float(Psi_lo), "V4_Psi_authorP_hi": "%.15e" % float(Psi_hi),
    "author_criterion_upper": cert["criterion_upper"],
    "author_upper_ge_V4_upper": Fraction(cert["criterion_upper"]) >= Psi_hi,
    "author_site_lower_le_V4_site_lo": Fraction(cert["site_polynomial_lower"]) <= Llo,
    "author_correction_upper_ge_V4_2alphaC_lo": Fraction(cert["correction_upper"]) >= 2 * alpha * Clo,
}
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "author_poly_check.json"), "w"), indent=1)
for k, v in out.items(): print(k, ":", v)
