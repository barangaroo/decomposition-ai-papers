"""ESTIMATE ONLY (not a proof): high-precision Decimal evaluation of the v1
functional Psi_T(alpha) = -sum_{k<=T} mu_k^2/k - 2 alpha E log(1-R1R2R3)
for the three-point law of arXiv:2610.10599 v1, Section 6.
Purpose: (1) sanity-check the author's Psi_128 ~ -1.12e-5 at alpha=4.268,
(2) locate the zero alpha*(T) of Psi_T for this law and compare with the
cavity value alpha_s ~ 4.2667 (a bound below alpha_s would be a red flag).
Decimal at 450 digits; the alternating binomial sum loses at most
~T*log10(2) digits, so T<=1200 keeps >= 80 significant digits. Values are
labelled estimates because exp/ln are correctly rounded but no outward
rounding argument is carried through.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import comb
import sys

getcontext().prec = 450
rates = [F(1, 20), F(17, 20), F(2, 5), F(2, 5)]  # four equally likely labels


def nu(j):
    s = F(0)
    for a in rates:
        for b in rates:
            s += (1 - a * b) ** j
    return s / 16


def psi(alpha, Ts):
    alpha = D(alpha)
    Tmax = max(Ts)
    nus = [nu(j) for j in range(Tmax + 1)]
    M = [((D(3) * alpha / 2) * (D(x.numerator) / D(x.denominator) - 1)).exp() for x in nus]
    clause = D(0)
    for a in rates:
        for b in rates:
            for c in rates:
                z = a * b * c
                clause += (1 - D(z.numerator) / D(z.denominator)).ln()
    clause /= 64
    out = {}
    site = D(0)
    mus = []
    for k in range(1, Tmax + 1):
        mu = sum((D(-1) ** j) * comb(k, j) * M[j] for j in range(k + 1))
        mus.append(mu)
        site -= mu * mu / k
        if k in Ts:
            out[k] = site - 2 * alpha * clause
    return out, mus, clause


if __name__ == "__main__":
    Ts = [128, 512, 1200]
    for a in ["4.2660", "4.2665", "4.2667", "4.2670", "4.2675", "4.268"]:
        out, mus, clause = psi(a, Ts)
        print(a, {k: "%.6e" % float(v) for k, v in out.items()},
              "mu_128=%.3e mu_1200=%.3e" % (float(mus[127]), float(mus[-1])))
        sys.stdout.flush()
