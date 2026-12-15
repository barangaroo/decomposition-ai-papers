#!/usr/bin/env python3
"""LABELLED ESTIMATE (not rigorous): Psi_T for the three-point law via 200-digit Decimal,
and the alpha at which Psi_128 = 0. Decimal exp/ln are correctly rounded per op, but no
global error bound is propagated; the cancellation in mu_k costs at most ~39 digits
(sum |C(k,j)| = 2^k <= 2^128 ~ 3.4e38), so ~160 digits remain at prec 200."""
from decimal import Decimal as D, getcontext
from math import comb
getcontext().prec = 200
R = [D(1) / 20, D(17) / 20, D(2) / 5, D(2) / 5]


def psi(alpha, T=128):
    nus = [sum(((1 - a * b) ** j for a in R for b in R), D(0)) / 16 for j in range(T + 1)]
    M = [((D(3) / 2) * alpha * (n - 1)).exp() for n in nus]
    site = D(0)
    mus = []
    for k in range(1, T + 1):
        mu = sum(((-1) ** j * comb(k, j) * M[j] for j in range(k + 1)), D(0))
        mus.append(mu)
        site -= mu * mu / k
    elog = sum(((1 - a * b * c).ln() for a in R for b in R for c in R), D(0)) / 64
    return site, -2 * alpha * elog, site - 2 * alpha * elog, mus


if __name__ == "__main__":
    a0 = D(1067) / 250
    s, c, p, mus = psi(a0)
    print("site part      ", format(s, '.45f'))
    print("clause corr    ", format(c, '.45f'))
    print("Psi_128(4.268) ", format(p, '.45e'))
    print("min mu_k", format(min(mus), '.10e'), "all mu_k>0:", all(m > 0 for m in mus))
    for T in (32, 64, 96, 128, 160, 256):
        print("T", T, "Psi_T(4.268)", format(psi(a0, T)[2], '.20e'))
    # root in alpha of Psi_128 by secant/bisection
    lo, hi = D("4.25"), D("4.268")
    flo, fhi = psi(lo)[2], psi(hi)[2]
    print("Psi(4.25)", format(flo, '.6e'), "Psi(4.268)", format(fhi, '.6e'))
    for _ in range(60):
        m = (lo + hi) / 2
        fm = psi(m)[2]
        if (fm > 0) == (flo > 0):
            lo, flo = m, fm
        else:
            hi, fhi = m, fm
    # refine by secant
    a, b, fa, fb = lo, hi, flo, fhi
    for _ in range(8):
        if fb == fa:
            break
        cnew = b - fb * (b - a) / (fb - fa)
        a, fa = b, fb
        b, fb = cnew, psi(cnew)[2]
    print("alpha* (Psi_128=0) ~", format(b, '.40f'), "resid", format(fb, '.3e'))
    # slope
    h = D("1e-30")
    print("dPsi/dalpha at 4.268 ~", format((psi(a0 + h)[2] - psi(a0 - h)[2]) / (2 * h), '.20e'))
