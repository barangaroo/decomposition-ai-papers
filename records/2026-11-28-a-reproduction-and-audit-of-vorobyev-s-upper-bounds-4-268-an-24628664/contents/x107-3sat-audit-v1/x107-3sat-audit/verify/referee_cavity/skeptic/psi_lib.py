"""Evaluation of the paper's functional
    Psi_T(alpha; law R) = -sum_{k=1}^T mu_k^2/k - 2 alpha E log(1 - R1 R2 R3)
with nu_j = E(1-RR')^j, M_j = exp((3 alpha/2)(nu_j - 1)), mu_k = sum_j (-1)^j C(k,j) M_j.

All values produced here are NON-RIGOROUS ESTIMATES (Decimal with ample working
precision but no directed rounding). Used for optimisation / locating zeros only.
"""
from decimal import Decimal as D, getcontext, localcontext
from math import comb
import math


def _binom_transform(vals, T):
    """out_k = sum_j (-1)^j C(k,j) vals_j for k=0..T (Decimal, current context)."""
    out = []
    for k in range(T + 1):
        s = D(0)
        for j in range(k + 1):
            c = comb(k, j)
            s += (c if j % 2 == 0 else -c) * vals[j]
        out.append(s)
    return out


def site_terms_from_moments(alpha, m, T, prec=None):
    """m: list of Decimal moments m_i = E R^i, i=0..T. Returns list of partial
    site sums S_t = -sum_{k<=t} mu_k^2/k for t=0..T and the mu list."""
    if prec is None:
        prec = int(T * 0.61) + 60
    with localcontext() as ctx:
        ctx.prec = prec
        a = _dec(alpha)
        sq = [x * x for x in m[:T + 1]]
        nu = _binom_transform(sq, T)
        M = [((3 * a / 2) * (v - 1)).exp() for v in nu]
        mu = _binom_transform(M, T)
        S = [D(0)]
        for k in range(1, T + 1):
            S.append(S[-1] - mu[k] * mu[k] / k)
        return S, mu, nu


def moments_atoms(atoms, T, prec=None):
    """atoms: list of (r, p) (floats/Fractions/Decimals). Decimal moments."""
    if prec is None:
        prec = int(T * 0.61) + 60
    with localcontext() as ctx:
        ctx.prec = prec
        rs = [(_dec(r), _dec(p)) for r, p in atoms]
        m = [D(0)] * (T + 1)
        for r, p in rs:
            x = p
            for i in range(T + 1):
                m[i] += x
                x *= r
        return m


def _dec(x):
    from fractions import Fraction
    if isinstance(x, Fraction):
        return D(x.numerator) / D(x.denominator)
    return D(x)


def corr_atoms_float(alpha, atoms):
    """-2 alpha E log(1-R1R2R3) for a finite law, float (no cancellation)."""
    rs = [float(r) for r, p in atoms]
    ps = [float(p) for r, p in atoms]
    n = len(rs)
    tot = []
    for i in range(n):
        for j in range(n):
            e = rs[i] * rs[j]
            w = ps[i] * ps[j]
            s = math.fsum(ps[l] * math.log1p(-e * rs[l]) for l in range(n))
            tot.append(w * s)
    return -2 * float(alpha) * math.fsum(tot)


def corr_atoms_dec(alpha, atoms, prec=50):
    with localcontext() as ctx:
        ctx.prec = prec
        rs = [(_dec(r), _dec(p)) for r, p in atoms]
        s = D(0)
        for r1, p1 in rs:
            for r2, p2 in rs:
                for r3, p3 in rs:
                    s += p1 * p2 * p3 * (1 - r1 * r2 * r3).ln()
        return -2 * _dec(alpha) * s


def psi_atoms(alpha, atoms, T=128, prec=None, corr='dec'):
    m = moments_atoms(atoms, T, prec)
    S, mu, nu = site_terms_from_moments(alpha, m, T, prec)
    c = corr_atoms_dec(alpha, atoms) if corr == 'dec' else D(corr_atoms_float(alpha, atoms))
    return S[T] + c, S, c
