#!/usr/bin/env python3
"""Gale-dual (zonogon) formula for kappa of a primitive rank-2 relation lattice, any number r of
differences in Z^(r-2).

Lambda = { M^T mu : mu in Z^2 },  M = 2 x r integer matrix with columns m_1..m_r (Gale vectors).
sigma  = sum_i m_i.   N(mu) = sum_i |m_i . mu|  ( = l1 norm of the relation M^T mu ).
kappa  = 1/2 - (1/2) min{ ||w||_Z : w in Z^2, w = sigma mod 2 },
||w||_Z = max_{mu != 0} |w.mu| / N(mu) = max over circuit directions mu_i (perpendicular to m_i).
"""
import itertools, math
from fractions import Fraction


def ext_gcd(a, b):
    if b == 0:
        return (abs(a), (1 if a >= 0 else -1), 0)
    g, x, y = ext_gcd(b, a % b)
    return (g, y, x - (a // b) * y)


def kernel_basis(D):
    """D: list of r vectors in Z^n spanning Q^n. Returns a basis (r-n vectors) of the saturated
    relation lattice {c in Z^r : sum c_i d_i = 0}."""
    r, n = len(D), len(D[0])
    Mx = [[D[j][i] for j in range(r)] for i in range(n)]
    U = [[1 if i == j else 0 for j in range(r)] for i in range(r)]

    def colop(i, j, x, y, z, w):
        for R in (Mx, U):
            for row in R:
                ci, cj = row[i], row[j]
                row[i], row[j] = x * ci + y * cj, z * ci + w * cj

    piv = 0
    for rr in range(n):
        for j in range(piv + 1, r):
            if Mx[rr][j] != 0:
                a, b = Mx[rr][piv], Mx[rr][j]
                g, x, y = ext_gcd(a, b)
                colop(piv, j, x, y, -b // g, a // g)
        if Mx[rr][piv] != 0:
            piv += 1
    assert piv == n
    return [[U[i][j] for i in range(r)] for j in range(n, r)]


def gale(D):
    b = kernel_basis(D)
    assert len(b) == 2, "relation lattice must have rank 2"
    r = len(D)
    return [(b[0][i], b[1][i]) for i in range(r)]


def circuits(m):
    """primitive mu_i perpendicular to each nonzero m_i (deduplicated up to sign), with N(mu_i)."""
    out = {}
    for (x, y) in m:
        if (x, y) == (0, 0):
            continue
        g = math.gcd(x, y)
        mu = (-y // g, x // g)
        if mu < (0, 0):
            mu = (-mu[0], -mu[1])
        out[mu] = sum(abs(a * mu[0] + b * mu[1]) for a, b in m)
    return out


def kappa_gale(D):
    """Returns (kappa, w*, critical circuits [(mu, k, t)])."""
    m = gale(D)
    sig = (sum(x for x, _ in m), sum(y for _, y in m))
    circ = circuits(m)
    if sig[0] % 2 == 0 and sig[1] % 2 == 0:
        return Fraction(1, 2), (0, 0), []
    # |w.mu_i| <= k_i for all i bounds w; enumerate the coset sigma + 2Z^2 in a box
    mus = list(circ.items())
    # crude box: use two independent circuit directions
    (mu1, k1) = mus[0]
    mu2, k2 = next((mu, k) for mu, k in mus[1:] if mu1[0] * mu[1] - mu1[1] * mu[0] != 0)
    det = mu1[0] * mu2[1] - mu1[1] * mu2[0]
    R = (abs(k1) * (abs(mu2[0]) + abs(mu2[1])) + abs(k2) * (abs(mu1[0]) + abs(mu1[1]))) // abs(det) + 2
    best = None
    for w0 in range(-R, R + 1):
        if (w0 - sig[0]) % 2:
            continue
        for w1 in range(-R, R + 1):
            if (w1 - sig[1]) % 2:
                continue
            val = max(Fraction(abs(w0 * mu[0] + w1 * mu[1]), k) for mu, k in mus)
            if best is None or val < best[0]:
                best = (val, (w0, w1))
    val, w = best
    crit = [(mu, k, abs(w[0] * mu[0] + w[1] * mu[1])) for mu, k in mus
            if Fraction(abs(w[0] * mu[0] + w[1] * mu[1]), k) == val]
    return Fraction(1, 2) - val / 2, w, crit


def odd_girth_gale(D, R=60):
    m = gale(D)
    sig = (sum(x for x, _ in m), sum(y for _, y in m))
    best = None
    for a in range(-R, R + 1):
        for b in range(-R, R + 1):
            if (a * sig[0] + b * sig[1]) % 2:
                N = sum(abs(x * a + y * b) for x, y in m)
                if best is None or N < best:
                    best = N
    return best
