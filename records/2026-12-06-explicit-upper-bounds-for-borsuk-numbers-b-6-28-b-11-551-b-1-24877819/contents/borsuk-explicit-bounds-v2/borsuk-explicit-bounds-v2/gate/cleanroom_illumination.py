#!/usr/bin/env python3
"""Gate clean-room recomputation of the 14-24D illumination/Borsuk budgets
and of the multifold (s-fold) budgets.

Written from the mathematical statements in the lab READMEs only; the lab
verifier code (certify.py, multifold.py, forward.py, simplex.py, replay.py)
was NOT read.  Everything is rigorous: mpmath interval arithmetic (outward
rounding) for transcendental quantities, exact Fractions/integers for budgets.

Proof ingredients re-derived by the gate (see commands.log):
  * patches: lattice translate with covering radius eps/2;
      M = floor(Theta * ((1/eps+1)^n - (1/eps-1)^n))
  * polar mass >= B_n(4a^2/(4a^2+t^2)),  t = 1+eps, a^2 = 1-(n-1)t^2/(2n)
  * truncation to axial cap <x,u> > sqrt(z) keeps mass >= p if
      z <= 1-a^2 and B_n(1-z) + B_n(a^2) >= 2p
  * pair overlap <= lens(z,g) = (1/pi) int_{w0}^{w1} (1-z(1+w^2))^{(n-2)/2}/(1+w^2) dw
  * frame hit prob >= k p - P * lens  (Bonferroni)
  * single p, antipodal pair 2p, deterministic g(r) (needs a^2 > 1/2)
"""
import sys
from fractions import Fraction as F
from math import comb, floor
from mpmath import iv, mpf

iv.dps = 60


def ivq(q):
    q = F(q)
    return iv.mpf(q.numerator) / q.denominator


def lo(x):
    m, e = mpf(x.a).man_exp
    return F(m * 2 ** e) if e >= 0 else F(m, 2 ** (-e))


def hi(x):
    m, e = mpf(x.b).man_exp
    return F(m * 2 ** e) if e >= 0 else F(m, 2 ** (-e))


def c_n(n):
    """1/B((n-1)/2, 1/2) = Gamma(n/2)/(sqrt(pi) Gamma((n-1)/2)), as an interval."""
    from math import factorial as fa
    if n % 2 == 1:
        m = (n - 1) // 2
        return ivq(F(fa(2 * m), 4 ** m * fa(m) * fa(m - 1)))
    m = n // 2
    return ivq(F(fa(m - 1) * 4 ** (m - 1) * fa(m - 1), fa(2 * m - 2))) / iv.pi


def powhalf(x, k2):
    """x^(k2/2) for interval x>0, integer k2>=0."""
    r = x ** (k2 // 2)
    if k2 % 2:
        r = r * iv.sqrt(x)
    return r


def cap(n, x):
    """Normalized area of a cap in S^{n-1} of angular radius <= pi/2 with
    squared sine x (rational, 0<x<1).  Returns an interval enclosure.
    B = (c_n/2) * sum_k binom(2k,k)/4^k x^{k+(n-1)/2}/(k+(n-1)/2)."""
    x = F(x)
    if x <= 0:
        return iv.mpf(0)
    assert x < 1
    X = ivq(x)
    base = powhalf(X, n - 1)          # x^{(n-1)/2}
    s = iv.mpf(0)
    coef = F(1)                        # binom(2k,k)/4^k
    xk = iv.mpf(1)
    k = 0
    while True:
        term = ivq(coef) * xk * base * 2 / (2 * k + n - 1)
        s = s + term
        if term.b < mpf(10) ** (-55):
            break
        coef = coef * F(2 * k + 1, 2 * k + 2)
        xk = xk * X
        k += 1
    # tail: every later term is at most previous * x  -> geometric bound
    tail = term * X / (1 - X)
    s = s + iv.mpf([0, tail.b])
    return c_n(n) / 2 * s


def lens_upper(n, z, g, steps=4000):
    """Upper bound on the probability that two frame vectors with inner
    product g (> -1) both lie in the cap {<x,u> >= sqrt z} for a Haar-random u."""
    z, g = F(z), F(g)
    w0sq = (1 - g) / (1 + g)
    w1sq = (1 - z) / z
    if w0sq >= w1sq:
        return F(0)
    # lower bound for w0, upper bound for w1 (enlarges the interval)
    w0 = lo(iv.sqrt(ivq(w0sq)))
    w1 = hi(iv.sqrt(ivq(w1sq)))
    h = (w1 - w0) / steps
    total = iv.mpf(0)
    Z = ivq(z)
    for i in range(steps):
        w = ivq(w0 + i * h)            # left endpoint: integrand decreasing
        b = 1 - Z * (1 + w * w)
        bu = b.b
        if bu <= 0:
            break
        val = powhalf(iv.mpf([0, bu]) if b.a < 0 else b, n - 2) / (1 + w * w)
        total = total + iv.mpf(val.b)
    res = total * ivq(h) / iv.pi
    return hi(res)


def round_down(q, D=10 ** 18):
    return F(floor(q * D), D)


def round_up(q, D=10 ** 18):
    return F(-floor(-q * D), D)


def setup(n, eps, theta):
    eps = F(eps)
    t = 1 + eps
    a2 = 1 - F(n - 1, 2 * n) * t * t
    assert a2 > 0
    x = 4 * a2 / (4 * a2 + t * t)
    p = round_down(lo(cap(n, x)))
    inv = 1 / eps
    M = floor(F(theta) * ((inv + 1) ** n - (inv - 1) ** n))
    return dict(n=n, eps=eps, t=t, a2=a2, p=p, M=M, two=(a2 > F(1, 2)))


def best_z(S):
    """Largest rational z (on a fine grid) with z <= 1-a^2 and
    B(1-z) + B(a^2) >= 2p  (certified)."""
    n, a2, p = S['n'], S['a2'], S['p']
    Ba2 = lo(cap(n, a2))
    need = 2 * p - Ba2

    def ok(z):
        return z <= 1 - a2 and lo(cap(n, 1 - z)) >= need
    loz, hiz = F(0), min(F(1) - a2, F(1))
    if ok(hiz):
        return hiz
    for _ in range(40):
        mid = (loz + hiz) / 2
        if ok(mid):
            loz = mid
        else:
            hiz = mid
    zz = round_down(loz, 10 ** 9)
    assert ok(zz)
    return zz


def moves(S, steps=4000, extra=True):
    n, p = S['n'], S['p']
    mv = [(1, p), (2, 2 * p)]
    # equilateral triple at z = 1/4 (60-degree caps, pairwise disjoint)
    z4 = F(1, 4)
    if z4 <= 1 - S['a2'] and lo(cap(n, F(3, 4))) + lo(cap(n, S['a2'])) >= 2 * p:
        mv.append((3, 3 * p))
    z = best_z(S)
    S['z'] = z
    frames = []
    ks = range(4, n + 2) if extra else [n + 1]
    for k in ks:                      # regular (k-1)-simplex frames
        g = F(-1, k - 1)
        ell = lens_upper(n, z, g, steps)
        q = k * p - comb(k, 2) * ell
        frames.append(('simplex', k, q, ell))
    ell0 = lens_upper(n, z, 0, steps)  # cross-polytope
    frames.append(('cross', 2 * n, 2 * n * p - 2 * n * (n - 1) * ell0, ell0))
    for name, k, q, ell in frames:
        if q > 0:
            mv.append((k, q))
    S['frames'] = frames
    return mv


def budget(S, mv):
    M, n = S['M'], S['n']
    U = [(j, round_up(1 - q)) for j, q in mv]
    R = [M]
    d = 0
    while R[-1] > 0:
        d += 1
        best = None
        for j, u in U:
            if j <= d:
                v = (u.numerator * R[d - j]) // u.denominator
                best = v if best is None else min(best, v)
        r = R[d - 1]
        if S['two']:
            gr = r - 2 if r >= n + 2 else max(r - 1, 0)
        else:
            gr = max(r - 1, 0)
        best = min(best, gr)
        R.append(best)
    return d


def multifold(S, j, h, s):
    """min over N of j*N + repair, with D = floor(M * E[(s-X)_+]), X~Bin(N,h)."""
    n, M = S['n'], S['M']
    H = ivq(h)
    best = None
    # N range: scan around s/h + log terms
    N0 = max(1, int((s - 1) / float(h)))
    for N in range(N0, N0 + 4000):
        E = iv.mpf(0)
        for i in range(s):
            E = E + (s - i) * comb(N, i) * H ** i * (1 - H) ** (N - i)
        D = floor(M * hi(E))
        rep = min(D, (D + s * (n + 1)) // 2)
        cost = j * N + rep
        if best is None or cost < best[0]:
            best = (cost, N, D)
        if j * N > (best[0] if best else 10 ** 18):
            break
    return best


# Patch-count inputs.  Theta ceilings (covering density) and patch diameters eps.
# Version 2 of the record: only the inputs marked [v2 input] were changed (n = 14,
# 15, 18: published densities of DSV Table 2, rounded up; n = 22, 23: densities
# proved in the paper, with new eps), together with the claimed values at n = 22, 23
# in CLAIMED and CLAIMED_MULTI.  No other line of this program was changed.
LAB = {
    14: (F(2889, 100000), F(88253, 10000)),      # L14^c 8.825210 (DSV T2)  [v2 input]
    15: (F(2601, 100000), F(110050, 10000)),     # L15^c 11.004951 (DSV T2) [v2 input]
    16: (F(2430, 100000), F(12780025, 1000000)),  # lab lattice L16,7(1/2)
    17: (F(2260, 100000), F(1236, 100)),         # A17^9 12.357468 (DSV T2)
    18: (F(2099, 100000), F(218410, 10000)),     # A18* 21.840949 (DSV T2)  [v2 input]
    19: (F(1935, 100000), F(2123, 100)),         # A19^10 21.229200
    20: (F(1830, 100000), F(2037, 100)),         # A20^7 20.366828
    21: (F(1726, 100000), F(2778, 100)),         # A21^11 27.773140
    22: (F(1610, 100000), F(44395, 1000)),       # A22* (proved in the paper)  [v2 input]
    23: (F(1540, 100000), F(22074, 1000)),       # Leech projection (paper)    [v2 input]
    24: (F(1489, 100000), F(791, 100)),          # Leech 7.903536
}
# Literature-only densities (Dutour Sikiric-Schurmann-Vallentin, Table 2),
# rounded up at the 4th decimal: no lab lattice, no lab shell refinement.
LIT_THETA = {14: F(88253, 10000), 15: F(110050, 10000), 16: F(153110, 10000),
             18: F(218410, 10000)}

CLAIMED = {14: 4067, 15: 5671, 16: 7825, 17: 10650, 18: 14513, 19: 19528,
           20: 26146, 21: 35020, 22: 46789, 23: 61475, 24: 80285}
CLAIMED_MULTI = {  # s=2,3,10,100
    14: (4451, 4758, 6434, 20165), 15: (6163, 6555, 8713, 26216),
    16: (8451, 8954, 11746, 34154), 17: (11458, 12112, 15726, 44958),
    18: (15536, 16368, 20953, 57905), 19: (20824, 21865, 27677, 74229),
    20: (27789, 29117, 36481, 95385), 21: (37105, 38770, 48102, 122622),
    22: (49291, 51409, 63194, 157255), 23: (64644, 67321, 82218, 201133),
    24: (84487, 87868, 106704, 256503)}


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else 'lab'
    dims = range(14, 25)
    for n in dims:
        eps, theta = LAB[n]
        if mode == 'lit':
            if n not in LIT_THETA:
                continue
            theta = LIT_THETA[n]
            best = None
            for e in range(int(eps * 100000) - 300, int(eps * 100000) + 301, 25):
                S = setup(n, F(e, 100000), theta)
                b = budget(S, moves(S, steps=1500, extra=False))
                if best is None or b < best[0]:
                    best = (b, e)
            S = setup(n, F(best[1], 100000), theta)
            b = budget(S, moves(S))
            print(f"n={n} literature Theta={float(theta)} eps={best[1]}/100000 budget={b}", flush=True)
            continue
        S = setup(n, eps, theta)
        mv = moves(S)
        b = budget(S, mv)
        fr = max(S['frames'], key=lambda f: f[2] / f[1] if f[2] > 0 else -1)
        print(f"n={n} eps={eps} M={S['M']:.6e} p>={float(S['p']):.6e} z={float(S['z']):.6f} "
              f"budget={b} claimed={CLAIMED[n]} {'OK' if b <= CLAIMED[n] else 'EXCEEDS'}", flush=True)
        for name, k, q, ell in S['frames']:
            if name == 'cross' or k == n + 1:
                print(f"    {name:7s} k={k:2d} lens<={float(ell):.6e} hit>={float(q):.6f}")
        if mode == 'multi':
            # most efficient frame per light (by -log(1-q)/k)
            from math import log
            cands = [(k, q) for _, k, q, _ in S['frames'] if q > 0]
            k, q = max(cands, key=lambda kq: -log(1 - float(kq[1])) / kq[0])
            q = round_down(q)
            out = []
            for s, c in zip((2, 3, 10, 100), CLAIMED_MULTI[n]):
                cost, N, D = multifold(S, k, q, s)
                out.append(f"s={s}:{cost}{'<=' if cost <= c else '>'}{c}")
            # limiting slope upper bound 1/p0, p0 = B_n(2(n+1)/(3n+2))
            p0 = cap(n, F(2 * (n + 1), 3 * n + 2))
            out.append(f"1/p0 in [{float(1/hi(p0)):.4f},{float(1/lo(p0)):.4f}]")
            print("    multifold frame k=%d: " % k + "  ".join(out), flush=True)


if __name__ == '__main__':
    main()
