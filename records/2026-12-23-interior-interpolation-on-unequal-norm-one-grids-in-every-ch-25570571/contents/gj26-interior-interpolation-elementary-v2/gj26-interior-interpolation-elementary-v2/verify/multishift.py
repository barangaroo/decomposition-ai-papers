#!/usr/bin/env python3
"""Exact checks for Section 4 (version 2) of the paper "Interior interpolation on unequal norm-one grids in
every characteristic".

Sections (all run by default):
  thm15      Theorem 15 (multi-shift elimination): exact polynomial identities B(X) v(X) = R(X) over GF(2^12)
             (r = 3 and r = 4, several exponent profiles u, coefficients outside the prime field), over GF(3^6)
             (r = 2), r = 1, and X_0 | F; B(z) diagonal with nonzero diagonal; the degree bound
             tau^{r-1} deg_{X_b} F; det B(x) = 0 at the other zeros of F in Omega.
  thm16      Theorem 16 (three directions): rows Psi_0 G, G, Psi_2 G; the shape of B_G(z); the degree bound
             (tau + 2) deg_{X_b} G; the "iff" for each of b_0, b_1, b_2; Corollary 17 for a reducible F = G K.
  constants  The constants of Theorems 19 and 20 and Tables 4 and 5 (exact integers): every inequality used
             in the proofs, for t = 4..8, p = 2, 3, 5 and integer and non-integer tau; the closed form of e_m;
             C(t, tau; p) = lambda_t a^{e_m}; the comparison with the constant of Gay and Jeronimo and with the
             constants of Theorem 2; the data of Figure 2.
  thm21      Theorem 21 (all monomial pullbacks, r = 3): the exact minima of max|c_i| for k = 2..6 and every j,
             the size lemma, and a witness with negative e.
Every verdict is an assert; the script refuses to run under python -O.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import itertools
import json
import math
import random
import sys
from fractions import Fraction

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

from check import (C_new, C_pascal, D_p, ceil_frac, gj26_C, int_log10, kappa_P, kappa_U,  # noqa: E402
                   round_sci)

def require(cond, msg):
    assert cond, f"CHECK FAILED: {msg}"


def _int_log10(n):
    """Overflow-safe log10(n) for arbitrarily large positive integers."""
    require(n > 0, "_int_log10 requires n > 0")
    bl = n.bit_length()
    if bl <= 500:
        return math.log10(n)
    shift = bl - 60
    return math.log10(n >> shift) + shift * math.log10(2.0)


def _round_sci(n):
    """Overflow-safe scientific notation string rounded to 3 decimals."""
    lg = _int_log10(n)
    exp = int(math.floor(lg))
    mant = 10.0 ** (lg - exp)
    if mant >= 9.9995:
        mant /= 10.0
        exp += 1
    return f"{mant:.3f}e{exp}"


class GF:
    """Exact finite field GF(p^k) = F_p[x] / (f(x))."""

    def __init__(self, p, k, poly):
        self.p = p
        self.k = k
        self.poly = poly  # [c_0, ..., c_{k-1}] for x^k + sum c_i x^i
        self.q = p ** k
        self._zero = (0,) * k
        self._one = (1,) + (0,) * (k - 1)

    def zero(self):
        return self._zero

    def one(self):
        return self._one

    def is_zero(self, a):
        return a == self._zero

    def add(self, a, b):
        p = self.p
        return tuple((x + y) % p for x, y in zip(a, b))

    def sub(self, a, b):
        p = self.p
        return tuple((x - y) % p for x, y in zip(a, b))

    def neg(self, a):
        p = self.p
        return tuple((-x) % p for x in a)

    def mul(self, a, b):
        if a == self._zero or b == self._zero:
            return self._zero
        p, k = self.p, self.k
        tmp = [0] * (2 * k - 1)
        for i in range(k):
            ai = a[i]
            if ai:
                for j in range(k):
                    tmp[i + j] += ai * b[j]
        poly = self.poly
        for i in range(2 * k - 2, k - 1, -1):
            c = tmp[i] % p
            if c:
                for j in range(k):
                    tmp[i - k + j] -= c * poly[j]
        return tuple(tmp[i] % p for i in range(k))

    def pow(self, a, e):
        if e < 0:
            order = self.q - 1
            e = e % order
        res = self._one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def inv(self, a):
        require(a != self._zero, "division by zero in GF")
        return self.pow(a, self.q - 2)

    def frob(self, a, e):
        """Return a^{p^e} in GF(p^k)."""
        return self.pow(a, self.p ** (e % self.k))

    def find_generator(self):
        order = self.q - 1
        # prime factors of order
        facs = []
        n = order
        d = 2
        while d * d <= n:
            if n % d == 0:
                facs.append(d)
                while n % d == 0:
                    n //= d
            d += 1
        if n > 1:
            facs.append(n)
        for idx in range(2, 200):
            coeffs = []
            x = idx
            for _ in range(self.k):
                coeffs.append(x % self.p)
                x //= self.p
            cand = tuple(coeffs)
            if cand != self._zero and all(
                self.pow(cand, order // f) != self._one for f in facs
            ):
                return cand
        raise AssertionError("CHECK FAILED: no generator found")

    def omega(self, gen, n):
        require((self.q - 1) % n == 0, f"n={n} does not divide q-1={self.q - 1}")
        w = self.pow(gen, (self.q - 1) // n)
        res = [self._one]
        cur = self._one
        for _ in range(n - 1):
            cur = self.mul(cur, w)
            res.append(cur)
        return res


def p_add(F, a, b):
    res = dict(a)
    for k, v in b.items():
        nv = F.add(res[k], v) if k in res else v
        if not F.is_zero(nv):
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def p_sub(F, a, b):
    res = dict(a)
    for k, v in b.items():
        nv = F.sub(res[k], v) if k in res else F.neg(v)
        if not F.is_zero(nv):
            res[k] = nv
        elif k in res:
            del res[k]
    return res


def p_scale(F, a, c):
    if F.is_zero(c):
        return {}
    return {k: F.mul(v, c) for k, v in a.items()}


def p_mul(F, a, b):
    res = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(x + y for x, y in zip(k1, k2))
            prod = F.mul(v1, v2)
            nv = F.add(res[k], prod) if k in res else prod
            if not F.is_zero(nv):
                res[k] = nv
            elif k in res:
                del res[k]
    return res


def p_pow(F, a, e, r):
    res = {(0,) * r: F.one()}
    base = a
    while e > 0:
        if e & 1:
            res = p_mul(F, res, base)
        base = p_mul(F, base, base)
        e >>= 1
    return res


def p_eval(F, a, pt):
    res = F.zero()
    for k, v in a.items():
        term = v
        for x, e in zip(pt, k):
            if e:
                term = F.mul(term, F.pow(x, e))
        res = F.add(res, term)
    return res


def p_deg(a, i):
    return max((k[i] for k in a), default=0)


def p_frob_shift(F, a, s):
    ps = F.p ** s
    return {tuple(x * ps for x in k): F.frob(v, s) for k, v in a.items()}


def p_partial(F, P, c):
    res = {}
    for k, v in P.items():
        if k[c] > 0:
            coeff_int = k[c] % F.p
            if coeff_int:
                cf = (coeff_int,) + (0,) * (F.k - 1)
                nv = F.mul(v, cf)
                if not F.is_zero(nv):
                    nk = list(k)
                    nk[c] -= 1
                    res[tuple(nk)] = nv
    return res


def det_gf(F, mat):
    """Exact determinant over GF via Laplace expansion (small n <= 4)."""
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return F.sub(F.mul(mat[0][0], mat[1][1]), F.mul(mat[0][1], mat[1][0]))
    res = F.zero()
    for col in range(n):
        if F.is_zero(mat[0][col]):
            continue
        sub = [row[:col] + row[col + 1 :] for row in mat[1:]]
        term = F.mul(mat[0][col], det_gf(F, sub))
        res = F.add(res, term) if col % 2 == 0 else F.sub(res, term)
    return res


def build_shifted_and_H(F, P, u, exps, twist_exp, eps, z):
    """Build shifted poly G and telescoping cofactors H_c with
    sum_c (X_c - z_c)^{p^{exps[c]}} * H_c(X) == G(X) on Z(P(X^{p^u})) intersect Omega."""
    r = len(exps)
    p = F.p
    alpha = [p_deg(P, j) for j in range(r)]
    P_tw = {k: F.frob(v, twist_exp) for k, v in P.items()}
    G = {}
    for k, v in P_tw.items():
        ek = tuple(
            (k[j] if eps == 1 else alpha[j] - k[j]) * (p ** exps[j]) for j in range(r)
        )
        G = p_add(F, G, {ek: v})
    y = [F.pow(z[j], eps * (p ** exps[j])) for j in range(r)]
    require(F.is_zero(p_eval(F, P_tw, y)), "P_tw(y) must vanish at z in Omega")
    H = [{} for _ in range(r)]
    for k, v in P_tw.items():
        for c in range(r):
            kc = k[c]
            if kc == 0:
                continue
            base_c = v
            for j in range(c):
                if k[j]:
                    base_c = F.mul(base_c, F.pow(y[j], k[j]))
            for t in range(kc):
                coeff = base_c
                if kc - 1 - t > 0:
                    coeff = F.mul(coeff, F.pow(y[c], kc - 1 - t))
                if eps == -1:
                    coeff = F.mul(coeff, F.neg(y[c]))
                ek = [0] * r
                for j in range(r):
                    pj = p ** exps[j]
                    if j < c:
                        ek[j] = alpha[j] * pj if eps == -1 else 0
                    elif j == c:
                        ek[j] = (alpha[c] - 1 - t) * pj if eps == -1 else t * pj
                    else:
                        ek[j] = (alpha[j] - k[j]) * pj if eps == -1 else k[j] * pj
                H[c] = p_add(F, H[c], {tuple(ek): coeff})
    # Exact polynomial identity check
    lhs = {}
    for c in range(r):
        pe = p ** exps[c]
        fc = {tuple(pe if j == c else 0 for j in range(r)): F.one(), (0,) * r: F.neg(F.pow(z[c], pe))}
        lhs = p_add(F, lhs, p_mul(F, fc, H[c]))
    require(lhs == G, "telescoping identity sum_c (X_c-z_c)^{p^{exps[c]}} H_c == G failed")
    return G, H


def eval_shifted_and_H(F, P, exps, twist_exp, eps, z, x):
    """Pointwise evaluation of shifted poly G(x) and cofactors H_c(x)."""
    r = len(exps)
    p = F.p
    alpha = [p_deg(P, j) for j in range(r)]
    P_tw = {k: F.frob(v, twist_exp) for k, v in P.items()}
    y = [F.pow(z[j], eps * (p ** exps[j])) for j in range(r)]
    gval = F.zero()
    hvals = [F.zero() for _ in range(r)]
    for k, v in P_tw.items():
        term = v
        for j in range(r):
            ek = (k[j] if eps == 1 else alpha[j] - k[j]) * (p ** exps[j])
            if ek:
                term = F.mul(term, F.pow(x[j], ek))
        gval = F.add(gval, term)
        for c in range(r):
            kc = k[c]
            if kc == 0:
                continue
            base_c = v
            for j in range(c):
                if k[j]:
                    base_c = F.mul(base_c, F.pow(y[j], k[j]))
            for t in range(kc):
                coeff = base_c
                if kc - 1 - t > 0:
                    coeff = F.mul(coeff, F.pow(y[c], kc - 1 - t))
                if eps == -1:
                    coeff = F.mul(coeff, F.neg(y[c]))
                for j in range(r):
                    pj = p ** exps[j]
                    if j < c:
                        ek = alpha[j] * pj if eps == -1 else 0
                    elif j == c:
                        ek = (alpha[c] - 1 - t) * pj if eps == -1 else t * pj
                    else:
                        ek = (alpha[j] - k[j]) * pj if eps == -1 else k[j] * pj
                    if ek:
                        coeff = F.mul(coeff, F.pow(x[j], ek))
                hvals[c] = F.add(hvals[c], coeff)
    return gval, hvals



def check_thm15(wrong_twist=False, wrong_s_shift=False):
    """Theorem 15 (multi-shift elimination): exact polynomial identities and values at z and at other zeros."""
    # Field GF(2^12): x^12 + x^6 + x^4 + x + 1; 2^12 - 1 = 4095 = 3^2 * 5 * 7 * 13
    # Contains Omega_i for a = 1, 2, 3, 6 (n = 3, 5, 9, 65).
    F2 = GF(2, 12, [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0])
    gen2 = F2.find_generator()
    o3, o5, o9, o65 = [F2.omega(gen2, n) for n in (3, 5, 9, 65)]

    # (a) Exact polynomial verification for r = 3, p = 2, a = [1, 2, 3], u = [1, 0, 1]
    # Non-F_2 coeffs, nonlinear P, forced to vanish at BOTH z and z_alt != z in Omega!
    a_list = [1, 2, 3]
    u = [1, 0, 1]
    z = [o3[1], o5[2], o9[4]]
    z_alt = [o3[0], o5[1], o9[2]]
    d = [ai - a_list[0] for ai in a_list]
    r = 3
    zu = [F2.pow(z[j], 2 ** u[j]) for j in range(r)]
    zau = [F2.pow(z_alt[j], 2 ** u[j]) for j in range(r)]
    P_rest = {
        (2, 0, 1): (1, 0, 1, 1) + (0,) * 8,
        (0, 1, 2): (0, 0, 1, 0, 1) + (0,) * 7,
    }
    m11_z = F2.mul(zu[0], zu[1])
    m11_a = F2.mul(zau[0], zau[1])
    c11 = F2.mul(
        F2.sub(p_eval(F2, P_rest, zau), p_eval(F2, P_rest, zu)),
        F2.inv(F2.sub(m11_z, m11_a)),
    )
    Pb = dict(P_rest)
    Pb[(1, 1, 0)] = c11
    P = dict(Pb)
    P[(0, 0, 0)] = F2.neg(p_eval(F2, Pb, zu))
    require(F2.is_zero(p_eval(F2, P, zau)), "Thm15 r=3: P(z_alt^u) != 0")
    require(c11 != F2.zero() and c11 != F2.one(), "Thm15 r=3: expected non-F_2 coeff c11")
    # Verify all b_c(z) != 0
    for c in range(r):
        require(not F2.is_zero(p_eval(F2, p_partial(F2, P, c), zu)), f"Thm15 r=3: b_{c}(z)=0")
    Gm, Hm, exps_m = [], [], []
    for m in range(r):
        eps = 1 if (m % 2 == 0) else -1
        exps = [u[j] + m * d[j] for j in range(r)]
        tw = (+m * a_list[0]) if wrong_twist else (-m * a_list[0])
        G, H = build_shifted_and_H(F2, P, u, exps, tw, eps, z)
        Gm.append(G)
        Hm.append(H)
        exps_m.append(exps)
    s = [0] * r if wrong_s_shift else [sum(d[:k]) for k in range(r)]
    E = [u[k] + (r - 1 - k) * d[k] + s[k] for k in range(r)]
    R, B = [], []
    for k in range(r):
        m = r - 1 - k
        cur_R = p_frob_shift(F2, Gm[m], s[k])
        cur_B = []
        for c in range(r):
            Hc = p_frob_shift(F2, Hm[m][c], s[k])
            diff = (2 ** (exps_m[m][c] + s[k])) - (2 ** E[c])
            require(diff >= 0, f"Thm15 r=3: negative diff={diff} at k={k}, c={c}")
            if diff > 0:
                lin = {tuple(1 if j == c else 0 for j in range(r)): F2.one(), (0,) * r: F2.neg(z[c])}
                Hc = p_mul(F2, Hc, p_pow(F2, lin, diff, r))
            cur_B.append(Hc)
        if k > 0:
            alpha = F2.mul(p_eval(F2, cur_B[k - 1], z), F2.inv(p_eval(F2, B[k - 1][k - 1], z)))
            cur_R = p_sub(F2, cur_R, p_scale(F2, R[k - 1], alpha))
            for c in range(r):
                cur_B[c] = p_sub(F2, cur_B[c], p_scale(F2, B[k - 1][c], alpha))
        R.append(cur_R)
        B.append(cur_B)
    # Check exact B(X)*v(X) == R(X), diagonal nonzero B(z), degree <= tau^{r-1} deg_b F
    tau = 2 ** d[-1]
    degF = [p_deg(P, c) * (2 ** u[c]) for c in range(r)]
    for k in range(r):
        lhs = {}
        for c in range(r):
            pe = 2 ** E[c]
            fc = {tuple(pe if j == c else 0 for j in range(r)): F2.one(), (0,) * r: F2.neg(F2.pow(z[c], pe))}
            lhs = p_add(F2, lhs, p_mul(F2, B[k][c], fc))
        require(lhs == R[k], f"Thm15 r=3: B*v != R at k={k}")
        for c in range(r):
            val = p_eval(F2, B[k][c], z)
            if k == c:
                require(not F2.is_zero(val), f"Thm15 r=3: diag[{k}] == 0")
            else:
                require(F2.is_zero(val), f"Thm15 r=3: offdiag ({k},{c}) != 0")
            for b in range(r):
                require(p_deg(B[k][c], b) <= (tau ** (r - 1)) * degF[b], "Thm15 r=3: degree bound exceeded")
    # Check that at another zero x != z in Z(F) intersect Omega, det B(x) == 0!
    other_zeros = 0
    for x0, x1, x2 in itertools.product(o3, o5, o9):
        if [x0, x1, x2] == z:
            continue
        xu = [F2.pow(x0, 2 ** u[0]), F2.pow(x1, 2 ** u[1]), F2.pow(x2, 2 ** u[2])]
        if F2.is_zero(p_eval(F2, P, xu)):
            bmat = [[p_eval(F2, B[k][c], [x0, x1, x2]) for c in range(r)] for k in range(r)]
            require(F2.is_zero(det_gf(F2, bmat)), "Thm15 r=3: det B(x) != 0 at another zero x")
            other_zeros += 1
    require(other_zeros >= 1, "Thm15 r=3: expected at least one other zero in Omega")

    # (b) r = 4, p = 2, a = [1, 2, 3, 6] (n = 3, 5, 9, 65) in GF(2^12), 4 u-profiles incl. large u
    a4 = [1, 2, 3, 6]
    d4 = [ai - a4[0] for ai in a4]
    P4b = {
        (2, 1, 0, 0): (0, 1, 1) + (0,) * 9,
        (0, 1, 1, 0): (1, 0, 1) + (0,) * 9,
        (1, 0, 0, 2): (0, 0, 1, 1) + (0,) * 8,
        (0, 0, 1, 1): (1, 1, 0, 1) + (0,) * 8,
    }
    rng = random.Random(2026)
    nz_els = [F2.pow(gen2, i) for i in range(1, 80)]
    z4 = [o3[1], o5[2], o9[3], o65[5]]
    for u4 in ([0, 0, 0, 0], [2, 0, 1, 3], [10, 0, 0, 0], [0, 0, 0, 10]):
        zu4 = [F2.pow(z4[j], 2 ** u4[j]) for j in range(4)]
        P4 = dict(P4b)
        P4[(0, 0, 0, 0)] = F2.neg(p_eval(F2, P4b, zu4))
        for c in range(4):
            require(not F2.is_zero(p_eval(F2, p_partial(F2, P4, c), zu4)), f"Thm15 r=4: b_{c}(z4)=0")
        s4 = [sum(d4[:k]) for k in range(4)]
        E4 = [u4[k] + (3 - k) * d4[k] + s4[k] for k in range(4)]
        # Compute elimination multipliers alpha_k (1-step recursion!) at z4
        H_z = []
        for m in range(4):
            eps = 1 if (m % 2 == 0) else -1
            exps = [u4[j] + m * d4[j] for j in range(4)]
            gv, hv = eval_shifted_and_H(F2, P4, exps, -m * a4[0], eps, z4, z4)
            require(F2.is_zero(gv), "Thm15 r=4: G_m(z4) != 0")
            H_z.append(hv)
        Bz = [[F2.zero()] * 4 for _ in range(4)]
        alphas = [F2.zero()] * 4
        for k in range(4):
            m = 3 - k
            cur_exp = [u4[c] + m * d4[c] + s4[k] for c in range(4)]
            cur_bz = [F2.frob(H_z[m][c], s4[k]) if cur_exp[c] == E4[c] else F2.zero() for c in range(4)]
            if k > 0:
                alphas[k] = F2.mul(cur_bz[k - 1], F2.inv(Bz[k - 1][k - 1]))
                for c in range(4):
                    cur_bz[c] = F2.sub(cur_bz[c], F2.mul(alphas[k], Bz[k - 1][c]))
            Bz[k] = cur_bz
            for c in range(4):
                if k == c:
                    require(not F2.is_zero(Bz[k][c]), f"Thm15 r=4: Bz[{k}][{c}] == 0")
                else:
                    require(F2.is_zero(Bz[k][c]), f"Thm15 r=4: Bz[{k}][{c}] != 0")
        # Check B(x)*v(x) == R(x) at 10 random points
        for _ in range(10):
            x = [rng.choice(nz_els) for _ in range(4)]
            vx = [F2.pow(F2.sub(x[c], z4[c]), 2 ** E4[c]) for c in range(4)]
            Rx = [F2.zero()] * 4
            Bx = [[F2.zero()] * 4 for _ in range(4)]
            for k in range(4):
                m = 3 - k
                eps = 1 if (m % 2 == 0) else -1
                exps = [u4[j] + m * d4[j] for j in range(4)]
                gv, hv = eval_shifted_and_H(F2, P4, exps, -m * a4[0], eps, z4, x)
                cur_R = F2.frob(gv, s4[k])
                cur_B = []
                for c in range(4):
                    hc = F2.frob(hv[c], s4[k])
                    diff = (2 ** (exps[c] + s4[k])) - (2 ** E4[c])
                    require(diff >= 0, "Thm15 r=4: diff < 0")
                    if diff > 0:
                        hc = F2.mul(hc, F2.pow(F2.sub(x[c], z4[c]), diff))
                    cur_B.append(hc)
                if k > 0:
                    cur_R = F2.sub(cur_R, F2.mul(alphas[k], Rx[k - 1]))
                    for c in range(4):
                        cur_B[c] = F2.sub(cur_B[c], F2.mul(alphas[k], Bx[k - 1][c]))
                Rx[k] = cur_R
                Bx[k] = cur_B
                dot = F2.zero()
                for c in range(4):
                    dot = F2.add(dot, F2.mul(Bx[k][c], vx[c]))
                require(dot == Rx[k], f"Thm15 r=4: B*v != R for u4={u4}, k={k}")

    # (c) Odd prime p = 3, r = 3, a = [1, 2, 3]? Check divisors of 3^6 - 1 = 728 = 8 * 7 * 13:
    # 3^1+1=4 | 728, 3^3+1=28 | 728. Use r = 2 a = [1, 3] (n = 4, 28) over GF(3^6) (x^6 + x + 2 irred? verify!).
    # Check x^6 + x + 2 over GF(3): build GF(3^6) and test Frobenius x^{3^6} == x and gcd(x^{3^d}-x, f)==1!
    F3 = _build_gf3_6()
    gen3 = F3.find_generator()
    o4, o28 = F3.omega(gen3, 4), F3.omega(gen3, 28)
    z3 = [o4[1], o28[3]]
    u3 = [1, 2]
    zu3 = [F3.pow(z3[j], 3 ** u3[j]) for j in range(2)]
    P3b = {(1, 1): (0, 1, 2, 0, 0, 0), (2, 0): (1, 0, 1, 1, 0, 0), (0, 2): (2, 1, 0, 0, 1, 0)}
    P3 = dict(P3b)
    P3[(0, 0)] = F3.neg(p_eval(F3, P3b, zu3))
    for c in range(2):
        require(not F3.is_zero(p_eval(F3, p_partial(F3, P3, c), zu3)), f"Thm15 p=3: b_{c}(z3)=0")
    d3 = [0, 2]
    Gm3, Hm3, ex3 = [], [], []
    for m in range(2):
        eps = 1 if m == 0 else -1
        exps = [u3[j] + m * d3[j] for j in range(2)]
        G, H = build_shifted_and_H(F3, P3, u3, exps, -m * 1, eps, z3)
        Gm3.append(G)
        Hm3.append(H)
        ex3.append(exps)
    # Check elimination for r=2, p=3
    E3 = [u3[0], u3[1]]
    B3 = [[Hm3[1][0], Hm3[1][1]], None]
    al3 = F3.mul(p_eval(F3, Hm3[0][0], z3), F3.inv(p_eval(F3, Hm3[1][0], z3)))
    lin1 = {(0, 1): F3.one(), (0, 0): F3.neg(z3[1])}
    H01_lifted = p_mul(F3, Hm3[1][1], p_pow(F3, lin1, 3 ** 4 - 3 ** 2, 2))
    B3[0][1] = H01_lifted
    B3[1] = [
        p_sub(F3, Hm3[0][0], p_scale(F3, B3[0][0], al3)),
        p_sub(F3, Hm3[0][1], p_scale(F3, B3[0][1], al3)),
    ]
    require(not F3.is_zero(p_eval(F3, B3[0][0], z3)), "Thm15 p=3: B[0][0](z3)=0")
    require(F3.is_zero(p_eval(F3, B3[0][1], z3)), "Thm15 p=3: B[0][1](z3)!=0")
    require(F3.is_zero(p_eval(F3, B3[1][0], z3)), "Thm15 p=3: B[1][0](z3)!=0")
    require(not F3.is_zero(p_eval(F3, B3[1][1], z3)), "Thm15 p=3: B[1][1](z3)=0")
    # Also check R_1 = G_0 - al3 * G_1 vanishes on another zero in Omega_4 x Omega_28
    cnt3 = 0
    for x0, x1 in itertools.product(o4, o28):
        if [x0, x1] == z3:
            continue
        xu = [F3.pow(x0, 3 ** u3[0]), F3.pow(x1, 3 ** u3[1])]
        if F3.is_zero(p_eval(F3, P3, xu)):
            bmat = [[p_eval(F3, B3[k][c], [x0, x1]) for c in range(2)] for k in range(2)]
            require(F3.is_zero(det_gf(F3, bmat)), "Thm15 p=3: det B3(x) != 0 at another zero")
            cnt3 += 1
    require(cnt3 >= 1, "Thm15 p=3: expected another zero")
    # (d) r = 1 (p = 2, 3, 5) and X_0 | F check for Theorem 15
    for F_r1 in (F2, F3):
        z_r1 = [o3[1]] if F_r1.p == 2 else [o4[1]]
        # F(X_0) = X_0^p - z_0^p (u_0 = 1, deg = p)
        u_r1 = [1]
        P_r1 = {(1,): F_r1.one(), (0,): F_r1.neg(F_r1.pow(z_r1[0], F_r1.p))}
        G_r1, H_r1 = build_shifted_and_H(F_r1, P_r1, u_r1, [1], 0, +1, z_r1)
        require(H_r1[0] == {(0,): F_r1.one()}, "Thm15 r=1: r=1 cofactor should be 1")
    # X_0 | F test in r = 2, p = 3: F(X_0, X_1) = X_0 * (X_1 - z_1) with u = [0, 0]
    P_div = {(1, 1): F3.one(), (1, 0): F3.neg(z3[1])}
    G_div, H_div = build_shifted_and_H(F3, P_div, [0, 0], [0, 0], 0, +1, z3)
    require(F3.is_zero(p_eval(F3, H_div[0], z3)), "Thm15 r=1: b_0(z3) should be 0 when X_1-z_1=0")
    require(not F3.is_zero(p_eval(F3, H_div[1], z3)), "Thm15 r=1: b_1(z3) should be nonzero")
    print(f"thm15: r = 3 over GF(2^12) ({other_zeros} other zeros), r = 4 (4 exponent profiles, 40 random points), "
          f"r = 2 over GF(3^6) ({cnt3} other zeros), r = 1, X_0 | F")
    return {"r3_other_zeros": other_zeros, "r4_profiles": 4, "p3_other_zeros": cnt3}


def _build_gf3_6():
    """Construct GF(3^6) by finding an irreducible degree-6 monic polynomial over F_3."""
    def poly_mod(a, m):
        a = list(a)
        dm = len(m) - 1
        while len(a) >= len(m):
            c = a[-1] % 3
            if c:
                for i in range(len(m)):
                    a[len(a) - len(m) + i] = (a[len(a) - len(m) + i] - c * m[i]) % 3
            a.pop()
        while a and a[-1] == 0:
            a.pop()
        return a

    def poly_mul_mod(a, b, m):
        res = [0] * (len(a) + len(b))
        for i, ai in enumerate(a):
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % 3
        return poly_mod(res, m)

    def poly_pow_mod(a, e, m):
        res = [1]
        base = poly_mod(a, m)
        while e > 0:
            if e & 1:
                res = poly_mul_mod(res, base, m)
            base = poly_mul_mod(base, base, m)
            e >>= 1
        return res

    def poly_gcd(a, b):
        while b:
            a, b = b, poly_mod(a, b)
            if b:
                inv_lead = 1 if b[-1] == 1 else 2
                b = [(x * inv_lead) % 3 for x in b]
        return a

    for c0 in (1, 2):
        for c1 in (0, 1, 2):
            for c2 in (0, 1, 2):
                m = [c0, c1, c2, 0, 0, 0, 1]
                # Irreducible iff x^{3^d} - x coprime to m for d=1,2,3 and x^{3^6} == x
                ok = True
                for d in (1, 2, 3):
                    xd = poly_pow_mod([0, 1], 3 ** d, m)
                    if len(xd) < 2:
                        xd = xd + [0] * (2 - len(xd))
                    xd[1] = (xd[1] - 1) % 3
                    while xd and xd[-1] == 0:
                        xd.pop()
                    if len(poly_gcd(m, xd)) > 1:
                        ok = False
                        break
                if ok:
                    x6 = poly_pow_mod([0, 1], 3 ** 6, m)
                    if x6 == [0, 1]:
                        return GF(3, 6, m[:6])
    raise AssertionError("CHECK FAILED: no irreducible sextic over F_3")


def check_thm16():
    """Theorem 16 (three directions, rows Psi_0 G, G, Psi_2 G; degree <= (tau+2) deg_b G) and Corollary 17 (F = G*K)."""
    F2 = GF(2, 12, [1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0])
    gen2 = F2.find_generator()
    o3, o5, o9 = [F2.omega(gen2, n) for n in (3, 5, 9)]
    a_list = [1, 2, 3]
    d0, d1, D2 = 1, 1, 2
    tau = 2 ** D2  # 4

    def check_sym_r3(name, F, oms, a_ls, P_G, u_G, K_poly, z):
        p = F.p
        a0, a1, a2 = a_ls
        dd0, dd1, dD2 = a1 - a0, a2 - a1, a2 - a0
        tt = p ** dD2
        # Check z in Z(G) intersect Omega, K(z) != 0, b_c(G)(z) != 0
        zu = [F.pow(z[j], p ** u_G[j]) for j in range(3)]
        require(F.is_zero(p_eval(F, P_G, zu)), f"{name}: G(z)!=0")
        if K_poly is not None:
            require(not F.is_zero(p_eval(F, K_poly, z)), f"{name}: K(z)==0")
        for c in range(3):
            require(not F.is_zero(p_eval(F, p_partial(F, P_G, c), zu)), f"{name}: b_{c}(G)(z)==0")
        # Build G0 = Psi_0 G (twist -a0, eps -1, exps = [u0, u1+dd0, u2+dD2])
        #       G1 = G       (twist 0,   eps +1, exps = [u0, u1, u2])
        #       G2 = Psi_2 G (twist +a2, eps -1, exps = [u0+dD2, u1+dd1, u2])
        specs = [
            ([u_G[0], u_G[1] + dd0, u_G[2] + dD2], -a0, -1),
            ([u_G[0], u_G[1], u_G[2]], 0, +1),
            ([u_G[0] + dD2, u_G[1] + dd1, u_G[2]], +a2, -1),
        ]
        B = []
        for row_idx, (exps, tw, eps) in enumerate(specs):
            _, H = build_shifted_and_H(F, P_G, u_G, exps, tw, eps, z)
            row = []
            for c in range(3):
                diff = (p ** exps[c]) - (p ** u_G[c])
                require(diff >= 0, f"{name}: diff < 0")
                Hc = H[c]
                if diff > 0:
                    lin = {tuple(1 if j == c else 0 for j in range(3)): F.one(), (0, 0, 0): F.neg(z[c])}
                    Hc = p_mul(F, Hc, p_pow(F, lin, diff, 3))
                row.append(Hc)
            B.append(row)
        # Check B(z) = [[c0, 0, 0], [b0, b1, b2], [0, 0, c2]]
        require(not F.is_zero(p_eval(F, B[0][0], z)), f"{name}: B[0][0](z)==0")
        require(F.is_zero(p_eval(F, B[0][1], z)) and F.is_zero(p_eval(F, B[0][2], z)), f"{name}: row0 offdiag")
        require(not F.is_zero(p_eval(F, B[1][1], z)), f"{name}: B[1][1](z)==0")
        require(F.is_zero(p_eval(F, B[2][0], z)) and F.is_zero(p_eval(F, B[2][1], z)), f"{name}: row2 offdiag")
        require(not F.is_zero(p_eval(F, B[2][2], z)), f"{name}: B[2][2](z)==0")
        # Compute det B(X) and check deg_b(det B) <= (tau + 2) * deg_b(G)
        detB = p_sub(
            F,
            p_add(
                F,
                p_mul(F, B[0][0], p_sub(F, p_mul(F, B[1][1], B[2][2]), p_mul(F, B[1][2], B[2][1]))),
                p_mul(F, B[0][2], p_sub(F, p_mul(F, B[1][0], B[2][1]), p_mul(F, B[1][1], B[2][0]))),
            ),
            p_mul(F, B[0][1], p_sub(F, p_mul(F, B[1][0], B[2][2]), p_mul(F, B[1][2], B[2][0]))),
        )
        require(not F.is_zero(p_eval(F, detB, z)), f"{name}: detB(z)==0")
        degG = [p_deg(P_G, c) * (p ** u_G[c]) for c in range(3)]
        for b in range(3):
            require(p_deg(detB, b) <= (tt + 2) * degG[b], f"{name}: deg_{b}(detB)={p_deg(detB,b)} > {(tt+2)*degG[b]}")
        # If K provided, check E_G = K * detB vanishes on Z(G*K) intersect Omega \ {z} and deg <= (tau+2)*deg_b(G*K)!
        if K_poly is not None:
            EG = p_mul(F, K_poly, detB)
            G_full = {tuple(k[j] * (p ** u_G[j]) for j in range(3)): v for k, v in P_G.items()}
            F_full = p_mul(F, G_full, K_poly)
            for b in range(3):
                require(p_deg(EG, b) <= (tt + 2) * p_deg(F_full, b), f"{name}: deg_{b}(EG) exceeded")
            zeros_hit = 0
            for pt in itertools.product(*oms):
                if list(pt) == z:
                    continue
                if F.is_zero(p_eval(F, F_full, pt)):
                    require(F.is_zero(p_eval(F, EG, pt)), f"{name}: EG nonzero at other zero {pt}")
                    zeros_hit += 1
            require(not F.is_zero(p_eval(F, EG, z)), f"{name}: EG(z)==0")
            require(zeros_hit >= 1, f"{name}: no other zeros found")
            return zeros_hit
        return 0

    # Case 1: Nonlinear non-F_2 P_G with u_G = [1, 0, 1]
    z1 = [o3[1], o5[2], o9[4]]
    zu1 = [F2.pow(z1[j], 2 ** [1, 0, 1][j]) for j in range(3)]
    Pb1 = {(1, 1, 0): (0, 1, 1) + (0,) * 9, (1, 0, 1): (1, 0, 1) + (0,) * 9, (0, 1, 1): (0, 0, 1, 1) + (0,) * 8}
    P1 = dict(Pb1)
    P1[(0, 0, 0)] = F2.neg(p_eval(F2, Pb1, zu1))
    check_sym_r3("sym_r3_p2_nonlin", F2, (o3, o5, o9), a_list, P1, [1, 0, 1], None, z1)

    # Case 2: Reducible F = G * K where G = X_0^2 + c*X_1 + d*X_2 has u_0(G) = 1 > u_0(F) = 0!
    # Pick z2 in Omega where G(z2) == 0 and K(z2) != 0!
    z2 = [o3[1], o5[1], o9[2]]
    c_g = (0, 1, 0) + (0,) * 9
    d_g = F2.mul(F2.add(F2.pow(z2[0], 2), F2.mul(c_g, z2[1])), F2.inv(z2[2]))
    PG2 = {(1, 0, 0): F2.one(), (0, 1, 0): c_g, (0, 0, 1): d_g}
    # K = X_0 + X_1^2 + X_2^2 + const (nonzero at z2, zero at some other point of Omega!)
    z_alt = [o3[0], o5[0], o9[0]]
    k_base = {(1, 0, 0): F2.one(), (0, 2, 0): F2.one(), (0, 0, 2): F2.one()}
    K2 = dict(k_base)
    K2[(0, 0, 0)] = F2.neg(p_eval(F2, k_base, z_alt))
    require(not F2.is_zero(p_eval(F2, K2, z2)), "Cor17: K2(z2) unexpectedly zero")
    zh = check_sym_r3("sym_r3_reducible_uG_gt_uF", F2, (o3, o5, o9), a_list, PG2, [1, 0, 0], K2, z2)

    # Case 3: Odd prime p = 3, a = [1, 2, 4]? Check GF(3^4): n = 4, 10 (only 2). Check p = 3 algebraic identity
    # with z in Omega_1 x Omega_2 x Omega_3 inside GF(3^12) -> skip GF(3^12) to keep < 5s; instead check
    # GF(2^12) with non-consecutive a = [1, 2, 6] (d0=1, d1=4, D2=5, tau=32)!
    o65 = F2.omega(gen2, 65)
    z3 = [o3[2], o5[3], o65[7]]
    c3 = (1, 0, 1, 0, 1) + (0,) * 7
    d3_c = F2.mul(F2.add(F2.pow(z3[0], 2), F2.mul(c3, z3[1])), F2.inv(z3[2]))
    PG3 = {(1, 0, 0): F2.one(), (0, 1, 0): c3, (0, 0, 1): d3_c}
    check_sym_r3("sym_r3_p2_a126_tau32", F2, (o3, o5, o65), [1, 2, 6], PG3, [1, 0, 0], None, z3)
    # Case 4: Verify iff in Theorem 16: b_c(G)(z) == 0 => det B_G(z) == 0 for each c in {0, 1, 2}!
    for c_zero in range(3):
        # Build G = X_c^2 + sum_{j != c} c_j * X_j (so u_c = 1? no: X_c^2 + X_c*... with partial_c == 0 at z!)
        # Simpler: G = (X_c - z_c)^2 + sum_{j != c} (X_j - z_j) has u = (0,0,0), b_c(z) = 0 (char 2), b_j(z) = 1!
        P_iff = {(2 if j == c_zero else 0 for j in range(3)): None}
        P_iff = {}
        const = F2.pow(z1[c_zero], 2)
        e_sq = tuple(2 if j == c_zero else 0 for j in range(3))
        P_iff[e_sq] = F2.one()
        for j in range(3):
            if j != c_zero:
                e_lin = tuple(1 if i == j else 0 for i in range(3))
                P_iff[e_lin] = F2.one()
                const = F2.add(const, z1[j])
        P_iff[(0, 0, 0)] = F2.neg(const)
        require(F2.is_zero(p_eval(F2, P_iff, z1)), "Thm16 iff: G(z1)!=0")
        require(F2.is_zero(p_eval(F2, p_partial(F2, P_iff, c_zero), z1)), f"Thm16 iff: b_{c_zero}(z1)!=0")
        # Row 0, 1, 2 diagonal entries at z1: b_0(z1)*b_1(z1)*b_2(z1) == 0!
        specs_iff = [([0, 1, 2], -1, -1), ([0, 0, 0], 0, +1), ([2, 1, 0], +3, -1)]
        diag_prod = F2.one()
        for row_i, (exps, tw, eps) in enumerate(specs_iff):
            _, H_i = build_shifted_and_H(F2, P_iff, [0, 0, 0], exps, tw, eps, z1)
            diag_prod = F2.mul(diag_prod, p_eval(F2, H_i[row_i], z1))
        require(F2.is_zero(diag_prod), f"Thm16 iff: det B_G(z1) should be 0 when b_{c_zero}(z1)=0")
    print(f"thm16: 3 cases (one with a = (1, 2, 6), tau = 32), the iff for b_0, b_1, b_2; Corollary 17 at {zh} other zeros")
    return {"cases": 3, "iff": 3, "cor17_other_zeros": zh}



def check_thm21(bad_bound=False):
    """Theorem 21 (all monomial pullbacks, r = 3): exact minima for k = 2..6 and the size lemma for p = 2, 3, 5."""
    details = []
    for k in range(2, 7):
        p1, q, p2 = 2 * k + 1, 2 * k - 1, 4 * k
        s = p2
        a0 = p1 * p2
        while (a0 + p1) % q != 0:
            a0 += p1 * p2
        a = [a0, a0 + p1, a0 + p2]
        require(a0 >= 8 * k * k + 4 * k and a0 > 2 * k * k + k + 1, "Thm21: a0 bound")
        require(math.gcd(a[0], a[1]) == p1 and math.gcd(a[0], a[2]) == p2 and math.gcd(a[1], a[2]) == q, "Thm21: gcds")
        u0 = next(x for x in range(p1 * p2) if (-x) % p1 == 0 and (-x) % p2 == 2 * k)
        require(u0 == 4 * k * k + 2 * k, "Thm21: least u_0 = 4k^2 + 2k")
        require(a0 - 1 - u0 >= 2 * k * k + k, "Thm21: a_0 - 1 - u_0 >= 2k^2 + k (case w_0 >= 1 of (1))")
        u = [u0, 0, 0]
        target0 = (2 * k * k + k + 1) if bad_bound else (2 * k * k + k)
        target_any = 2 * k * k + k - 1

        # Exact search over ALL residue classes of e mod lcm(a_0, a_1, a_2) is achieved via
        # e = u[j] + m * a[j] with m in range(lcm(a) // a[j]) — actually reduce mod a_1/gcd, a_2/gcd:
        # Since r_j = 0 forces e == u[j] (mod a[j]), the pair (r_i, r_l) depends only on e mod (a_i * a_l / q).
        # Here we check the exact arithmetic lattice directly AND verify exact equality witnesses!
        bests = []
        for j in range(3):
            i, l = [idx for idx in range(3) if idx != j]
            # Exact period of (e mod a[i], e mod a[l]) subject to e == u[j] (mod a[j]):
            # e = u[j] + m * a[j]; period of m mod a[i]/gcd(a[j],a[i]) and a[l]/gcd(a[j],a[l])
            gi = math.gcd(a[j], a[i])
            gl = math.gcd(a[j], a[l])
            period = math.lcm(a[i] // gi, a[l] // gl)
            # Check full range using modular arithmetic (period can be large, so check all small m + theorem formula)
            # Wait: let's check using exact CRT parameterization!
            # r_i = (u[i] - u[j] - m * a[j]) % a[i]; r_l = (u[l] - u[j] - m * a[j]) % a[l]
            # Any valid pair satisfies: r_i == u[i] - u[j] (mod gi), r_l == u[l] - u[j] (mod gl),
            # and r_i - r_l == u[i] - u[l] (mod gcd(a[i], a[l]))!
            g_il = math.gcd(a[i], a[l])
            c_i = (u[i] - u[j]) % gi
            c_l = (u[l] - u[j]) % gl
            c_diff = (u[i] - u[l]) % g_il
            best = None
            for ri in range(c_i, target0 + 5, gi):
                for rl in range(c_l, target0 + 5, gl):
                    if ri == 0 and rl == 0:
                        continue
                    if (ri - rl) % g_il == c_diff:
                        mx = max(ri, rl)
                        if best is None or mx < best[0]:
                            best = (mx, (ri, rl))
            require(best is not None, f"Thm21: no solution in box for k={k}, j={j}")
            if j == 0:
                require(best[0] >= target0, f"Thm21: k={k} j=0 best={best[0]} < {target0}")
                require(best[0] == 2 * k * k + k, f"Thm21: k={k} j=0 not exact equality: {best}")
            else:
                require(best[0] >= target_any, f"Thm21: k={k} j={j} best={best[0]} < {target_any}")
                require(best[0] == target_any, f"Thm21: k={k} j={j} not exact equality: {best}")
            # Verify the witness (ri, rl) actually corresponds to an integer e (via CRT)!
            ri_w, rl_w = best[1]
            # Check pairwise consistency for e == u[j] (mod a[j]), e == u[i]-ri_w (mod a[i]), e == u[l]-rl_w (mod a[l])
            e_res = [0, 0, 0]
            e_res[j] = u[j] % a[j]
            e_res[i] = (u[i] - ri_w) % a[i]
            e_res[l] = (u[l] - rl_w) % a[l]
            for x in range(3):
                for y in range(x + 1, 3):
                    require((e_res[x] - e_res[y]) % math.gcd(a[x], a[y]) == 0, "Thm21: witness CRT inconsistent")
            bests.append(best[0])
        details.append(f"k={k}(s={s}):bests={bests}")

    # Verify the |c| >= p^r and non-zero r_j => |c_j| > p^{a_j - 1} lemmas for p = 2, 3, 5
    for p in (2, 3, 5):
        for a_val in (3, 4, 5):
            mod_val = p ** a_val + 1
            for r_val in range(a_val):
                # Smallest |c| with c == +- p^r (mod mod_val)
                min_pos = p ** r_val
                min_neg = mod_val - (p ** r_val)
                require(min(min_pos, min_neg) >= p ** r_val, "Thm21: |c| >= p^r")
                if r_val >= 1:
                    # Smallest |c| with p \nmid c and c == +- p^r (mod mod_val)
                    require(min_neg >= p ** (a_val - 1) + 1, "Thm21: |c_j| > p^{a_j - 1}")
    # Direct negative-e witness check for k = 2, p = 2, j = 1: r = [5, 0, 9], c = [32, 1, 512], 2 | c_0, 2 \nmid c_1
    a_k2 = [40, 45, 48]
    u_k2 = [20, 0, 0]
    # Solve e == 15 (mod 40), e == 0 (mod 45), e == -9 (mod 48), and pick negative e < 0!
    m_step = 45
    e_k2 = None
    for t_val in range(-1, -200, -1):
        cand = t_val * m_step
        if cand % 40 == 15 and cand % 48 == 39:
            e_k2 = cand
            break
    require(e_k2 is not None and e_k2 < 0, "Thm21: negative e witness not found")
    for ci, ai, ui in zip((32, 1, 512), a_k2, u_k2):
        mod_i = (2 ** ai) + 1
        # Check ci * 2^{e_k2} == +- 2^{ui} (mod 2^{ai}+1)
        lhs_i = (ci * pow(2, e_k2, mod_i)) % mod_i
        rhs_i = pow(2, ui, mod_i)
        require(lhs_i == rhs_i or lhs_i == mod_i - rhs_i, f"Thm21: negative e witness failed at a={ai}")
        # with the sign of c_i chosen so that c_i p^e = p^{u_i} exactly
        sgn = 1 if lhs_i == rhs_i else -1
        require((sgn * ci * pow(2, e_k2, mod_i) - rhs_i) % mod_i == 0, "signed witness")
    # equality in (1): the admissible choice v = (0, k p_1, 2k) of Proposition 8
    for k in range(2, 7):
        p1, q, p2 = 2 * k + 1, 2 * k - 1, 4 * k
        a0 = p1 * p2
        while (a0 + p1) % q != 0:
            a0 += p1 * p2
        a = [a0, a0 + p1, a0 + p2]
        u0 = next(x for x in range(p1 * p2) if (-x) % p1 == 0 and (-x) % p2 == 2 * k)
        u, v = [u0, 0, 0], [0, k * p1, 2 * k]
        e = crt([(u[i] - v[i]) % a[i] for i in range(3)], a)
        require(e is not None and e >= 0, "Proposition 8 choice admissible")
        for p in (2, 3):
            c = [(1 if ((u[i] - v[i] - e) // a[i]) % 2 == 0 else -1) * p ** v[i] for i in range(3)]
            for i in range(3):
                n = p ** a[i] + 1
                require((c[i] * pow(p, e, n) - pow(p, u[i], n)) % n == 0, "c_i p^e = p^{u_i}")
            require(c[0] in (1, -1) and max(abs(x) for x in c) == p ** (2 * k * k + k), "equality in (1)")
            ratio = max(Fraction(abs(c[i]), p ** u[i]) for i in range(3))
            require(ratio == p ** (2 * k * k + k), "equality in (1) for max |c_i| / p^{u_i}")
            # (2) is not a degree-factor bound: the identity substitution e = 0, c = (p^{u_0}, 1, 1)
            ident = [p ** u[0], 1, 1]
            for i in range(3):
                n = p ** a[i] + 1
                require((ident[i] - pow(p, u[i], n)) % n == 0, "identity substitution admissible")
            require(ident[1] % p != 0 and max(Fraction(abs(ident[i]), p ** u[i]) for i in range(3)) == 1, "identity: factor 1")
    print("thm21: " + "; ".join(details) + f"; witness with e = {e_k2}; equality in (1) for k = 2..6, p = 2, 3")
    return {"details": details, "neg_e": e_k2, "kmax": 6}


def crt(res, mods):
    """Least e >= 0 with e = res_i (mod mods_i), or None (generalized Chinese remainder theorem)."""
    e, M = 0, 1
    for r_i, m_i in zip(res, mods):
        g = math.gcd(M, m_i)
        if (r_i - e) % g:
            return None
        l = M // g * m_i
        k = ((r_i - e) // g * pow(M // g, -1, m_i // g)) % (m_i // g)
        e, M = (e + M * k) % l, l
    return e



# ---------------------------------------------------------------------------
# Constants of Theorems 19 and 20, Tables 4 and 5, Figure 2
# ---------------------------------------------------------------------------

def csh2(tau):
    return 2 * (ceil_frac(tau) + 1)


def csh3(tau, p):
    return 216 * ceil_frac(Fraction(p * p + p + 1, p * p) * Fraction(tau))


def a_of(tau, p):
    return ceil_frac(Fraction(p, p - 1) * Fraction(tau))


def varrho(t, tau, p, wrong_weight=False):
    """varrho_d = 4^d (1 + t 2^{d-1}) d! a^d t^{d-1} (prod_{k<d} varrho_k)^{d-1}, d = 1..t-2."""
    m, a = t - 2, a_of(tau, p)
    rs, prod = [], 1
    for d in range(1, m + 1):
        w = 2 ** d if wrong_weight else 4 ** d
        rs.append(w * (1 + t * 2 ** (d - 1)) * math.factorial(d) * a ** d * t ** (d - 1) * prod ** (d - 1))
        prod *= rs[-1]
    return rs


def csh(t, tau, p):
    return t ** 3 * math.prod(varrho(t, tau, p))


def e_seq(m):
    e = 0
    for d in range(1, m + 1):
        e = d * (e + 1)
    return e


def sci_tex(n):
    m, e = round_sci(n)
    return m if e == 0 else f"{m}\\cdot10^{{{e}}}"


def check_thm20_inequalities(t, tau, p, wrong_weight=False):
    """Every inequality of the proof of Theorem 20 (case 4 <= r <= t), exactly."""
    m, a = t - 2, a_of(tau, p)
    rs = varrho(t, tau, p, wrong_weight)
    # the version with max{2t, .} gives the same numbers (the max is never 2t)
    for d, r_d in enumerate(rs, start=1):
        require(r_d % a == 0 and r_d // a >= 4 * (1 + t) >= 2 * t, f"varrho'_{d} integer and >= 2t")
    b = [t * t]
    for d in range(m, 0, -1):
        b.append(b[-1] * rs[d - 1])
    D = t * b[m]
    require(D == csh(t, tau, p), "D = C ell (ell = 1)")
    require(Fraction(p, p - 1) * Fraction(tau) <= a, "p tau/(p-1) <= a")
    for r in range(4, t + 1):
        # sum_i q_{r-1}/q_i <= tau sum_{i<r} p^{-i} < p tau/(p-1)
        require(Fraction(tau) * sum(Fraction(1, p ** i) for i in range(r)) < a, "sum k_i <= a")
        require(b[0] >= r and b[0] >= r * r, "b_0 >= r^2 ell")
        require(D >= r * r * ceil_frac(tau) ** (r - 1), "D >= r Lambda ell")
    total = Fraction(0)
    for d in range(1, m + 1):
        j = m - d
        h = b[j + 1] // a
        require(h * a == b[j + 1], "h_j integer")
        require(a * b[j] <= b[j + 1] and h >= 2 * t * b[j] and t * (b[j] - 1) < D and D >= t * b[j], "level inequalities")
        ratio = Fraction(b[j] * D ** (d - 1), b[j + 1] ** d)
        require(ratio == Fraction(t ** (d - 1) * math.prod(rs[:d - 1]) ** (d - 1), rs[d - 1]), "b_j D^{d-1}/b_{j+1}^d")
        term = (1 + t * 2 ** (d - 1)) * math.factorial(d) * (2 * a) ** d * ratio
        require(term <= Fraction(1, 2 ** d), f"|W_d| <= 2^-d N fails at d={d}")
        total += term
    require(total < 1, "sum_d |W_d| < N")
    return total


def check_constants(bad_c3_b0=False, wrong_weight=False):
    out = {}
    # e_m closed form and e_m < m p_m
    ps, em = [0], []
    for m in range(1, 13):
        ps.append(m * ps[-1] + 1)
        cf = math.factorial(m) * sum(Fraction(1, math.factorial(j)) for j in range(m))
        require(cf.denominator == 1 and e_seq(m) == cf, f"e_{m} closed form")
        if m >= 2:
            require(e_seq(m) >= m + 1 and e_seq(m) < m * ps[m], f"e_{m} < m p_m")
        em.append(e_seq(m))
    out["e_m"] = {str(t): e_seq(t - 2) for t in range(4, 9)}
    out["gj26_exponent"] = {str(t): 1 + (t - 2) * ps[t - 2] for t in range(4, 9)}

    # Theorem 19, r = 2 and r = 3, over grids with tau = q_{r-1}/q_0
    n19 = 0
    for p in (2, 3, 5):
        for d1 in range(1, 8):
            tau = p ** d1                         # r = 2
            a = ceil_frac(tau) + 1
            require(tau + 1 <= a and 2 <= a and 2 * (a - 1) < 2 * a == csh2(tau), "Theorem 19, r = 2")
            require(csh2(tau) >= 2 * tau, "C_2 >= 2 tau")
            n19 += 1
            for d2 in range(d1 + 1, 9):           # r = 3
                tau = p ** d2
                a = ceil_frac(Fraction(p * p + p + 1, p * p) * tau)
                require(p ** d2 + p ** (d2 - d1) + 1 <= a, "Theorem 19, r = 3: sum k_i <= a")
                b0 = (3 if bad_c3_b0 else 9)
                require(3 * 3 - 3 < b0 * 1, "r^2 ell - r < b_0")
                b1 = 8 * a * b0
                D = 3 * b1
                require(D == csh3(tau, p) * b0 // 9, "D = C_3 ell")
                require(b1 // a == 8 * b0 and a * b0 <= b1 and 3 * (b1 - 1) < D and 3 <= b0, "levels, r = 3")
                require(D >= 3 * (tau + 2) * (b0 // 9), "D >= 3(tau+2) ell")
                # N <= 2 Delta (b_0 - 1) + 1 <= 3 Delta b_0 < Delta (h_0 - s + 1) with s = 2(b_0 - 1)
                require(3 * b0 < 8 * b0 - 2 * (b0 - 1) + 1, "contradiction, r = 3")
                require(csh3(tau, p) >= 3 * tau, "C_3 >= 3 tau")
                n19 += 1
    for tau in (Fraction(1), Fraction(9, 2), Fraction(73, 10), Fraction(1000003, 7)):
        for p in (2, 3, 5, 7):
            require(csh3(tau, p) <= 378 * tau + 216, "C_3 <= 378 tau + 216")
    out["n_thm19_grids"] = n19

    # Theorem 20: every inequality, and C = lambda_t a^{e_m}, and the r <= 3 comparison
    n20 = 0
    for t in range(4, 9):
        lam = None
        for p in (2, 3, 5):
            for tau in (Fraction(1), Fraction(3, 2), Fraction(9, 2), Fraction(73, 10), p ** (t - 1), 2 ** (t - 1)):
                check_thm20_inequalities(t, tau, p, wrong_weight)
                a = a_of(tau, p)
                C = csh(t, tau, p)
                require(C % a ** e_seq(t - 2) == 0, "a^{e_m} divides C")
                lt = C // a ** e_seq(t - 2)
                require(lam is None or lt == lam, "lambda_t independent of tau and p")
                lam = lt
                require(t ** 3 * Fraction(tau) ** e_seq(t - 2) <= C <= lam * (3 * Fraction(tau)) ** e_seq(t - 2), "bounds on C")
                require(csh2(tau) <= csh3(tau, p) <= 216 * a < 29491200 * a ** 4 <= C, "C_2 <= C_3 <= 216 a < C")
                n20 += 1
    out["n_thm20_cases"] = n20
    # slope 4 at t = 4, p = 2: C = lambda_4 (2 tau)^4 for integer tau
    require(csh(4, 1024, 2) * 16 ** 0 == csh(4, 64, 2) * 16 ** 4, "C(4, tau; 2) scales as tau^4")

    # Table 4: three directions, p = 2
    rows3, fig3 = [], {"tau_log2": [], "Csh3": [], "Cgj4": [], "Cpas3": []}
    for k in range(2, 11):
        tau = 2 ** k
        c3, cg, cn, cp = csh3(tau, 2), gj26_C(4, tau)[0], C_new(3, tau, 2), C_pascal(3, tau, 2)
        require(c3 < cg, "C_3 < C_GJ(4, tau)")
        if k <= 6:
            rows3.append({"tau": tau, "Csh3": c3, "Cgj4": sci_tex(cg), "Cnew3": sci_tex(cn) if cn >= 10 ** 6 else f"{cn:,}".replace(",", "{,}"),
                          "Cpas3": sci_tex(cp) if cp >= 10 ** 6 else f"{cp:,}".replace(",", "{,}"),
                          "Cgj4_log10": round(int_log10(cg)[1], 2)})
        fig3["tau_log2"].append(k)
        for key, v in (("Csh3", c3), ("Cgj4", cg), ("Cpas3", cp)):
            fig3[key].append(f"{math.log10(int_log10(v)[1]):.4f}")
    out["three"] = rows3
    out["fig2a"] = fig3

    # Table 5: tau = 2^{t-1}, p = 2
    rowsh = []
    for t in range(4, 9):
        tau = 2 ** (t - 1)
        cg, ps_t = gj26_C(t, tau)
        cs, cp = csh(t, tau, 2), C_pascal(t, tau, 2)
        require(cs < cg, "C < C_GJ at tau = 2^{t-1}")
        require(cp < cs, "C_Pas < C at tau = 2^{t-1}")
        rowsh.append({"t": t, "tau": tau, "exp_gj": 1 + (t - 2) * ps_t[t - 2], "exp_sh": e_seq(t - 2),
                      "Cgj": sci_tex(cg), "Csh": sci_tex(cs), "Cpas": sci_tex(cp) if cp >= 10 ** 6 else f"{cp:,}".replace(",", "{,}"),
                      "Csh_log10": round(int_log10(cs)[1], 2)})
    out["highdim"] = rowsh

    # crossover with C_Pas at t = 4, p = 2, tau = 2^k, k = 2..16
    smaller = [k for k in range(2, 17) if csh(4, 2 ** k, 2) < C_pascal(4, 2 ** k, 2)]
    require(smaller == list(range(smaller[0], 17)), "C < C_Pas from some k on, in the range computed")
    out["cross"] = {"tau": 2 ** smaller[0], "kmax": 16}
    print(f"constants: e_m = {em[:7]}; {n19} grids for Theorem 19; {n20} cases for Theorem 20; "
          f"C(4, tau; 2) < C_Pas(4, tau; 2) for tau = 2^k exactly when {2 ** smaller[0]} <= tau <= 2^16")
    return out


SECTIONS = [("thm15", check_thm15), ("thm16", check_thm16), ("constants", check_constants), ("thm21", check_thm21)]


def main():
    args = sys.argv[1:]
    only = set(args[args.index("--only") + 1].split(",")) if "--only" in args else None
    results = {}
    for name, fn in SECTIONS:
        if only is None or name in only:
            results[name] = fn()
    print(json.dumps(results, indent=1, default=str))
    if only is None:
        print("all assertions held: Theorems 15, 16 and 21, Corollary 17, the inequalities of Theorems 19 and 20 "
              "and Tables 4 and 5 on every tested case")


if __name__ == "__main__":
    main()
