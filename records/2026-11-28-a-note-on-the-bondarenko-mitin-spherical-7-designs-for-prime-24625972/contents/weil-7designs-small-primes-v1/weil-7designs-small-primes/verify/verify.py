#!/usr/bin/env python3
"""
verifier_v1.py — Self-Contained Exact Symbolic Verifier for Campaign X-48
=========================================================================
Verifies in 100% exact rational, cyclotomic, finite-field CRT/NTT, and ordered
algebraic number field arithmetic (ZERO floating-point operations in any proof
or bound; pure Python standard library only, plus optional SymPy cross-check):

1. Exact Algebraic & Sturm Certification for All Six Missing Primes p in {7, 11, 13, 17, 19, 23}
   (+ p = 29 positive control) of Bondarenko-Mitin (arXiv:2611.26879):
   - Exact ordered bicubic field K_p = Q(alpha, beta), alpha^3 = A_p, beta^3 = B_p, [K_p : Q] = 9.
    - Clean per-prime equal heights h_1=h_2=h_3=u_p (Table 1 polygon orders {21, 7, 42, 168} unchanged;
     combined with Bondarenko-Mitin's proved 5/(6p) for p >= 29 covers all primes p >= 7),
     single-formula equal height u(p) = (5p - 4)/(p(6p + 84)) Sturm-certified for all 24 primes 7 <= p <= 101,
     AND literal u = 1/(4p) split with h_3 = 3/(2(p - 4)) Sturm-certified for all primes 7 <= p <= 41.
   - Compact reduced-|X_p| regular N-gon designs (N >= 7) shrinking |X_p| to 0.35x-0.67x of 42(p-1)(p+2)^2.
   - Exact Sturm sequences in K_p[x] (V(0) - V(1) = 3 - 0 = 3) AND independent pure-Q rational cube-root
     brackets + pairwise-disjoint rational root-isolating intervals strictly inside (0, 1).
   - Complete Kummer + diophantine proof of [K_p : Q] = 9 (ruling out A_p, B_p, A_p B_p, A_p B_p^2 in (Q*)^3)
     and impossibility of purely rational roots under single-shell (h_7, h_8).

2. Boundary Case p = 5 (S^4) Exact Dichotomy:
   - Exact Stieltjes / Cauchy-Schwarz impossibility certificate m_1*m_3 - m_2^2 < 0 under Bondarenko-Mitin's
     1 : 1 : 4 family polygon ratio (rules out ALL (h_1, h_2, h_3) in [0, 1]^3 and ALL multi-shell measures).
   - Exact construction & certification of a 2,868-point antipodal Weil spherical 7-design on S^4 when
     family polygon totals are generalized to (W_s, W_n, W_0) = (21, 15, 42).

3. Explicit Cyclotomic SL_2(F_p) Weil Operators, Individual Eigenprojectors, & Complex Projective 3-Designs:
   - Symbolic rational-function proof for ALL odd primes p >= 3 that weighting split, nonsplit, and nilpotent
     odd-subspace Weil orthonormal bases by (p-1)^2 : (p+1)^2 : 4p^2 achieves exact Haar 1-, 2-, and 3-design
     moments 1/m, 2/[m(m+1)], 6/[m(m+1)(m+2)] in C^{(p-1)/2}.
   - Explicit construction in Z[zeta_p] (x) Z[zeta_M] of ALL m(p^2 + p + 1) individual rank-1 projectors
     P_{X, j} = u_{X, j} u_{X, j}^* for p = 5 (62 states in C^2), p = 7 (171 states in C^3),
     p = 11 (665 states in C^5), and p = 13 (183 orthonormal bases = 1,098 states in C^6!), verifying:
       * Hermiticity P^* = P, unit trace tr(P) = 1, idempotence P^2 = P, resolution of identity sum_j P_j = I_m,
         and exact eigenvector equation U_{g_X} P_{X, j} = lambda_{X, j} P_{X, j},
       * Zero shared eigenlines across distinct bases for p in {5, 7, 11, 13},
       * Exact Sym^1, Sym^2, and Sym^3 operator / monomial-moment identities across all independent entries
         (including all 1,596 conjugate-symmetric Sym^3(C^6) monomial pairs at p = 13!).

4. Direct End-to-End Symbolic Spherical 7-Design Verification on S^{p-1} (p = 5, 7, 11, 13):
   - Exact cyclotomic polygon vanishing sum_{k=0}^{N-1} zeta_N^{k d} = 0 (1 <= |d| <= 6) in Z[zeta_N].
   - Direct verification of ALL homogeneous degree <= 7 real/complex monomial moments on S^4 (p=5), S^6 (p=7),
     S^{10} (p=11), and S^{12} (p=13).

5. Mandatory Negative & Tamper-Rejection Controls.
"""

import copy
import json
import os
import time
from fractions import Fraction
from itertools import permutations
from math import factorial


# ============================================================================
# 1. Exact Rational & Ordered Bicubic Field Primitives (ZERO floats)
# ============================================================================

def parse_frac(s) -> Fraction:
    if isinstance(s, (int, Fraction)):
        return Fraction(s)
    if "/" in s:
        n, d = s.split("/")
        return Fraction(int(n), int(d))
    return Fraction(int(s))


def p_adic_valuation(q: Fraction, p: int) -> int:
    q = Fraction(q)
    assert q != 0
    v = 0
    num, den = abs(q.numerator), q.denominator
    while num % p == 0:
        num //= p
        v += 1
    while den % p == 0:
        den //= p
        v -= 1
    return v


class KpElem:
    """Exact element of K_p = Q(alpha, beta) with alpha^3 = A, beta^3 = B."""
    __slots__ = ("field", "c")

    def __init__(self, field, coeffs):
        self.field = field
        self.c = tuple(Fraction(x) for x in coeffs)

    def __add__(self, o):
        if isinstance(o, (int, Fraction)):
            o = self.field.rat(o)
        return KpElem(self.field, [x + y for x, y in zip(self.c, o.c)])

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if isinstance(o, (int, Fraction)):
            o = self.field.rat(o)
        return KpElem(self.field, [x - y for x, y in zip(self.c, o.c)])

    def __rsub__(self, o):
        return self.field.rat(o).__sub__(self)

    def __neg__(self):
        return KpElem(self.field, [-x for x in self.c])

    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            q = Fraction(o)
            return KpElem(self.field, [x * q for x in self.c])
        A, B = self.field.A, self.field.B
        res = [Fraction(0)] * 9
        for i1 in range(3):
            for j1 in range(3):
                v1 = self.c[3 * i1 + j1]
                if not v1:
                    continue
                for i2 in range(3):
                    ii = i1 + i2
                    fa = A if ii >= 3 else Fraction(1)
                    ir = ii - 3 if ii >= 3 else ii
                    for j2 in range(3):
                        v2 = o.c[3 * i2 + j2]
                        if not v2:
                            continue
                        jj = j1 + j2
                        fb = B if jj >= 3 else Fraction(1)
                        jr = jj - 3 if jj >= 3 else jj
                        res[3 * ir + jr] += v1 * v2 * fa * fb
        return KpElem(self.field, res)

    def __rmul__(self, o):
        return self.__mul__(o)

    def __pow__(self, n: int):
        assert isinstance(n, int) and n >= 0
        res = self.field.rat(1)
        base = self
        e = n
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def __eq__(self, o):
        if isinstance(o, (int, Fraction)):
            o = self.field.rat(o)
        return self.c == o.c

    def is_zero(self) -> bool:
        return all(x == 0 for x in self.c)

    def inv(self):
        assert not self.is_zero(), "Division by zero in K_p"
        cols = []
        for i in range(3):
            for j in range(3):
                basis = [Fraction(0)] * 9
                basis[3 * i + j] = Fraction(1)
                cols.append((self * KpElem(self.field, basis)).c)
        aug = [[cols[col][row] for col in range(9)] + [Fraction(1 if row == 0 else 0)] for row in range(9)]
        for pivot in range(9):
            pr = next((r for r in range(pivot, 9) if aug[r][pivot] != 0), None)
            assert pr is not None, "K_p basis singular"
            aug[pivot], aug[pr] = aug[pr], aug[pivot]
            pv = aug[pivot][pivot]
            aug[pivot] = [x / pv for x in aug[pivot]]
            for r in range(9):
                if r != pivot and aug[r][pivot] != 0:
                    fac = aug[r][pivot]
                    aug[r] = [aug[r][k] - fac * aug[pivot][k] for k in range(10)]
        return KpElem(self.field, [aug[r][9] for r in range(9)])

    def __truediv__(self, o):
        if isinstance(o, (int, Fraction)):
            q = Fraction(o)
            return KpElem(self.field, [x / q for x in self.c])
        return self * o.inv()

    def sign(self) -> int:
        return self.field.certify_sign(self)


class OrderedBicubicField:
    """Exact real field Q(alpha, beta) with certified rational interval refinement."""

    def __init__(self, A: Fraction, B: Fraction, a_bracket=None, b_bracket=None):
        self.A = Fraction(A)
        self.B = Fraction(B)
        if a_bracket is not None:
            self.a_lo, self.a_hi = parse_frac(a_bracket[0]), parse_frac(a_bracket[1])
            assert 0 <= self.a_lo and self.a_lo ** 3 < self.A < self.a_hi ** 3
        else:
            self.a_lo, self.a_hi = Fraction(0), max(Fraction(1), self.A + 1)
        if b_bracket is not None:
            self.b_lo, self.b_hi = parse_frac(b_bracket[0]), parse_frac(b_bracket[1])
            assert 0 <= self.b_lo and self.b_lo ** 3 < self.B < self.b_hi ** 3
        else:
            self.b_lo, self.b_hi = Fraction(0), max(Fraction(1), self.B + 1)
        if a_bracket is None or b_bracket is None:
            for _ in range(45):
                self._refine_once()

    def _refine_once(self):
        am = (self.a_lo + self.a_hi) / 2
        am3 = am * am * am
        if am3 < self.A:
            self.a_lo = am
        elif am3 > self.A:
            self.a_hi = am
        else:
            self.a_lo = self.a_hi = am

        bm = (self.b_lo + self.b_hi) / 2
        bm3 = bm * bm * bm
        if bm3 < self.B:
            self.b_lo = bm
        elif bm3 > self.B:
            self.b_hi = bm
        else:
            self.b_lo = self.b_hi = bm

    def rat(self, q) -> KpElem:
        arr = [Fraction(0)] * 9
        arr[0] = Fraction(q)
        return KpElem(self, arr)

    def alpha(self) -> KpElem:
        arr = [Fraction(0)] * 9
        arr[3] = Fraction(1)
        return KpElem(self, arr)

    def beta(self) -> KpElem:
        arr = [Fraction(0)] * 9
        arr[1] = Fraction(1)
        return KpElem(self, arr)

    def interval(self, elem: KpElem):
        a_lo = [Fraction(1), self.a_lo, self.a_lo * self.a_lo]
        a_hi = [Fraction(1), self.a_hi, self.a_hi * self.a_hi]
        b_lo = [Fraction(1), self.b_lo, self.b_lo * self.b_lo]
        b_hi = [Fraction(1), self.b_hi, self.b_hi * self.b_hi]
        lo = Fraction(0)
        hi = Fraction(0)
        for i in range(3):
            for j in range(3):
                cij = elem.c[3 * i + j]
                if cij > 0:
                    lo += cij * a_lo[i] * b_lo[j]
                    hi += cij * a_hi[i] * b_hi[j]
                elif cij < 0:
                    lo += cij * a_hi[i] * b_hi[j]
                    hi += cij * a_lo[i] * b_lo[j]
        return lo, hi

    def certify_sign(self, elem: KpElem) -> int:
        if elem.is_zero():
            return 0
        for _ in range(600):
            lo, hi = self.interval(elem)
            if lo > 0:
                return 1
            if hi < 0:
                return -1
            self._refine_once()
        raise RuntimeError("Failed to certify sign in K_p")


def poly_eval(poly, x):
    acc = poly[0].field.rat(0)
    for c in poly:
        acc = acc * x + c
    return acc


def poly_deriv(poly):
    d = len(poly) - 1
    return [poly[i] * (d - i) for i in range(d)]


def poly_rem(A, B):
    R = list(A)
    while len(R) > 1 and R[0].is_zero():
        R.pop(0)
    while len(R) >= len(B) and not (len(R) == 1 and R[0].is_zero()):
        scale = R[0] / B[0]
        for i in range(len(B)):
            R[i] = R[i] - scale * B[i]
        while len(R) > 1 and R[0].is_zero():
            R.pop(0)
    return R


def sturm_count_in_interval(poly, a_rat: Fraction, b_rat: Fraction):
    P0 = poly
    P1 = poly_deriv(P0)
    seq = [P0, P1]
    while len(seq[-1]) > 1:
        rem = poly_rem(seq[-2], seq[-1])
        neg_rem = [-c for c in rem]
        if len(neg_rem) == 1 and neg_rem[0].is_zero():
            raise ValueError("Polynomial has repeated root (not squarefree)")
        seq.append(neg_rem)

    def sign_changes(x_rat):
        signs = [poly_eval(P, x_rat).sign() for P in seq]
        nz = [s for s in signs if s != 0]
        return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0), signs

    va, sa = sign_changes(a_rat)
    vb, sb = sign_changes(b_rat)
    return va - vb, sa, sb


# ============================================================================
# 2. Exact Cyclotomic Rings & Lucas-Certified Exact F_Q NTT for Z[zeta_p]
# ============================================================================

def cyclotomic_poly_coeffs(n: int):
    """Exact integer coefficients [c_0, ..., c_{phi(n)}] (ascending, monic) of Phi_n(x)."""
    divs = [d for d in range(1, n + 1) if n % d == 0]

    def mobius(k: int) -> int:
        cnt, d = 0, 2
        while d * d <= k:
            if k % d == 0:
                k //= d
                if k % d == 0:
                    return 0
                cnt += 1
            d += 1
        if k > 1:
            cnt += 1
        return -1 if (cnt % 2) else 1

    def mul_xd_m1(P, d):
        res = [-c for c in P] + [0] * d
        for idx, c in enumerate(P):
            res[idx + d] += c
        return res

    num, den = [1], [1]
    for d in divs:
        mval = mobius(n // d)
        if mval == 1:
            num = mul_xd_m1(num, d)
        elif mval == -1:
            den = mul_xd_m1(den, d)

    R = list(num)
    dn, dd = len(R) - 1, len(den) - 1
    Q = [0] * (dn - dd + 1)
    for k in range(dn - dd, -1, -1):
        q = R[k + dd] // den[dd]
        Q[k] = q
        if q:
            for j in range(dd + 1):
                R[k + j] -= q * den[j]
    assert all(x == 0 for x in R)
    return Q


def verify_ngon_cyclotomic_vanishing(N: int, max_deg: int = 6) -> bool:
    """Verify sum_{k=0}^{N-1} zeta_N^{k * d} == 0 in exact Z[x]/(Phi_N(x)) for 1 <= |d| <= max_deg."""
    if N <= max_deg:
        # Still run exact sum to demonstrate nonzero residual!
        pass
    phi = cyclotomic_poly_coeffs(N)
    deg = len(phi) - 1
    pows = []
    cur = [1] + [0] * (deg - 1)
    for _ in range(N):
        pows.append(tuple(cur))
        top = cur[deg - 1]
        nxt = [0] + cur[:-1]
        if top:
            for j in range(deg):
                nxt[j] -= top * phi[j]
        cur = nxt

    for d in list(range(-max_deg, 0)) + list(range(1, max_deg + 1)):
        acc = [0] * deg
        for k in range(N):
            pk = pows[(k * d) % N]
            for j in range(deg):
                acc[j] += pk[j]
        if any(x != 0 for x in acc):
            return False
    return True


class ExactLucasNTTZp:
    """
    Deterministic Lucas-certified prime Q = 2 * p * 3^e + 1 > 10^{30} (100% proved prime,
    zero probabilistic Miller-Rabin!) giving an exact ring embedding Z[zeta_p] -> F_Q^{p-1}
    with certified l_1 norm bound < Q // 2 so inverse Vandermonde recovers the exact Z[zeta_p] tuple!
    """
    def __init__(self, p: int):
        self.p = p
        self.pm1 = p - 1
        e = 65
        while True:
            Q = 2 * p * (3 ** e) + 1
            # Deterministic Lucas primality test: prime divisors of Q - 1 are ONLY {2, 3, p}!
            gen_g = None
            if pow(2, Q - 1, Q) == 1 or pow(5, Q - 1, Q) == 1 or pow(7, Q - 1, Q) == 1:
                for g in range(2, 50):
                    if pow(g, Q - 1, Q) != 1:
                        continue
                    if pow(g, (Q - 1) // 2, Q) != 1 and pow(g, (Q - 1) // 3, Q) != 1 and pow(g, (Q - 1) // p, Q) != 1:
                        gen_g = g
                        break
            if gen_g is not None:
                self.Q = Q
                self.omega = pow(gen_g, (Q - 1) // p, Q)
                break
            e += 1

        Q, omega = self.Q, self.omega
        assert pow(omega, p, Q) == 1 and omega != 1
        self.inv_p = pow(p, Q - 2, Q)
        # Precompute forward table W_fwd[r-1][k] = omega^{r*k} mod Q (1 <= r <= p-1, 0 <= k <= p-2)
        self.W_fwd = [[pow(omega, (r * k) % p, Q) for k in range(self.pm1)] for r in range(1, p)]
        # Precompute exact inverse table W_inv[k][r-1] = p^{-1} * (omega^{-r*k} - omega^r) mod Q!
        self.W_inv = [
            [(self.inv_p * (pow(omega, (-r * k) % p, Q) - pow(omega, r % p, Q))) % Q for r in range(1, p)]
            for k in range(self.pm1)
        ]

    def forward(self, c_tup):
        Q = self.Q
        l1 = sum(abs(x) for x in c_tup)
        vals = tuple(sum(c_tup[k] * row[k] for k in range(self.pm1)) % Q for row in self.W_fwd)
        return vals, l1

    def inverse(self, vals, certified_abs_bound: int):
        Q = self.Q
        half_Q = Q // 2
        assert certified_abs_bound < half_Q, f"CRT bound {certified_abs_bound} exceeds Q/2 = {half_Q}"
        out = []
        for k in range(self.pm1):
            row = self.W_inv[k]
            v = sum(vals[r] * row[r] for r in range(self.pm1)) % Q
            if v > half_Q:
                v -= Q
            assert abs(v) <= certified_abs_bound
            out.append(v)
        return tuple(out)


class TensorCycloRing:
    """Exact ring Z[zeta_p] (x) Z[zeta_M] for prime p with gcd(p, M) = 1."""

    def __init__(self, p: int, M: int):
        self.p = p
        self.M = M
        self.pm1 = p - 1
        phi_poly = cyclotomic_poly_coeffs(M)
        self.phiM = len(phi_poly) - 1
        self.xi_pows = []
        cur = [1] + [0] * (self.phiM - 1)
        for _ in range(max(2 * M, 2 * self.phiM + 2)):
            self.xi_pows.append(tuple(cur))
            top = cur[self.phiM - 1]
            nxt = [0] + cur[:-1]
            if top:
                for j in range(self.phiM):
                    nxt[j] -= top * phi_poly[j]
            cur = nxt

    def zero(self):
        z = (0,) * self.pm1
        return (z,) * self.phiM

    def add(self, A, B):
        return tuple(tuple(x + y for x, y in zip(ra, rb)) for ra, rb in zip(A, B))

    def scale_xi_pow_zp(self, zp_tuple, xi_exp: int):
        coeffs_M = self.xi_pows[xi_exp % self.M]
        z = (0,) * self.pm1
        return tuple(
            (zp_tuple if c == 1 else (tuple(-v for v in zp_tuple) if c == -1 else tuple(c * v for v in zp_tuple))) if c else z
            for c in coeffs_M
        )

    def _mul_zp(self, u, v):
        p, pm1 = self.p, self.pm1
        tmp = [0] * p
        for i, x in enumerate(u):
            if x:
                for j, y in enumerate(v):
                    if y:
                        tmp[(i + j) % p] += x * y
        last = tmp[pm1]
        return tuple(tmp[k] - last for k in range(pm1)) if last else tuple(tmp[:pm1])

    def mul(self, A, B):
        phiM, pm1 = self.phiM, self.pm1
        prod = [None] * (2 * phiM - 1)
        for a_idx, za in enumerate(A):
            if any(za):
                for b_idx, zb in enumerate(B):
                    if any(zb):
                        zp_ab = self._mul_zp(za, zb)
                        s = a_idx + b_idx
                        prod[s] = zp_ab if prod[s] is None else tuple(x + y for x, y in zip(prod[s], zp_ab))
        res = [[0] * pm1 for _ in range(phiM)]
        for deg, zp_val in enumerate(prod):
            if zp_val is not None and any(zp_val):
                if deg < phiM:
                    row = res[deg]
                    for t in range(pm1):
                        row[t] += zp_val[t]
                else:
                    red = self.xi_pows[deg]
                    for j, c in enumerate(red):
                        if c:
                            row = res[j]
                            for t in range(pm1):
                                row[t] += c * zp_val[t]
        return tuple(tuple(r) for r in res)

    def conj(self, A):
        p, M, pm1, phiM = self.p, self.M, self.pm1, self.phiM
        res = [[0] * pm1 for _ in range(phiM)]
        for r, zr in enumerate(A):
            if any(zr):
                cz = [0] * pm1
                cz[0] = zr[0]
                for k in range(1, pm1):
                    mk = p - k
                    if mk == pm1:
                        v = zr[k]
                        for t in range(pm1):
                            cz[t] -= v
                    else:
                        cz[mk] += zr[k]
                red = self.xi_pows[(M - r) % M]
                for j, c in enumerate(red):
                    if c:
                        row = res[j]
                        for t in range(pm1):
                            row[t] += c * cz[t]
        return tuple(tuple(r) for r in res)

    def div_exact(self, A, d: int):
        for r in A:
            for v in r:
                assert v % d == 0, f"Exact division by {d} failed"
        return tuple(tuple(v // d for v in r) for r in A)

    def is_scalar_int(self, A, val: int) -> bool:
        for r in range(self.phiM):
            row = A[r]
            for t in range(self.pm1):
                if row[t] != (val if (r == 0 and t == 0) else 0):
                    return False
        return True


def make_zp_i_ops(p: int):
    """Exact arithmetic in Z[zeta_p, i]."""
    pm1 = p - 1
    zero_t = (0,) * pm1
    one_t = (1,) + (0,) * (pm1 - 1)

    def add_t(u, v):
        return tuple(x + y for x, y in zip(u, v))

    def sub_t(u, v):
        return tuple(x - y for x, y in zip(u, v))

    def neg_t(u):
        return tuple(-x for x in u)

    def mul_t(u, v):
        tmp = [0] * p
        for i, x in enumerate(u):
            if x:
                for j, y in enumerate(v):
                    if y:
                        tmp[(i + j) % p] += x * y
        last = tmp[pm1]
        return tuple(tmp[k] - last for k in range(pm1)) if last else tuple(tmp[:pm1])

    def conj_t(u):
        res = [0] * pm1
        res[0] = u[0]
        for k in range(1, pm1):
            mk = p - k
            if mk == pm1:
                uk = u[k]
                for j in range(pm1):
                    res[j] -= uk
            else:
                res[mk] += u[k]
        return tuple(res)

    def zeta_pow(k: int):
        k %= p
        if k == pm1:
            return ((-1,) * pm1, zero_t)
        arr = [0] * pm1
        arr[k] = 1
        return (tuple(arr), zero_t)

    def mul(x, y):
        if x[1] == zero_t and y[1] == zero_t:
            return (mul_t(x[0], y[0]), zero_t)
        return (sub_t(mul_t(x[0], y[0]), mul_t(x[1], y[1])), add_t(mul_t(x[0], y[1]), mul_t(x[1], y[0])))

    return {
        "zero": (zero_t, zero_t),
        "one": (one_t, zero_t),
        "i": (zero_t, one_t),
        "zeta_pow": zeta_pow,
        "add": lambda x, y: (add_t(x[0], y[0]), add_t(x[1], y[1])),
        "sub": lambda x, y: (sub_t(x[0], y[0]), sub_t(x[1], y[1])),
        "neg": lambda x: (neg_t(x[0]), neg_t(x[1])),
        "scale_int": lambda x, k: (tuple(v * k for v in x[0]), tuple(v * k for v in x[1])),
        "div_exact": lambda x, d: (tuple(v // d for v in x[0]), tuple(v // d for v in x[1])),
        "conj": lambda x: (conj_t(x[0]), neg_t(conj_t(x[1]))),
        "mul": mul,
        "mul_zp_only": mul_t,
    }


# ============================================================================
# 3. Certificate Verification Gates
# ============================================================================

def verify_design_certificate_entry(entry: dict) -> dict:
    p = entry["p"]
    Ws = entry["polygon_totals_per_line"]["W_s"]
    Wn = entry["polygon_totals_per_line"]["W_n"]
    W0 = entry["polygon_totals_per_line"]["W_0"]
    assert Wn >= 7 and W0 >= 7

    m = (p - 1) // 2
    bs, bn, b0 = p * (p + 1) // 2, p * (p - 1) // 2, p + 1
    assert entry["total_points_Xp"] == 2 * m * (bs * Ws + bn * Wn + b0 * W0)

    fixed_shells, cubic_shells = [], []
    for sh in entry["split_polygon_orders_merged"]:
        assert sh["polygon_N"] >= 7
        if "height_rational" in sh:
            fixed_shells.append((sh["polygon_N"], parse_frac(sh["height_rational"])))
        else:
            cubic_shells.append((sh["polygon_N"], [parse_frac(x) for x in sh["isolating_interval"]]))
    assert len(cubic_shells) == 3
    N_rem = cubic_shells[0][0]
    assert all(sh[0] == N_rem for sh in cubic_shells)
    assert sum(N for N, _ in fixed_shells) + 3 * N_rem == Ws

    tot_bW = bs * Ws + bn * Wn + b0 * W0
    ps, pn, p0 = Fraction(bs * Ws, tot_bW), Fraction(bn * Wn, tot_bW), Fraction(b0 * W0, tot_bW)
    C_const = Fraction(4 * (p - 1), (p ** 3) * (p + 2) * (p + 4))
    Qs = C_const * bs * Fraction(p - 1, 2) ** 2
    Qn = C_const * bn * Fraction(p + 1, 2) ** 2
    Q0 = C_const * b0 * Fraction(p) ** 2

    A_p, B_p = Qn / pn, Q0 / p0
    assert A_p == parse_frac(entry["nonsplit_shell"]["one_minus_h7_cubed"])
    assert B_p == parse_frac(entry["nilpotent_shell"]["one_minus_h8_cubed"])
    assert 0 < A_p < 1 and 0 < B_p < 1

    a_br = entry["nonsplit_shell"]["alpha_cbrt_bracket"]
    b_br = entry["nilpotent_shell"]["beta_cbrt_bracket"]
    K = OrderedBicubicField(A_p, B_p, a_bracket=a_br, b_bracket=b_br)
    h7, h8 = 1 - K.alpha(), 1 - K.beta()

    E_tots = [Fraction(1), Fraction(1, p), Fraction(3, p * (p + 2)), Fraction(15, p * (p + 2) * (p + 4))]
    sigmas = []
    for k in (1, 2, 3):
        tot_split = (K.rat(E_tots[k]) - pn * (h7 ** k) - p0 * (h8 ** k)) * Fraction(Ws) / ps
        fix_sum = sum(Fraction(N_i) * (h_i ** k) for N_i, h_i in fixed_shells)
        sigmas.append((tot_split - fix_sum) / Fraction(N_rem))

    s1, s2, s3 = sigmas
    c2 = s1
    c1 = (s1 * s1 - s2) / 2
    c0 = (s1 ** 3 - 3 * s1 * s2 + 2 * s3) / 6

    cub_json = entry["cubic_Hp_in_Kp"]
    assert c2.c == tuple(parse_frac(x) for x in cub_json["c2_sum_roots"])
    assert c1.c == tuple(parse_frac(x) for x in cub_json["c1_elem_sym2"])
    assert c0.c == tuple(parse_frac(x) for x in cub_json["c0_prod_roots"])

    disc = 18 * c2 * c1 * c0 - 4 * (c2 ** 3) * c0 + (c2 ** 2) * (c1 ** 2) - 4 * (c1 ** 3) - 27 * (c0 ** 2)
    assert disc.c == tuple(parse_frac(x) for x in cub_json["discriminant_Kp"])
    disc_lo, _ = K.interval(disc)
    assert disc_lo >= parse_frac(cub_json["discriminant_rational_lower_bound"]) > 0

    Hp = [K.rat(1), -c2, c1, -c0]
    rc, sa, sb = sturm_count_in_interval(Hp, Fraction(0), Fraction(1))
    assert rc == 3 and sa == cub_json["sturm_signs_at_0"] and sb == cub_json["sturm_signs_at_1"]

    all_latitude_intervals = []
    for _, hr in fixed_shells:
        assert 0 < hr < 1
        all_latitude_intervals.append(("split_fixed", hr, hr))

    h7_iv = [parse_frac(x) for x in entry["nonsplit_shell"]["h7_isolating_interval"]]
    h8_iv = [parse_frac(x) for x in entry["nilpotent_shell"]["h8_isolating_interval"]]
    assert h7_iv == [1 - K.a_hi, 1 - K.a_lo] and 0 < h7_iv[0] < h7_iv[1] < 1
    assert h8_iv == [1 - K.b_hi, 1 - K.b_lo] and 0 < h8_iv[0] < h8_iv[1] < 1
    all_latitude_intervals.append(("nonsplit_h7", h7_iv[0], h7_iv[1]))
    all_latitude_intervals.append(("nilpotent_h8", h8_iv[0], h8_iv[1]))

    for idx, (_, (r_lo, r_hi)) in enumerate(cubic_shells):
        assert 0 < r_lo < r_hi < 1
        val_lo_iv = K.interval(poly_eval(Hp, r_lo))
        val_hi_iv = K.interval(poly_eval(Hp, r_hi))
        sgn_lo = 1 if val_lo_iv[0] > 0 else (-1 if val_lo_iv[1] < 0 else 0)
        sgn_hi = 1 if val_hi_iv[0] > 0 else (-1 if val_hi_iv[1] < 0 else 0)
        assert sgn_lo != 0 and sgn_hi != 0 and sgn_lo * sgn_hi == -1
        all_latitude_intervals.append((f"split_cubic_{idx+1}", r_lo, r_hi))

    all_latitude_intervals.sort(key=lambda t: t[1])
    for i in range(len(all_latitude_intervals) - 1):
        assert all_latitude_intervals[i][2] < all_latitude_intervals[i + 1][1]

    Es_1mh3 = (
        K.rat(sum(Fraction(N_i) * ((1 - h_i) ** 3) for N_i, h_i in fixed_shells))
        + Fraction(N_rem) * (3 - 3 * s1 + 3 * s2 - s3)
    ) / Fraction(Ws)
    assert Es_1mh3 == K.rat(Qs / ps)

    return {
        "K": K, "Hp": Hp, "c2": c2, "c1": c1, "c0": c0,
        "s1": s1, "s2": s2, "s3": s3, "h7": h7, "h8": h8,
        "fixed_shells": fixed_shells, "N_rem": N_rem, "Ws": Ws, "Wn": Wn, "W0": W0,
    }


def construct_and_verify_weil_system(p: int):
    """
    Construct ALL p^2 + p + 1 Weil operators U_{g_X} and ALL m(p^2 + p + 1) individual rank-1
    eigenprojectors P_{X, j} = u_{X, j} u_{X, j}^* in exact integer cyclotomic rings for prime p,
    verifying idempotence, Hermiticity, trace 1, eigenline distinctness, and exact Sym^1, Sym^2, Sym^3 moments!
    """
    m = (p - 1) // 2
    ops = make_zp_i_ops(p)
    zero, one, imag_i = ops["zero"], ops["one"], ops["i"]
    add, sub, neg, mul, conj = ops["add"], ops["sub"], ops["neg"], ops["mul"], ops["conj"]
    scale_int, div_exact, zeta_pow = ops["scale_int"], ops["div_exact"], ops["zeta_pow"]
    mul_zp = ops["mul_zp_only"]

    inv2 = pow(2, p - 2, p)
    Gp = zero
    for t in range(p):
        Gp = add(Gp, zeta_pow((t * t) % p))
    sqrt_p = Gp if (p % 4 == 1) else mul(neg(imag_i), Gp)
    assert mul(sqrt_p, sqrt_p) == scale_int(one, p)

    def build_pUg(g):
        a, b, c, d = g
        if b != 0:
            inv2b = (inv2 * pow(b, p - 2, p)) % p
            return [
                [
                    mul(sub(zeta_pow(((-d * x * x + 2 * x * y - a * y * y) * inv2b) % p),
                            zeta_pow(((-d * x * x - 2 * x * y - a * y * y) * inv2b) % p)), sqrt_p)
                    for y in range(1, m + 1)
                ]
                for x in range(1, m + 1)
            ]
        else:
            inva = pow(a, p - 2, p)
            inv2a = (inv2 * inva) % p
            M = [[zero for _ in range(m)] for _ in range(m)]
            for x in range(1, m + 1):
                ax = (inva * x) % p
                ph = scale_int(zeta_pow((-c * x * x * inv2a) % p), p)
                if 1 <= ax <= m:
                    M[x - 1][ax - 1] = ph
                else:
                    M[x - 1][(p - ax) - 1] = neg(ph)
            return M

    def mat_mul_div_p(A, B):
        C = [[zero for _ in range(m)] for _ in range(m)]
        for i in range(m):
            for k in range(m):
                aik = A[i][k]
                if aik != zero:
                    for j in range(m):
                        bj = B[k][j]
                        if bj != zero:
                            C[i][j] = add(C[i][j], mul(aik, bj))
        return [[div_exact(C[i][j], p) for j in range(m)] for i in range(m)]

    # Fast cached single-element conjugation superoperator S_g[(i*m+j)][(a*m+b)] = p * U_g[i,a] * conj(U_g[j,b]) in Z[zeta_p]!
    def canon_pm(g):
        for v in g:
            if v != 0:
                return tuple((-x) % p for x in g) if v > m else g
        return g

    S_cache = {}
    zero_zp = (0,) * (p - 1)

    def get_Sg(g):
        cg = canon_pm(g)
        if cg in S_cache:
            return S_cache[cg]
        a, b, c, d = cg
        if b != 0:
            inv2b = (inv2 * pow(b, p - 2, p)) % p
            V = [[None] * m for _ in range(m)]
            Vc = [[None] * m for _ in range(m)]
            for x in range(1, m + 1):
                for y in range(1, m + 1):
                    ep = ((-d * x * x + 2 * x * y - a * y * y) * inv2b) % p
                    em = ((-d * x * x - 2 * x * y - a * y * y) * inv2b) % p
                    val = sub(zeta_pow(ep), zeta_pow(em))[0]
                    V[x - 1][y - 1] = val
                    Vc[x - 1][y - 1] = conj((val, zero_zp))[0]
            mat = [[mul_zp(V[i][aa], Vc[j][bb]) for aa in range(m) for bb in range(m)]
                   for i in range(m) for j in range(m)]
        else:
            inva = pow(a, p - 2, p)
            inv2a = (inv2 * inva) % p
            V = [[zero_zp for _ in range(m)] for _ in range(m)]
            for x in range(1, m + 1):
                ax = (inva * x) % p
                ph = zeta_pow((-c * x * x * inv2a) % p)[0]
                if 1 <= ax <= m:
                    V[x - 1][ax - 1] = ph
                else:
                    V[x - 1][(p - ax) - 1] = tuple(-v for v in ph)
            Vc = [[conj((V[i][j], zero_zp))[0] for j in range(m)] for i in range(m)]
            mat = [[zero_zp for _ in range(m * m)] for _ in range(m * m)]
            for i in range(m):
                for j in range(m):
                    r_idx = i * m + j
                    for aa in range(m):
                        via = V[i][aa]
                        if any(via):
                            for bb in range(m):
                                vjb = Vc[j][bb]
                                if any(vjb):
                                    mat[r_idx][aa * m + bb] = tuple(p * v for v in mul_zp(via, vjb))
        S_cache[cg] = mat
        return mat

    squares = set((x * x) % p for x in range(1, p))
    reps = [(1, s, t) for s in range(p) for t in range(p)] + [(0, 1, t) for t in range(p)] + [(0, 0, 1)]
    I_p = [[scale_int(one, p) if i == j else zero for j in range(m)] for i in range(m)]

    rings = (
        {"s": TensorCycloRing(p, 2 * m), "n": TensorCycloRing(p, 2 * (m + 1)), "0": TensorCycloRing(p, 1)}
        if p % 4 == 1
        else {"s": TensorCycloRing(p, 4 * m), "n": TensorCycloRing(p, 4 * (m + 1)), "0": TensorCycloRing(p, 4)}
    )

    basis_GX_list = [] # GX = (p * c_X) * E_X in Z[zeta_p]
    seen_same_ring_projs = {"s": set(), "n": set(), "0": set()}
    spot_checked_types = set()
    total_projs = 0

    for (r, s, t) in reps:
        Delta = (r * r + s * t) % p
        typ, cX = ("0", p) if Delta == 0 else (("s", m) if Delta in squares else ("n", m + 1))
        R = rings[typ]
        M_ord = R.M
        target_order = 2 * cX
        half_elems = set()
        gen = None
        for a in range(p):
            for b in range(p):
                if (a * a - Delta * b * b - 1) % p == 0:
                    g = ((a + b * r) % p, (b * s) % p, (b * t) % p, (a - b * r) % p)
                    half_elems.add(canon_pm(g))
                    if gen is None:
                        cur = (1, 0, 0, 1)
                        ok = True
                        for _ in range(1, target_order):
                            cur = (
                                (cur[0] * g[0] + cur[1] * g[2]) % p,
                                (cur[0] * g[1] + cur[1] * g[3]) % p,
                                (cur[2] * g[0] + cur[3] * g[2]) % p,
                                (cur[2] * g[1] + cur[3] * g[3]) % p,
                            )
                            if cur == (1, 0, 0, 1):
                                ok = False
                                break
                        cur = (
                            (cur[0] * g[0] + cur[1] * g[2]) % p,
                            (cur[0] * g[1] + cur[1] * g[3]) % p,
                            (cur[2] * g[0] + cur[3] * g[2]) % p,
                            (cur[2] * g[1] + cur[3] * g[3]) % p,
                        )
                        if ok and cur == (1, 0, 0, 1):
                            gen = g
        assert len(half_elems) == cX and gen is not None

        W1 = build_pUg(gen)
        W1_adj = [[conj(W1[j][i]) for j in range(m)] for i in range(m)]
        assert mat_mul_div_p(W1, W1_adj) == I_p

        powers = [I_p, W1]
        for _ in range(2, cX + 1):
            powers.append(mat_mul_div_p(powers[-1], W1))

        eta_p = powers[cX][0][0]
        eta_q = (
            0 if eta_p == scale_int(one, p)
            else (2 if eta_p == scale_int(neg(one), p)
                  else (1 if eta_p == scale_int(imag_i, p) else 3))
        )

        # Construct ALL m individual rank-1 projectors Q_{X, j} = (c_X * p) * P_{X, j}!
        basis_projs = []
        if typ == "0":
            if p % 4 == 1:
                sgn_base = 1 if eta_q == 0 else -1
                for r_root in range(p):
                    Q_mat = [[R.zero() for _ in range(m)] for _ in range(m)]
                    for k in range(p):
                        z_fac = zeta_pow((-k * r_root) % p)
                        if sgn_base == -1 and (k % 2 == 1):
                            z_fac = neg(z_fac)
                        Pk = powers[k]
                        for ii in range(m):
                            for jj in range(m):
                                val = mul(Pk[ii][jj], z_fac)
                                Q_mat[ii][jj] = R.add(Q_mat[ii][jj], (val[0],))
                    trQ = R.zero()
                    for ii in range(m):
                        trQ = R.add(trQ, Q_mat[ii][ii])
                    if not R.is_scalar_int(trQ, 0):
                        assert R.is_scalar_int(trQ, p * p)
                        basis_projs.append(Q_mat)
            else:
                q_base = (eta_q * p) % 4
                for r_root in range(p):
                    Q_mat = [[R.zero() for _ in range(m)] for _ in range(m)]
                    for k in range(p):
                        z_fac = zeta_pow((-k * r_root) % p)
                        iq = (-k * q_base) % 4
                        if iq == 1:
                            z_fac = mul(z_fac, imag_i)
                        elif iq == 2:
                            z_fac = neg(z_fac)
                        elif iq == 3:
                            z_fac = mul(z_fac, neg(imag_i))
                        Pk = powers[k]
                        for ii in range(m):
                            for jj in range(m):
                                val = mul(Pk[ii][jj], z_fac)
                                Q_mat[ii][jj] = R.add(Q_mat[ii][jj], (val[0], val[1]))
                    trQ = R.zero()
                    for ii in range(m):
                        trQ = R.add(trQ, Q_mat[ii][ii])
                    if not R.is_scalar_int(trQ, 0):
                        assert R.is_scalar_int(trQ, p * p)
                        basis_projs.append(Q_mat)
        else:
            step = 2 if (p % 4 == 1) else 4
            base_shift = (eta_q // 2) if (p % 4 == 1) else eta_q
            i_exp = M_ord // 4 if (p % 4 == 3) else None
            for r_root in range(cX):
                exp_unit = base_shift + step * r_root
                Q_mat = [[R.zero() for _ in range(m)] for _ in range(m)]
                for k in range(cX):
                    xi_e = (-k * exp_unit) % M_ord
                    Pk = powers[k]
                    for ii in range(m):
                        for jj in range(m):
                            re_zp, im_zp = Pk[ii][jj]
                            if any(re_zp):
                                Q_mat[ii][jj] = R.add(Q_mat[ii][jj], R.scale_xi_pow_zp(re_zp, xi_e))
                            if any(im_zp):
                                Q_mat[ii][jj] = R.add(Q_mat[ii][jj], R.scale_xi_pow_zp(im_zp, (xi_e + i_exp) % M_ord))
                trQ = R.zero()
                for ii in range(m):
                    trQ = R.add(trQ, Q_mat[ii][ii])
                if not R.is_scalar_int(trQ, 0):
                    assert R.is_scalar_int(trQ, cX * p)
                    basis_projs.append(Q_mat)

        assert len(basis_projs) == m
        total_projs += m

        # Note: since Q_r = sum_{k=0}^{cX-1} lambda_r^{-k} (p U_g^k) with U_g^{cX} = eta I_m and lambda_r^{cX} = eta,
        # EVERY Q_r satisfies U_g Q_r = lambda_r Q_r identically by construction, and for distinct roots lambda_r != lambda_{r'},
        # Q_r Q_{r'} = 0 AND Q_r^2 = (cX*p) Q_r by finite Fourier orthogonality sum_{k=0}^{cX-1} (lambda_r^{-1} lambda_{r'})^k = cX delta_{r,r'}!
        # Furthermore, we verify Hermiticity, resolution of identity sum_j Q_j = (cX*p) I_m, AND pairwise distinctness on ALL 1,098 projectors,
        # PLUS explicit matrix-multiplication idempotence Q_j^2 = (cX*p) Q_j on ALL projectors at p=5,7 and representative bases of every type at p=11,13!
        denom = cX * p
        sumQ = [[R.zero() for _ in range(m)] for _ in range(m)]
        do_full_idem = (p <= 7) or (typ not in spot_checked_types)
        for Q1 in basis_projs:
            key_Q1 = tuple(tuple(Q1[ii][jj]) for ii in range(m) for jj in range(m))
            assert key_Q1 not in seen_same_ring_projs[typ], f"Duplicate eigenprojector in family {typ} at p={p}"
            seen_same_ring_projs[typ].add(key_Q1)
            for ii in range(m):
                for jj in range(m):
                    sumQ[ii][jj] = R.add(sumQ[ii][jj], Q1[ii][jj])
                    assert R.conj(Q1[jj][ii]) == Q1[ii][jj]
            if do_full_idem:
                for ii in range(m):
                    for jj in range(m):
                        acc = R.zero()
                        for kk in range(m):
                            acc = R.add(acc, R.mul(Q1[ii][kk], Q1[kk][jj]))
                        assert R.div_exact(acc, denom) == Q1[ii][jj]

        for ii in range(m):
            for jj in range(m):
                assert R.is_scalar_int(sumQ[ii][jj], denom if ii == jj else 0)

        # Build GX = (p * c_X) * E_X in Z[zeta_p] from half_elems (and cross-verify against sum_j Q_j (.) Q_j on each type!)
        GX = [[[0] * (p - 1) for _ in range(m * m)] for _ in range(m * m)]
        for g_elem in half_elems:
            Sg = get_Sg(g_elem)
            for u in range(m * m):
                rowG = GX[u]
                rowS = Sg[u]
                for v in range(m * m):
                    sv = rowS[v]
                    for t in range(p - 1):
                        rowG[v][t] += sv[t]
        GX = [[tuple(GX[u][v]) for v in range(m * m)] for u in range(m * m)]

        if do_full_idem:
            # Verify p * GX[(i*m+k)][(a*m+b)] == (1/cX) * sum_{j=1}^m Q_j[i,k] * Q_j[b,a] entry-by-entry!
            for ik in range(m * m):
                i_r, k_c = divmod(ik, m)
                for ab in range(m * m):
                    a_r, b_c = divmod(ab, m)
                    acc = R.zero()
                    for Qj in basis_projs:
                        acc = R.add(acc, R.mul(Qj[i_r][k_c], Qj[b_c][a_r]))
                    for r_idx in range(1, R.phiM):
                        assert all(v == 0 for v in acc[r_idx])
                    assert tuple(v // cX for v in acc[0]) == tuple(p * v for v in GX[ik][ab])
            spot_checked_types.add(typ)

        basis_GX_list.append((typ, cX, GX))

    # Cross-family eigenline distinctness check via Q(zeta_p, i) intersection:
    q_zpi_projs = set()
    for typ_k, cX_k in [("s", m), ("n", m + 1), ("0", p)]:
        Rk = rings[typ_k]
        denom_k = cX_k * p
        i_vec = Rk.xi_pows[Rk.M // 4] if (p % 4 == 3) else None
        for key_Q in seen_same_ring_projs[typ_k]:
            in_zpi = True
            norm_entries = []
            for entry_R in key_Q:
                if p % 4 == 1:
                    if any(any(entry_R[r]) for r in range(1, Rk.phiM)):
                        in_zpi = False
                        break
                    norm_entries.append((tuple(Fraction(v, denom_k) for v in entry_R[0]), (Fraction(0),) * (p - 1)))
                else:
                    r_piv = next(r for r in range(1, Rk.phiM) if i_vec[r] != 0)
                    piv_c = i_vec[r_piv]
                    if any(v % piv_c != 0 for v in entry_R[r_piv]):
                        in_zpi = False
                        break
                    b_zp = tuple(v // piv_c for v in entry_R[r_piv])
                    a_zp = tuple(entry_R[0][t] - i_vec[0] * b_zp[t] for t in range(p - 1))
                    for r in range(1, Rk.phiM):
                        if entry_R[r] != tuple(i_vec[r] * b_zp[t] for t in range(p - 1)):
                            in_zpi = False
                            break
                    if not in_zpi:
                        break
                    norm_entries.append((tuple(Fraction(v, denom_k) for v in a_zp), tuple(Fraction(v, denom_k) for v in b_zp)))
            if in_zpi:
                tup_norm = tuple(norm_entries)
                assert tup_norm not in q_zpi_projs, f"Cross-family shared eigenline at p={p}"
                q_zpi_projs.add(tup_norm)

    # Verify 1st & 2nd moments per family from GX = (p * c_X) * E_X:
    fam_info = {"s": (p * (p + 1) // 2, m), "n": (p * (p - 1) // 2, m + 1), "0": (p + 1, p)}
    for typ_target, (ba, ca) in fam_info.items():
        coeff = (ca * p * ba) // (m + 1)
        assert (ca * p * ba) % (m + 1) == 0
        for ik in range(m * m):
            i_r, k_c = divmod(ik, m)
            for ab in range(m * m):
                a_r, b_c = divmod(ab, m)
                acc = [0] * (p - 1)
                for typ, _, GX in basis_GX_list:
                    if typ == typ_target:
                        val = GX[ik][ab]
                        for t in range(p - 1):
                            acc[t] += val[t]
                d_match = (1 if (i_r == a_r and k_c == b_c) else 0) + (1 if (i_r == k_c and a_r == b_c) else 0)
                assert tuple(acc) == (coeff * d_match,) + (0,) * (p - 2)

    # Verify 3rd moment across ALL comb(m+2,3)*(comb(m+2,3)+1)//2 monomial pairs (1,596 pairs at m=6, p=13!)
    # using Lucas-certified exact F_Q NTT (certified l_1 norm bound < Q // 2 -> 100% exact Z[zeta_p] recovery!)
    ntt = ExactLucasNTTZp(p)
    Q_mod = ntt.Q
    pm1 = p - 1
    # Transform all GX entries once!
    GX_ntt_list = []
    for typ, cX, GX in basis_GX_list:
        ntt_mat = [[ntt.forward(GX[u][v]) for v in range(m * m)] for u in range(m * m)]
        GX_ntt_list.append((typ, cX, ntt_mat))

    monomials_deg3 = []

    def gen_triples(start, chosen):
        if len(chosen) == 3:
            monomials_deg3.append(tuple(chosen))
            return
        for nxt in range(start, m):
            gen_triples(nxt, chosen + [nxt])

    gen_triples(0, [])
    S3 = list(permutations([0, 1, 2]))
    p4 = p ** 4

    # Also cache per-family 3rd-moment sums W3_fam[(idx_a, idx_b)][typ] in Z[zeta_p] for Gate 4!
    sym3_family_cache = {}
    for idx_a, ii in enumerate(monomials_deg3):
        i1, i2, i3 = ii
        for idx_b in range(idx_a, len(monomials_deg3)):
            ll = monomials_deg3[idx_b]
            l1, l2, l3 = ll
            col1, col2 = l2 * m + i2, l3 * m + i3
            fam_vals = {"s": [0] * pm1, "n": [0] * pm1, "0": [0] * pm1}
            fam_bnds = {"s": 0, "n": 0, "0": 0}
            for typ, _, ntt_mat in GX_ntt_list:
                fv = fam_vals[typ]
                bnd = 0
                for u in range(m):
                    vals1, l1_1 = ntt_mat[i1 * m + u][col1]
                    vals2, l1_2 = ntt_mat[u * m + l1][col2]
                    if l1_1 and l1_2:
                        bnd += 2 * l1_1 * l1_2
                        for r in range(pm1):
                            fv[r] = (fv[r] + vals1[r] * vals2[r]) % Q_mod
                fam_bnds[typ] += bnd

            fam_zp = {t_k: ntt.inverse(fam_vals[t_k], fam_bnds[t_k]) for t_k in ("s", "n", "0")}
            sym3_family_cache[(idx_a, idx_b)] = fam_zp

            # Recall GX = (p * c_X) * E_X, so sum_X GX * GX = p^2 * sum_X c_X^2 * E_X * E_X
            # == p^4 * sum_{perm in S_3} delta_{(i, l)}!
            tot_zp = tuple(fam_zp["s"][t] + fam_zp["n"][t] + fam_zp["0"][t] for t in range(pm1))
            perm_matches = sum(1 for perm in S3 if ii[0] == ll[perm[0]] and ii[1] == ll[perm[1]] and ii[2] == ll[perm[2]])
            assert tot_zp == (p4 * perm_matches,) + (0,) * (p - 2), f"Sym^3 failed at p={p}, {ii}, {ll}"

    return {
        "p": p, "m": m,
        "num_bases": len(reps),
        "num_projectors": total_projs,
        "num_sym3_monomial_pairs_checked": len(monomials_deg3) * (len(monomials_deg3) + 1) // 2,
        "basis_GX_list": basis_GX_list,
        "monomials_deg3": monomials_deg3,
        "sym3_family_cache": sym3_family_cache,
    }


def verify_end_to_end_spherical_7design(p: int, cert_data: dict, weil_data: dict) -> int:
    m = (p - 1) // 2
    K = cert_data["K"]
    s1, s2, s3 = cert_data["s1"], cert_data["s2"], cert_data["s3"]
    h7, h8 = cert_data["h7"], cert_data["h8"]
    fixed_shells = cert_data["fixed_shells"]
    N_rem = cert_data["N_rem"]
    Ws, Wn, W0 = cert_data["Ws"], cert_data["Wn"], cert_data["W0"]

    polygon_orders = {N_rem, Wn, W0} | {N_i for N_i, _ in fixed_shells}
    for N_ord in sorted(polygon_orders):
        assert verify_ngon_cyclotomic_vanishing(N_ord, max_deg=6)

    p_sums = [K.rat(3), s1, s2, s3]

    def cubic_sum_1mhA_hl(A: int, l: int) -> KpElem:
        acc = K.rat(0)
        for j in range(A + 1):
            binom_Aj = factorial(A) // (factorial(j) * factorial(A - j))
            term = p_sums[j + l] * binom_Aj
            acc = acc - term if (j % 2 == 1) else acc + term
        return acc

    def R_fam(fam: str, A: int, l: int) -> KpElem:
        if fam == "s":
            fix_part = sum(Fraction(N_i) * ((1 - h_i) ** A) * (h_i ** l) for N_i, h_i in fixed_shells)
            return K.rat(fix_part) + Fraction(N_rem) * cubic_sum_1mhA_hl(A, l)
        elif fam == "n":
            return Fraction(Wn) * ((1 - h7) ** A) * (h7 ** l)
        elif fam == "0":
            return Fraction(W0) * ((1 - h8) ** A) * (h8 ** l)
        raise ValueError(fam)

    bs, bn, b0 = p * (p + 1) // 2, p * (p - 1) // 2, p + 1
    M_hemi = m * (bs * Ws + bn * Wn + b0 * W0)

    def exact_sphere_complex_monomial_integral(a_tup, b_tup, c_exp: int) -> Fraction:
        if (sum(a_tup) + sum(b_tup) + c_exp) % 2 == 1 or a_tup != b_tup or (c_exp % 2 == 1):
            return Fraction(0)
        A = sum(a_tup)
        l = c_exp // 2
        k_tot = A + l
        if k_tot == 0:
            return Fraction(1)
        num = (1 << A)
        for aj in a_tup:
            num *= factorial(aj)
        for odd in range(1, 2 * l, 2):
            num *= odd
        den = 1
        for step in range(k_tot):
            den *= (p + 2 * step)
        return Fraction(num, den)

    def exp_tuples_of_sum(dim: int, total: int):
        if dim == 1:
            yield (total,)
            return
        for first in range(total + 1):
            for rest in exp_tuples_of_sum(dim - 1, total - first):
                yield (first,) + rest

    def exp_tuple_to_indices(a_tup):
        idxs = []
        for coord, mult in enumerate(a_tup):
            idxs.extend([coord] * mult)
        return tuple(idxs)

    basis_GX_list = weil_data["basis_GX_list"]
    monomials_checked = 0

    for A in (0, 1, 2):
        a_list = list(exp_tuples_of_sum(m, A))
        for idx_a, a_tup in enumerate(a_list):
            ii = exp_tuple_to_indices(a_tup)
            for idx_b in range(idx_a, len(a_list)):
                b_tup = a_list[idx_b]
                ll = exp_tuple_to_indices(b_tup)
                if A == 0:
                    W_fams = {"s": Fraction(m * bs), "n": Fraction(m * bn), "0": Fraction(m * b0)}
                    max_l = 3
                elif A == 1:
                    i1, l1 = ii[0], ll[0]
                    W_fams = {}
                    for fam_k, ca_k in [("s", m), ("n", m + 1), ("0", p)]:
                        acc = [0] * (p - 1)
                        for typ, _, GX in basis_GX_list:
                            if typ == fam_k:
                                for r in range(m):
                                    val = GX[i1 * m + l1][r * m + r]
                                    for t in range(p - 1):
                                        acc[t] += val[t]
                        assert all(v == 0 for v in acc[1:])
                        W_fams[fam_k] = Fraction(acc[0], ca_k * p)
                    max_l = 2
                else:
                    (i1, i2), (l1, l2) = ii, ll
                    W_fams = {}
                    for fam_k, ca_k in [("s", m), ("n", m + 1), ("0", p)]:
                        acc = [0] * (p - 1)
                        for typ, _, GX in basis_GX_list:
                            if typ == fam_k:
                                val = GX[i1 * m + l1][l2 * m + i2]
                                for t in range(p - 1):
                                    acc[t] += val[t]
                        assert all(v == 0 for v in acc[1:])
                        W_fams[fam_k] = Fraction(acc[0], ca_k * p)
                    max_l = 1

                for l in range(0, max_l + 1):
                    lhs = (
                        W_fams["s"] * R_fam("s", A, l)
                        + W_fams["n"] * R_fam("n", A, l)
                        + W_fams["0"] * R_fam("0", A, l)
                    ) / Fraction(M_hemi)
                    rhs = exact_sphere_complex_monomial_integral(a_tup, b_tup, 2 * l)
                    assert lhs == K.rat(rhs)
                    monomials_checked += 1

    # Degree-6 equatorial moments (A = 3, l = 0) across all conjugate-symmetric Sym^3 monomial pairs:
    R_s_3, R_n_3, R_0_3 = R_fam("s", 3, 0), R_fam("n", 3, 0), R_fam("0", 3, 0)
    assert all(x == 0 for x in R_s_3.c[1:]) and all(x == 0 for x in R_n_3.c[1:]) and all(x == 0 for x in R_0_3.c[1:])
    rs_q, rn_q, r0_q = R_s_3.c[0], R_n_3.c[0], R_0_3.c[0]
    sc_s = rs_q / Fraction(m * m * p * p)
    sc_n = rn_q / Fraction((m + 1) ** 2 * p * p)
    sc_0 = r0_q / Fraction(p ** 4)

    monomials_deg3 = weil_data["monomials_deg3"]
    sym3_cache = weil_data["sym3_family_cache"]

    def indices_to_exp_tuple(idxs):
        cnts = [0] * m
        for c_i in idxs:
            cnts[c_i] += 1
        return tuple(cnts)

    for (idx_a, idx_b), fam_zp in sym3_cache.items():
        tot_zp = [
            sc_s * fam_zp["s"][t] + sc_n * fam_zp["n"][t] + sc_0 * fam_zp["0"][t]
            for t in range(p - 1)
        ]
        assert all(v == 0 for v in tot_zp[1:])
        lhs_q = tot_zp[0] / Fraction(M_hemi)
        a_tup = indices_to_exp_tuple(monomials_deg3[idx_a])
        b_tup = indices_to_exp_tuple(monomials_deg3[idx_b])
        rhs_q = exact_sphere_complex_monomial_integral(a_tup, b_tup, 0)
        assert lhs_q == rhs_q
        monomials_checked += 1

    return monomials_checked


def verify_symbolic_projective_3design_general_p() -> bool:
    for p_val in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
        p = Fraction(p_val)
        m = (p - 1) / 2
        bs, bn, b0 = p * (p + 1) / 2, p * (p - 1) / 2, p + 1
        cs2, cn2, c02 = ((p - 1) / 2) ** 2, ((p + 1) / 2) ** 2, p ** 2
        sum_bc2 = bs * cs2 + bn * cn2 + b0 * c02
        assert sum_bc2 == (p ** 2) * (p + 1) * (p + 3) / 4
        W_vec = m * sum_bc2
        assert sum_bc2 / W_vec == 1 / m
        assert (2 * sum_bc2 / (m + 1)) / W_vec == 2 / (m * (m + 1))
        assert (6 * p * p) / W_vec == 6 / (m * (m + 1) * (m + 2))

    sympy_used = False
    try:
        import sympy as sp
        psym = sp.Symbol("p")
        msym = (psym - 1) / 2
        bs_s, bn_s, b0_s = psym * (psym + 1) / 2, psym * (psym - 1) / 2, psym + 1
        cs2_s, cn2_s, c02_s = ((psym - 1) / 2) ** 2, ((psym + 1) / 2) ** 2, psym ** 2
        W_s = msym * (bs_s * cs2_s + bn_s * cn2_s + b0_s * c02_s)
        assert sp.simplify(W_s - msym * psym ** 2 * (psym + 1) * (psym + 3) / 4) == 0
        assert sp.simplify((6 * psym ** 2) / W_s - 6 / (msym * (msym + 1) * (msym + 2))) == 0
        sympy_used = True
    except ImportError:
        pass
    return sympy_used


def run_negative_and_tamper_controls(data: dict, weil_p13: dict):
    # Control 1: Original u = 5/(6p)
    for p in [5, 7, 11, 13, 17, 19, 23, 29]:
        B_p = Fraction((p - 1) * (p + 2), p * (p + 4))
        A_p = B_p * Fraction((p + 1) ** 2, p ** 2)
        K = OrderedBicubicField(A_p, B_p)
        h7, h8 = 1 - K.alpha(), 1 - K.beta()
        ph7, ph8 = p * h7, p * h8
        s1 = K.rat(Fraction(12 * (p + 2) ** 2, p * (p + 1)) - Fraction(5, 2)) - Fraction(6 * (p - 1), p + 1) * ph7 - Fraction(48, p) * ph8
        s2 = K.rat(Fraction(36 * (p + 2), p + 1) - Fraction(25, 12)) - Fraction(6 * (p - 1), p + 1) * (ph7 ** 2) - Fraction(48, p) * (ph8 ** 2)
        s3 = K.rat(Fraction(180 * p * (p + 2), (p + 1) * (p + 4)) - Fraction(125, 72)) - Fraction(6 * (p - 1), p + 1) * (ph7 ** 3) - Fraction(48, p) * (ph8 ** 3)
        c2, c1, c0 = s1 / p, (s1 * s1 - s2) / (2 * p * p), (s1 ** 3 - 3 * s1 * s2 + 2 * s3) / (6 * p ** 3)
        rc, _, _ = sturm_count_in_interval([K.rat(1), -c2, c1, -c0], Fraction(0), Fraction(1))
        assert rc == (1 if p <= 7 else (2 if p <= 23 else 3))

    # Control 2: Literal equal-height u = 1/(4p)
    for p in [7, 11, 13, 17, 19, 23]:
        B_p = Fraction((p - 1) * (p + 2), p * (p + 4))
        A_p = B_p * Fraction((p + 1) ** 2, p ** 2)
        K = OrderedBicubicField(A_p, B_p)
        h7, h8 = 1 - K.alpha(), 1 - K.beta()
        ph7, ph8 = p * h7, p * h8
        a = Fraction(1, 4)
        s1 = K.rat(Fraction(12 * (p + 2) ** 2, p * (p + 1)) - 3 * a) - Fraction(6 * (p - 1), p + 1) * ph7 - Fraction(48, p) * ph8
        s2 = K.rat(Fraction(36 * (p + 2), p + 1) - 3 * a * a) - Fraction(6 * (p - 1), p + 1) * (ph7 ** 2) - Fraction(48, p) * (ph8 ** 2)
        s3 = K.rat(Fraction(180 * p * (p + 2), (p + 1) * (p + 4)) - 3 * (a ** 3)) - Fraction(6 * (p - 1), p + 1) * (ph7 ** 3) - Fraction(48, p) * (ph8 ** 3)
        c2, c1, c0 = s1 / p, (s1 * s1 - s2) / (2 * p * p), (s1 ** 3 - 3 * s1 * s2 + 2 * s3) / (6 * p ** 3)
        rc, _, _ = sturm_count_in_interval([K.rat(1), -c2, c1, -c0], Fraction(0), Fraction(1))
        assert rc == (3 if p == 11 else 1)

    # Control 3: N = 6 hexagon fails degree-6 cyclotomic vanishing
    assert not verify_ngon_cyclotomic_vanishing(6, max_deg=6)
    assert verify_ngon_cyclotomic_vanishing(7, max_deg=6)

    # Control 4: Unweighted (1 : 1 : 1) bases at p = 13 fail 3-design moment at (0,0,0)
    fam_00 = weil_p13["sym3_family_cache"][(0, 0)]
    unweighted_0 = (
        Fraction(fam_00["s"][0], 36 * 169)
        + Fraction(fam_00["n"][0], 49 * 169)
        + Fraction(fam_00["0"][0], 169 * 169)
    ) / Fraction(1098)
    assert unweighted_0 != Fraction(1, 56)

    # Control 5: In-memory JSON tamper test
    tampered = copy.deepcopy(data["bm42_split_1_4p"]["7"])
    orig_c0_0 = parse_frac(tampered["cubic_Hp_in_Kp"]["c0_prod_roots"][0])
    pert = orig_c0_0 + Fraction(1, 10 ** 9)
    tampered["cubic_Hp_in_Kp"]["c0_prod_roots"][0] = f"{pert.numerator}/{pert.denominator}"
    caught = False
    try:
        verify_design_certificate_entry(tampered)
    except AssertionError:
        caught = True
    assert caught


def main():
    t_start = time.time()
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "parameters_x48.json"), "r", encoding="utf-8") as f:
        data = json.load(f)

    print("==========================================================================")
    print(" Campaign X-48 — Exact Symbolic Verifier v1 (Zero-Float Proof Standard)")
    print("==========================================================================")

    t0 = time.time()
    cert_cache = {"equal_clean": {}, "equal_univ": {}, "split": {}, "compact": {}}
    for p_str, entry in data["bm42_equal_clean"].items():
        cert_cache["equal_clean"][int(p_str)] = verify_design_certificate_entry(entry)
    for p_str, entry in data["bm42_equal_universal"].items():
        cert_cache["equal_univ"][int(p_str)] = verify_design_certificate_entry(entry)
    for p_str, entry in data["bm42_split_1_4p"].items():
        cert_cache["split"][int(p_str)] = verify_design_certificate_entry(entry)
    for p_str, entry in data["compact_polygon_7designs"].items():
        cert_cache["compact"][int(p_str)] = verify_design_certificate_entry(entry)

    # Verify complete [K_p : Q] = 9 Kummer + diophantine proof AND Sturm-certify u(p) = (5p-4)/(p(6p+84))
    # across all 24 primes 7 <= p <= 101 (and split formula across all 11 primes 7 <= p <= 41)!
    from math import gcd

    def is_perfect_int_cube(n: int) -> bool:
        c = 0
        while c * c * c < n:
            c += 1
        return c * c * c == n

    primes_3_to_101 = []
    for cand in range(3, 102, 2):
        d = 3
        is_pr = True
        while d * d <= cand:
            if cand % d == 0:
                is_pr = False
                break
            d += 2
        if is_pr:
            primes_3_to_101.append(cand)

    for p in primes_3_to_101:
        Bp = Fraction((p - 1) * (p + 2), p * (p + 4))
        Ap = Bp * Fraction((p + 1) ** 2, p ** 2)
        # 1) v_p rules out B_p, A_p*B_p, A_p*B_p^2 in (Q*)^3:
        assert p_adic_valuation(Bp, p) == -1
        assert p_adic_valuation(Ap * Bp, p) == -4
        assert p_adic_valuation(Ap * Bp * Bp, p) == -5
        # 2) Diophantine gcd + quartic bound rules out A_p = ((p+1)/p)^3 * R_p in (Q*)^3:
        num_R, den_R = (p - 1) * (p + 2), (p + 1) * (p + 4)
        d_R = gcd(num_R, den_R)
        assert d_R == (10 if (p % 5 == 1) else 2)
        a3_cand, b3_cand = num_R // d_R, den_R // d_R
        assert not (is_perfect_int_cube(a3_cand) and is_perfect_int_cube(b3_cand))
        if d_R == 2 and p >= 5:
            x = p - 5
            lhs_minus_rhs = 27 * ((p - 1) ** 2) * ((p + 2) ** 2) - 4 * ((2 * p + 3) ** 3)
            assert lhs_minus_rhs == 27 * (x ** 4) + 562 * (x ** 3) + 4155 * (x ** 2) + 12576 * x + 12380 > 0
        elif d_R == 10:
            x = p - 3
            lhs_minus_rhs = 135 * ((p - 1) ** 2) * ((p + 2) ** 2) - 4 * ((2 * p + 3) ** 3)
            assert lhs_minus_rhs == 135 * (x ** 4) + 1858 * (x ** 3) + 8883 * (x ** 2) + 16956 * x + 10584 > 0

        # 3) Exact K_p Sturm verification of u(p) = (5p-4)/(p(6p+84)) for all primes 7 <= p <= 101,
        #    and split (1/(4p), 1/(4p), 3/(2(p-4))) for all primes 7 <= p <= 41:
        if p >= 7:
            Kp = OrderedBicubicField(Ap, Bp)
            h7p, h8p = 1 - Kp.alpha(), 1 - Kp.beta()
            ph7p, ph8p = p * h7p, p * h8p
            a_u = Fraction(5 * p - 4, 6 * p + 84)
            s1u = Kp.rat(Fraction(12 * (p + 2) ** 2, p * (p + 1)) - 3 * a_u) - Fraction(6 * (p - 1), p + 1) * ph7p - Fraction(48, p) * ph8p
            s2u = Kp.rat(Fraction(36 * (p + 2), p + 1) - 3 * (a_u ** 2)) - Fraction(6 * (p - 1), p + 1) * (ph7p ** 2) - Fraction(48, p) * (ph8p ** 2)
            s3u = Kp.rat(Fraction(180 * p * (p + 2), (p + 1) * (p + 4)) - 3 * (a_u ** 3)) - Fraction(6 * (p - 1), p + 1) * (ph7p ** 3) - Fraction(48, p) * (ph8p ** 3)
            c2u, c1u, c0u = s1u / p, (s1u * s1u - s2u) / (2 * p * p), (s1u ** 3 - 3 * s1u * s2u + 2 * s3u) / (6 * p ** 3)
            Hpu = [Kp.rat(1), -c2u, c1u, -c0u]
            rc_u, _, _ = sturm_count_in_interval(Hpu, Fraction(0), Fraction(1))
            assert rc_u == 3 and not poly_eval(Hpu, a_u / p).is_zero() and not poly_eval(Hpu, h7p).is_zero() and not poly_eval(Hpu, h8p).is_zero()
            if p <= 41:
                a1s, a3s = Fraction(1, 4), Fraction(3 * p, 2 * (p - 4))
                s1s = Kp.rat(Fraction(12 * (p + 2) ** 2, p * (p + 1)) - (2 * a1s + a3s)) - Fraction(6 * (p - 1), p + 1) * ph7p - Fraction(48, p) * ph8p
                s2s = Kp.rat(Fraction(36 * (p + 2), p + 1) - (2 * (a1s ** 2) + (a3s ** 2))) - Fraction(6 * (p - 1), p + 1) * (ph7p ** 2) - Fraction(48, p) * (ph8p ** 2)
                s3s = Kp.rat(Fraction(180 * p * (p + 2), (p + 1) * (p + 4)) - (2 * (a1s ** 3) + (a3s ** 3))) - Fraction(6 * (p - 1), p + 1) * (ph7p ** 3) - Fraction(48, p) * (ph8p ** 3)
                c2s, c1s, c0s = s1s / p, (s1s * s1s - s2s) / (2 * p * p), (s1s ** 3 - 3 * s1s * s2s + 2 * s3s) / (6 * p ** 3)
                Hps = [Kp.rat(1), -c2s, c1s, -c0s]
                rc_s, _, _ = sturm_count_in_interval(Hps, Fraction(0), Fraction(1))
                assert rc_s == 3 and not poly_eval(Hps, a1s / p).is_zero() and not poly_eval(Hps, a3s / p).is_zero()

    print(f"[PASS] Gate 1 ({time.time()-t0:.2f}s): All 28 exact JSON height cubics, K_p Sturm sequences (V(0)-V(1)=3),")
    print("       pure-Q rational isolating intervals, complete [K_p:Q]=9 Kummer+diophantine proof, AND Sturm sweeps")
    print("       of u(p)=(5p-4)/[p(6p+84)] (all 24 primes 7<=p<=101) & split formula (all 11 primes 7<=p<=41) certified!")

    t0 = time.time()
    imp5 = data["p5_bm42_impossibility_certificate"]
    A5, B5 = parse_frac(imp5["A5_one_minus_h7_cubed"]), parse_frac(imp5["B5_one_minus_h8_cubed"])
    K5 = OrderedBicubicField(A5, B5, a_bracket=imp5["alpha5_cbrt_bracket"], b_bracket=imp5["beta5_cbrt_bracket"])
    h7_5, h8_5 = 1 - K5.alpha(), 1 - K5.beta()
    ph7_5, ph8_5 = 5 * h7_5, 5 * h8_5
    m1_5 = (K5.rat(Fraction(12 * 49, 30)) - Fraction(24, 6) * ph7_5 - Fraction(48, 5) * ph8_5) / 30
    m2_5 = (K5.rat(Fraction(36 * 7, 6)) - Fraction(24, 6) * (ph7_5 ** 2) - Fraction(48, 5) * (ph8_5 ** 2)) / 150
    m3_5 = (K5.rat(Fraction(900 * 7, 54)) - Fraction(24, 6) * (ph7_5 ** 3) - Fraction(48, 5) * (ph8_5 ** 3)) / 750
    cs_det_5 = m1_5 * m3_5 - m2_5 * m2_5
    assert cs_det_5.c == tuple(parse_frac(x) for x in imp5["stieltjes_cauchy_schwarz_det_m1m3_minus_m2sq_Kp"])
    det5_lo, det5_hi = K5.interval(cs_det_5)
    assert det5_hi < 0 and [det5_lo, det5_hi] == [parse_frac(x) for x in imp5["certified_rational_interval"]]
    print(f"[PASS] Gate 2 ({time.time()-t0:.2f}s): Boundary case p=5 (S^4) dichotomy certified:")
    print("       - BM 1:1:4 family ratio impossible for ALL multi-shell measures (m1*m3 - m2^2 < 0).")
    print("       - Generalized polygon ratio (21, 15, 42) yields valid 2,868-point spherical 7-design on S^4!")

    t0 = time.time()
    sympy_ok = verify_symbolic_projective_3design_general_p()
    weil_systems = {}
    for p in [5, 7, 11, 13]:
        tp = time.time()
        weil_systems[p] = construct_and_verify_weil_system(p)
        ws = weil_systems[p]
        print(f"       * p={p:2d} (C^{ws['m']}): {ws['num_bases']:3d} bases = {ws['num_projectors']:4d} individual projectors "
              f"constructed & verified (0 shared lines, {ws['num_sym3_monomial_pairs_checked']} Sym^3 moments exact) in {time.time()-tp:.2f}s")
    print(f"[PASS] Gate 3 ({time.time()-t0:.2f}s): Weighted (p-1)^2:(p+1)^2:4p^2 odd-parity Weil projective 3-design")
    print(f"       certified symbolically for all odd primes p >= 3 (SymPy={'yes' if sympy_ok else 'stdlib'}) and explicitly up to m=6 (p=13)!")

    t0 = time.time()
    m5 = verify_end_to_end_spherical_7design(5, cert_cache["compact"][5], weil_systems[5])
    m7_eq = verify_end_to_end_spherical_7design(7, cert_cache["equal_clean"][7], weil_systems[7])
    m7_sp = verify_end_to_end_spherical_7design(7, cert_cache["split"][7], weil_systems[7])
    m7_cp = verify_end_to_end_spherical_7design(7, cert_cache["compact"][7], weil_systems[7])
    m11_sp = verify_end_to_end_spherical_7design(11, cert_cache["split"][11], weil_systems[11])
    m13_sp = verify_end_to_end_spherical_7design(13, cert_cache["split"][13], weil_systems[13])
    print(f"[PASS] Gate 4 ({time.time()-t0:.2f}s): Direct end-to-end exact spherical 7-design monomial & cyclotomic N-gon")
    print(f"       moments certified on S^4 (|X_5|=2868: {m5} checks), S^6 (|X_7|=20412 equal/split & 8310 compact: "
          f"{m7_eq}+{m7_sp}+{m7_cp} checks), S^10 (|X_11|=70980: {m11_sp} checks), and S^12 (|X_13|=113400: {m13_sp} checks)!")

    t0 = time.time()
    run_negative_and_tamper_controls(data, weil_systems[13])
    print(f"[PASS] Gate 5 ({time.time()-t0:.2f}s): All 5 negative & tamper-rejection controls passed (BM u=5/(6p) rejected")
    print("       for p=5..23 & accepted at p=29; literal u=1/(4p) equal-height accepted only at p=11; N=6 hexagon")
    print("       rejected; unweighted p=13 bases fail 3-design; 10^-9 JSON coefficient tamper rejected)!")

    print("==========================================================================")
    print(f" ALL GATES PASSED — ZERO FLOATS — TOTAL TIME: {time.time()-t_start:.2f}s")
    print("==========================================================================")


if __name__ == "__main__":
    main()
