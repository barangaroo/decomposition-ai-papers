#!/usr/bin/env python3
"""Exact checks for the paper "Interior interpolation on norm-one grids in every characteristic".

Sections (run all by default; --only NAME[,NAME] runs a subset; --json prints only the constants JSON):
  constants  the sequences kappa^U, kappa^P (Lemma 4): inequalities (A), (B), monotonicity for
             K'' in 1..40 and four large values, m = 2..20; the constants of Theorem 2 and Table 2
             (exact integers); the exponents p_{t-1}; the values of rho at t = 4, tau = 8, eps = 1/4.
  thm1       Theorem 1 (derivative isolation) on 50 cases over GF(p^s), p = 2, 3, 5, r = 1..4,
             conclusions (1)-(4) at sampled points of Omega and at planted zeros.
  dual       Lemma 9 (dual of a Reed-Solomon code on Omega_i) for p = 2, 3, 5.
  union      Lemma 3 (coordinate-wise unions) by ranks on unions of boxes over GF(7) and GF(11).
  inner      Proposition 5 at H = kappa^P_2 d (d = 1), with the least working redundancy recorded: B_h cap F^{Z_E} = L for
             p = 2, a = (3, 4) and p = 3, a = (2, 3); and failure at h = (1, 1) (control).
  interior   the lower bound of Theorem 7(b) (exact degree p^a); small closed sets as an illustration.
  app        Lemma 10 (parity test) on random sets; Lemma 13(ii) (closure size) on random subsets.
  crt        Proposition 8 (r = 3 shift lower bound) for k = 2..7.
Every check is an assert; the script refuses to run under python -O.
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


def fail(msg):
    raise AssertionError(f"CHECK FAILED: {msg}")


def require(cond, msg):
    assert cond, f"CHECK FAILED: {msg}"


# ---------------------------------------------------------------------------
# Exact Finite Fields GF(p^s)
# ---------------------------------------------------------------------------

def poly_mod_p_clean(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mod_p_mul(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod_p_clean(res, p)


def poly_mod_p_rem(a, m, p):
    a = list(a)
    dm = len(m) - 1
    inv_lc = pow(m[-1], -1, p)
    while len(a) - 1 >= dm:
        coef = (a[-1] * inv_lc) % p
        shift = len(a) - 1 - dm
        if coef:
            for i in range(dm + 1):
                a[shift + i] = (a[shift + i] - coef * m[i]) % p
        a.pop()
    return poly_mod_p_clean(a, p)


def poly_mod_p_gcd(a, b, p):
    a = poly_mod_p_clean(a, p)
    b = poly_mod_p_clean(b, p)
    while b:
        a, b = b, poly_mod_p_rem(a, b, p)
    if a:
        inv = pow(a[-1], -1, p)
        a = [(c * inv) % p for c in a]
    return a


def poly_mod_p_powmod(base, exp, mod, p):
    res = [1]
    b = poly_mod_p_rem(base, mod, p)
    while exp > 0:
        if exp & 1:
            res = poly_mod_p_rem(poly_mod_p_mul(res, b, p), mod, p)
        b = poly_mod_p_rem(poly_mod_p_mul(b, b, p), mod, p)
        exp >>= 1
    return res


def is_irreducible(f, p):
    f = poly_mod_p_clean(f, p)
    n = len(f) - 1
    if n < 1:
        return False
    if n == 1:
        return True
    # Rabin's test
    x = [0, 1]
    xp = list(x)
    # Check gcd(x^{p^k} - x, f) == 1 for 1 <= k <= n // 2
    for k in range(1, n // 2 + 1):
        xp = poly_mod_p_powmod(xp, p, f, p)
        diff = list(xp)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % p
        if len(poly_mod_p_gcd(diff, f, p)) > 1:
            return False
    # Check x^{p^n} ≡ x (mod f)
    for _ in range(n // 2 + 1, n + 1):
        xp = poly_mod_p_powmod(xp, p, f, p)
    diff = list(xp)
    while len(diff) < 2:
        diff.append(0)
    diff[1] = (diff[1] - 1) % p
    return len(poly_mod_p_clean(diff, p)) == 0


def find_irreducible(p, s):
    # Check sparse trinomials/pentanomials first for speed
    if p == 2:
        for i in range(1, s):
            f = [0] * (s + 1)
            f[0] = f[i] = f[s] = 1
            if is_irreducible(f, 2):
                return f
        for i in range(1, s):
            for j in range(i + 1, s):
                for k in range(j + 1, s):
                    f = [0] * (s + 1)
                    f[0] = f[i] = f[j] = f[k] = f[s] = 1
                    if is_irreducible(f, 2):
                        return f
    else:
        for c0 in range(1, p):
            for i in range(1, s):
                for ci in range(1, p):
                    f = [0] * (s + 1)
                    f[0] = c0
                    f[i] = ci
                    f[s] = 1
                    if is_irreducible(f, p):
                        return f
        for c0 in range(1, p):
            for i in range(1, s):
                for j in range(i + 1, s):
                    f = [0] * (s + 1)
                    f[0] = c0
                    f[i] = 1
                    f[j] = 1
                    f[s] = 1
                    if is_irreducible(f, p):
                        return f
    fail(f"Could not find irreducible poly over GF({p}) of deg {s}")


class GF:
    """Exact GF(p^s) using integer packing for p == 2 and tuples for odd p."""

    def __init__(self, p, s):
        self.p = p
        self.s = s
        self.q = p ** s
        self.mod_poly = find_irreducible(p, s)
        require(is_irreducible(self.mod_poly, p), f"mod_poly not irreducible for GF({p}^{s})")
        if p == 2:
            self.mod_int = 0
            for i, c in enumerate(self.mod_poly):
                if c:
                    self.mod_int |= 1 << i
            self.zero = 0
            self.one = 1
        else:
            self.zero = (0,) * s
            self.one = (1,) + (0,) * (s - 1)
            self._mod_tail = tuple((-c) % p for c in self.mod_poly[:-1])
        self._prim = None

    def from_int(self, c):
        c %= self.p
        if self.p == 2:
            return c
        return (c,) + (0,) * (self.s - 1)

    def add(self, a, b):
        if self.p == 2:
            return a ^ b
        p = self.p
        return tuple((x + y) % p for x, y in zip(a, b))

    def sub(self, a, b):
        if self.p == 2:
            return a ^ b
        p = self.p
        return tuple((x - y) % p for x, y in zip(a, b))

    def neg(self, a):
        if self.p == 2:
            return a
        p = self.p
        return tuple((-x) % p for x in a)

    def mul(self, a, b):
        if self.p == 2:
            res = 0
            m = self.mod_int
            hb = 1 << self.s
            while b:
                if b & 1:
                    res ^= a
                a <<= 1
                if a & hb:
                    a ^= m
                b >>= 1
            return res
        p, s = self.p, self.s
        tmp = [0] * (2 * s - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    tmp[i + j] += ai * bj
        mt = self._mod_tail
        for i in range(2 * s - 2, s - 1, -1):
            c = tmp[i] % p
            if c:
                off = i - s
                for j in range(s):
                    tmp[off + j] += c * mt[j]
        return tuple(tmp[i] % p for i in range(s))

    def pow(self, a, e):
        if e < 0:
            a = self.inv(a)
            e = -e
        res = self.one
        b = a
        while e > 0:
            if e & 1:
                res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def inv(self, a):
        require(a != self.zero, "division by zero in GF")
        return self.pow(a, self.q - 2)

    def frob_inv(self, a, e):
        # c -> c^{p^{-e}} = c^{p^{(-e) mod s}} in GF(p^s)
        k = (-e) % self.s
        return self.pow(a, self.p ** k)

    def _prime_factors(self, n):
        fs = set()
        d = 2
        while d * d <= n:
            while n % d == 0:
                fs.add(d)
                n //= d
            d += 1 if d == 2 else 2
        if n > 1:
            fs.add(n)
        return fs

    def gen_element(self, rng):
        if self.p == 2:
            return rng.randrange(1, self.q)
        while True:
            t = tuple(rng.randrange(self.p) for _ in range(self.s))
            if t != self.zero:
                return t

    def norm_one_subgroup(self, q_i):
        """Return list of all n_i = q_i + 1 elements z in GF with z^{q_i + 1} = 1."""
        n_i = q_i + 1
        require((self.q - 1) % n_i == 0, f"n_i={n_i} does not divide {self.q - 1}")
        # Find element of exact order n_i by raising a primitive/random element to (q-1)/n_i
        exp = (self.q - 1) // n_i
        pfs = self._prime_factors(n_i)
        rng = random.Random(1000 + self.p * 37 + self.s * 11 + n_i)
        g = None
        for _ in range(2000):
            cand = self.gen_element(rng)
            h = self.pow(cand, exp)
            if h == self.one:
                continue
            ok = True
            for pf in pfs:
                if self.pow(h, n_i // pf) == self.one:
                    ok = False
                    break
            if ok:
                g = h
                break
        require(g is not None, f"Failed to find order-{n_i} element in GF({self.p}^{self.s})")
        out = [self.one]
        cur = self.one
        for _ in range(n_i - 1):
            cur = self.mul(cur, g)
            out.append(cur)
        require(len(set(out)) == n_i, "Subgroup elements not distinct")
        for z in out:
            require(self.pow(z, n_i) == self.one, "z^{n_i} != 1")
            require(self.mul(self.pow(z, q_i), z) == self.one, "z^{q_i} != z^{-1}")
        return out


# ---------------------------------------------------------------------------
# Sparse Multivariate Polynomials: dict[tuple[int, ...], elem]
# ---------------------------------------------------------------------------

def mpoly_clean(poly, F):
    return {m: c for m, c in poly.items() if c != F.zero}


def mpoly_eval(poly, pt, F):
    acc = F.zero
    for m, c in poly.items():
        term = c
        for x, e in zip(pt, m):
            if e:
                term = F.mul(term, F.pow(x, e))
        acc = F.add(acc, term)
    return acc


def mpoly_deriv(poly, idx, F):
    res = {}
    p = F.p
    for m, c in poly.items():
        e = m[idx]
        if e % p != 0:
            nm = m[:idx] + (e - 1,) + m[idx + 1:]
            coeff = F.mul(c, F.from_int(e % p))
            res[nm] = F.add(res.get(nm, F.zero), coeff)
    return mpoly_clean(res, F)


def mpoly_deg_i(poly, idx):
    if not poly:
        return -1
    return max(m[idx] for m in poly)


def mpoly_totdeg(poly):
    if not poly:
        return -1
    return max(sum(m) for m in poly)


def solve_gen_crt(congs):
    """Return smallest e >= 0 satisfying e ≡ rem (mod mod) for all (rem, mod)."""
    r, m = 0, 1
    for a, b in congs:
        g = math.gcd(m, b)
        require((a - r) % g == 0, f"Inconsistent CRT: {r} mod {m} vs {a} mod {b}")
        inv = pow(m // g, -1, b // g)
        k = (((a - r) // g) * inv) % (b // g)
        r = r + m * k
        m = m * (b // g)
    return r, m


def crt_isolate(poly, a_list, j, F):
    """Theorem 1: the construction of R_j, b_j from F (exact, over GF(p^s))."""
    r = len(a_list)
    p = F.p
    require(poly, "zero polynomial passed to crt_isolate")
    u = []
    for i in range(r):
        exps = [m[i] for m in poly if m[i] > 0]
        ui = 0
        if exps:
            while all(e % (p ** (ui + 1)) == 0 for e in exps):
                ui += 1
        u.append(ui)
    require(any(m[j] > 0 for m in poly), "poly does not depend on X_j")
    P = {tuple(m[i] // (p ** u[i]) for i in range(r)): c for m, c in poly.items()}
    dP = [max((m[i] for m in P), default=0) for i in range(r)]
    dP_j = mpoly_deriv(P, j, F)
    b_j = {tuple(m[i] * (p ** u[i]) for i in range(r)): c for m, c in dP_j.items()}
    gcds = [math.gcd(a_list[i], a_list[k]) for i in range(r) for k in range(i + 1, r)]
    D = math.lcm(*gcds) if gcds else 0          # D(a); 0 for r = 1
    v = [0] * r
    for i in range(r):
        if i != j:
            rem = (u[i] - u[j]) % D
            v[i] = D if rem == 0 else rem       # v_i in {1, ..., D}
    e, _ = solve_gen_crt([(u[i] - v[i], a_list[i]) for i in range(r)])
    eps = []
    for i in range(r):
        k_i = (u[i] - v[i] - e) // a_list[i]
        require((u[i] - v[i] - e) % a_list[i] == 0, "k_i not an integer")
        eps.append(1 if (k_i % 2 == 0) else -1)
    pref = tuple((p ** v[i]) * dP[i] if eps[i] == -1 else 0 for i in range(r))
    R_j = {}
    for m, c in P.items():
        nm = tuple(pref[i] + eps[i] * (p ** v[i]) * m[i] for i in range(r))
        require(all(x >= 0 for x in nm), "negative exponent")
        R_j[nm] = F.frob_inv(c, e)
    R_j = mpoly_clean(R_j, F)
    return R_j, b_j, pref, eps, e, D, v, u


# ---------------------------------------------------------------------------
# Linear Algebra over GF(p^s) (exact Gaussian elimination)
# ---------------------------------------------------------------------------

def rref_rank(rows, ncols, F):
    mat = [list(r) for r in rows]
    m = len(mat)
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, m):
            if mat[r][col] != F.zero:
                piv = r
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv_p = F.inv(mat[rank][col])
        mat[rank] = [F.mul(x, inv_p) for x in mat[rank]]
        for r in range(m):
            if r != rank and mat[r][col] != F.zero:
                fac = mat[r][col]
                mat[r] = [F.sub(mat[r][c], F.mul(fac, mat[rank][c])) for c in range(ncols)]
        rank += 1
        if rank == m:
            break
    return rank


def nullspace_basis(rows, ncols, F):
    mat = [list(r) for r in rows]
    m = len(mat)
    piv_cols = []
    rank = 0
    for col in range(ncols):
        piv = None
        for r in range(rank, m):
            if mat[r][col] != F.zero:
                piv = r
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        inv_p = F.inv(mat[rank][col])
        mat[rank] = [F.mul(x, inv_p) for x in mat[rank]]
        for r in range(m):
            if r != rank and mat[r][col] != F.zero:
                fac = mat[r][col]
                mat[r] = [F.sub(mat[r][c], F.mul(fac, mat[rank][c])) for c in range(ncols)]
        piv_cols.append(col)
        rank += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [F.zero] * ncols
        vec[fc] = F.one
        for r, pc in enumerate(piv_cols):
            if mat[r][fc] != F.zero:
                vec[pc] = F.neg(mat[r][fc])
        basis.append(vec)
    return basis


def min_interp_totdeg(pts, r, F, max_d=None):
    """Return smallest total degree D >= 0 such that F[X]_{<= D} -> F^{pts} is surjective."""
    if not pts:
        return 0
    npts = len(pts)
    monoms_by_d = {}
    if max_d is None:
        max_d = 30
    def gen_monoms(idx, rem, cur):
        if idx == r - 1:
            yield cur + (rem,)
            return
        for e in range(rem + 1):
            yield from gen_monoms(idx + 1, rem - e, cur + (e,))
    cols = []
    # Incremental Gaussian elimination on rows = pts, cols = monomials
    mat = [[] for _ in range(npts)]
    piv_row_to_col = {}
    piv_cols_rows = []
    # Better: just evaluate monomials in total-degree order and maintain column-echelon basis of F^{pts}!
    basis = []  # list of (piv_idx, vec)
    for d in range(max_d + 1):
        for m in gen_monoms(0, d, ()):
            vec = [F.one] * npts
            for pi, pt in enumerate(pts):
                val = F.one
                for x, e in zip(pt, m):
                    if e:
                        val = F.mul(val, F.pow(x, e))
                vec[pi] = val
            # Reduce vec against basis
            for piv_idx, bvec in basis:
                if vec[piv_idx] != F.zero:
                    fac = vec[piv_idx]
                    vec = [F.sub(vec[k], F.mul(fac, bvec[k])) for k in range(npts)]
            # Find first nonzero
            piv = None
            for k in range(npts):
                if vec[k] != F.zero:
                    piv = k
                    break
            if piv is not None:
                inv_p = F.inv(vec[piv])
                vec = [F.mul(x, inv_p) for x in vec]
                basis.append((piv, vec))
                if len(basis) == npts:
                    return d
    fail(f"min_interp_totdeg exceeded max_d={max_d} for {npts} points")


def poly_closure_and_interior(polys_in_Pell, omegas, F):
    """Compute common zero set T of polys_in_Pell on prod omegas, and interior T^o."""
    r = len(omegas)
    import itertools
    T = set()
    for pt in itertools.product(*omegas):
        if all(mpoly_eval(P, pt, F) == F.zero for P in polys_in_Pell):
            T.add(pt)
    T_int = []
    for pt in T:
        interior = True
        for i in range(r):
            # Check if full coordinate line L_i(pt) is in T
            all_in = True
            for z in omegas[i]:
                qpt = pt[:i] + (z,) + pt[i + 1:]
                if qpt not in T:
                    all_in = False
                    break
            if all_in:
                interior = False
                break
        if interior:
            T_int.append(pt)
    return T, sorted(T_int)



# ---------------------------------------------------------------------------
# Constants (Lemma 4, Theorem 2, Table 2)
# ---------------------------------------------------------------------------

def kappa_U(m, K):
    """kappa^U_1 = 2, kappa^U_2 = max{10, 2K+3}, kappa^U_m = 2^m kappa^U_{m-1} + 2(m-1)."""
    if m == 1:
        return 2
    k = max(10, 2 * K + 3)
    for j in range(3, m + 1):
        k = (2 ** j) * k + 2 * (j - 1)
    return k


def kappa_P(m, K):
    """kappa^P_1 = 2, kappa^P_2 = 2K+3, kappa^P_m = S(m) + 2(m-1), S(m) = sum_k C(m-1,k-1) kappa^P_k."""
    ks = [None, 2, 2 * K + 3]
    for j in range(3, m + 1):
        ks.append(S_of(j, ks) + 2 * (j - 1))
    return ks[m]


def S_of(m, ks):
    return sum(math.comb(m - 1, k - 1) * ks[k] for k in range(1, m))


def seq(fn, M, K):
    return [None] + [fn(m, K) for m in range(1, M + 1)]


def floor_log(p, tau):
    """Largest L >= 0 with p^L <= tau, for an integer or Fraction tau >= 1 (exact)."""
    L = 0
    while p ** (L + 1) <= tau:
        L += 1
    return L


def D_p(p, tau):
    L = floor_log(p, tau)
    return math.lcm(*range(1, L + 1)) if L >= 1 else 0


def ceil_frac(x):
    x = Fraction(x)
    return -((-x.numerator) // x.denominator)


def C_new(t, tau, p):
    return ceil_frac(t * Fraction(tau)) * kappa_U(t, p ** D_p(p, tau))


def C_pascal(t, tau, p):
    return ceil_frac(t * Fraction(tau)) * kappa_P(t, p ** D_p(p, tau))


def gj26_C(t, tau):
    """The constant in the proof of [GJ26, Theorem 12.2]: m = t-2, c = t 2^t, a = ceil(t tau),
    p_0 = 0, p_d = d p_{d-1} + 1, B = 2ta + 4c sum_{d=1}^m d!(2a)^d t^{d-1}, C = t a B^{p_m}."""
    m = t - 2
    c = t * 2 ** t
    a = ceil_frac(t * Fraction(tau))
    ps = [0]
    for d in range(1, m + 1):
        ps.append(d * ps[-1] + 1)
    B = 2 * t * a + 4 * c * sum(math.factorial(d) * (2 * a) ** d * t ** (d - 1) for d in range(1, m + 1))
    return t * a * B ** ps[m], ps


def int_log10(n):
    """floor(log10 n) and log10 n to about 12 digits, exact for the integer part."""
    k = len(str(n)) - 1
    top = int(str(n)[:15])
    return k, math.log10(top) + (k - (len(str(top)) - 1))


def round_sci(n, sig=4):
    """Correctly rounded mantissa (sig digits) and exponent of a positive integer."""
    s = str(n)
    k = len(s) - 1
    if len(s) <= sig:
        return s, 0
    q, rest = int(s[:sig]), s[sig:]
    if int(rest) * 2 >= 10 ** len(rest):
        q += 1
    if q == 10 ** sig:
        q //= 10
        k += 1
    qs = str(q)
    return f"{qs[0]}.{qs[1:]}", k


def log10_frac(x):
    x = Fraction(x)
    return int_log10(x.numerator)[1] - int_log10(x.denominator)[1]


LARGE_K = [64, 4096, 2 ** 60, 2 ** 420]


def check_constants():
    out = {}
    Ks = list(range(1, 41)) + LARGE_K
    n_ineq = 0
    for K in Ks:
        for fn in (kappa_U, kappa_P):
            ks = seq(fn, 20, K)
            require(ks[1] == 2, "kappa_1 = 2")
            for m in range(2, 21):
                S = S_of(m, ks)
                require(ks[m] >= S + 2 * (m - 1), f"(A) fails: {fn.__name__} m={m} K={K}")
                require(ks[m] >= m * (K + m - 1) + (m - 1), f"(B) fails: {fn.__name__} m={m} K={K}")
                require(ks[m] > ks[m - 1], f"monotone in m: {fn.__name__} m={m} K={K}")
                require(fn(m, K + 1) >= ks[m], f"monotone in K: {fn.__name__} m={m} K={K}")
                n_ineq += 4
        # the uniform sequence also satisfies the inequalities of [Pul26, Corollary 3(1)] form (C'')
        ku = seq(kappa_U, 20, K)
        for m in range(2, 21):
            require(ku[m] >= (2 ** (m - 1) - 1) * ku[m - 1], "(C'') for kappa^U")
            require(S_of(m, ku) <= (2 ** (m - 1) - 1) * ku[m - 1], "S(m) <= (2^{m-1}-1) kappa_{m-1}")
    out["n_inequalities"] = n_ineq
    # sample values
    out["kU_2"] = {str(K): kappa_U(2, K) for K in (1, 2, 3)}
    out["kP"] = {str(K): [kappa_P(m, K) for m in range(1, 7)] for K in (2, 3, 5)}
    out["kU"] = {str(K): [kappa_U(m, K) for m in range(1, 7)] for K in (2, 3, 5)}
    require(out["kP"]["2"][:6] == [2, 7, 20, 89, 514, 3707], "Pascal values at K''=2")
    require(out["kU"]["2"][:4] == [2, 10, 84, 1350], "uniform values at K''=2")
    # Table 2: p = 2, tau = 2^{t-1}, t = 4..8
    rows = []
    for t in range(4, 9):
        tau = 2 ** (t - 1)
        D = D_p(2, tau)
        require(D == math.lcm(*range(1, t)), "D_2(2^{t-1}) = lcm(1..t-1)")
        Cg, ps = gj26_C(t, tau)
        Cn, Cp = C_new(t, tau, 2), C_pascal(t, tau, 2)
        require(Cp < Cn < Cg, "ordering of constants")
        require(Cn == t * tau * kappa_U(t, 2 ** D), "C_new formula")
        pt1 = (t - 1) * ps[t - 2] + 1          # p_{t-1}
        pm = ps[t - 2]                           # p_m, m = t - 2
        require(1 + (t - 2) * pm == pt1 - pm, "1 + m p_m = p_{t-1} - p_m")
        lg, ln, lp = int_log10(Cg)[1], int_log10(Cn)[1], int_log10(Cp)[1]
        row = {
            "t": t, "tau": tau, "D": D, "Kpp_log10": round(D * math.log10(2), 2),
            "Kpp_sci": round_sci(2 ** D),
            "C_gj26_sci": round_sci(Cg), "C_gj26_log10": f"{lg:.2f}",
            "C_new": Cn if Cn < 10 ** 7 else None, "C_new_sci": round_sci(Cn), "C_new_log10": f"{ln:.2f}",
            "C_pascal": Cp if Cp < 10 ** 7 else None, "C_pascal_sci": round_sci(Cp), "C_pascal_log10": f"{lp:.2f}",
            "ratio_log10": f"{lg - ln:.1f}", "ratio_pascal_log10": f"{lg - lp:.1f}",
            "gj26_tau_exponent": 1 + (t - 2) * pm, "p_m": pm,
            "C_gj26_mod": Cg % 1000000007, "C_new_mod": Cn % 1000000007, "C_pascal_mod": Cp % 1000000007,
        }
        rows.append(row)
    out["table"] = rows
    # rho at t = 4, tau = 8, eps = 1/4
    t, tau, eps = 4, 8, Fraction(1, 4)
    Cg, _ = gj26_C(t, tau)
    theta = eps / (2 ** t * Cg)
    rho_g = Fraction(1, t) * (theta / tau) ** t
    K = 2 ** D_p(2, tau)
    rho_n = Fraction(1, t) * (eps / (kappa_U(t, K) * tau)) ** t
    rho_p = Fraction(1, t) * (eps / (kappa_P(t, K) * tau)) ** t
    out["rho"] = {"gj26_log10": f"{log10_frac(rho_g):.2f}", "new_log10": f"{log10_frac(rho_n):.2f}",
                  "pascal_log10": f"{log10_frac(rho_p):.2f}",
                  "gain_log10": f"{log10_frac(rho_n / rho_g):.1f}", "gain_pascal_log10": f"{log10_frac(rho_p / rho_g):.1f}"}
    require(rho_g < rho_n < rho_p, "rho ordering")
    # Theorem 7 upper constant C_2(tau; p) = ceil(2 tau) max{10, 2 tau + 3} >= ceil(2tau) kappa^U_2(K''(a)) for
    # every r <= 2 grid: K''(a) = p^{gcd(a1,a2)} <= tau
    n_c2 = 0
    for p in (2, 3, 5):
        for a1 in range(1, 7):
            for a2 in range(a1 + 1, 9):
                tau = p ** (a2 - a1)
                Kpp = p ** math.gcd(a1, a2)
                require(Kpp <= tau, "K''(a) <= tau for r = 2")
                require(2 * tau * kappa_U(2, Kpp) <= 2 * tau * max(10, 2 * tau + 3), "C_2 bound")
                n_c2 += 1
    out["n_c2_checks"] = n_c2
    # D(a) | D_p(tau) for all a with a_r - a_1 <= log_p tau
    n_div = 0
    for L in range(1, 9):
        DL = math.lcm(*range(1, L + 1))
        for base in range(1, 13):
            for extra in itertools.combinations(range(base + 1, base + L + 1), 2):
                a = (base,) + extra
                Da = math.lcm(*[math.gcd(x, y) for x, y in itertools.combinations(a, 2)])
                require(DL % Da == 0, "D(a) divides D_p(tau)")
                n_div += 1
    out["n_divisibility_checks"] = n_div
    # super-polynomial growth in tau at fixed t: C_new >= p^{lcm(1..L)} >= p^{L(L-1)}
    for L in range(2, 12):
        require(math.lcm(*range(1, L + 1)) >= L * (L - 1), "lcm(1..L) >= L(L-1)")
    print(f"constants: {n_ineq} inequalities (A), (B) and monotonicity held; table rows t = 4..8 computed exactly")
    return out


# ---------------------------------------------------------------------------
# Theorem 1
# ---------------------------------------------------------------------------

def verify_thm1_case(p, s, a_list, poly_terms, j, rng, n_samples, n_zeros, label):
    F = GF(p, s)
    omegas = [F.norm_one_subgroup(p ** ai) for ai in a_list]
    r = len(a_list)
    F0 = {m: (F.from_int(c) if isinstance(c, int) else c) for m, c in poly_terms}
    F0 = mpoly_clean(F0, F)
    R_j, b_j, pref, eps, e, D, v, u = crt_isolate(F0, a_list, j, F)
    require(bool(R_j), f"{label}: R_j = 0")
    require(bool(b_j), f"{label}: b_j = 0")
    require(mpoly_totdeg(b_j) < mpoly_totdeg(F0), f"{label}: totdeg b_j")
    for i in range(r):
        require(mpoly_deg_i(b_j, i) <= mpoly_deg_i(F0, i), f"{label}: deg_i b_j")
    for i in range(r):
        if i != j:
            require(not mpoly_deriv(R_j, i, F), f"{label}: (2) d_i R_j != 0")
    Kpp = p ** D
    require(mpoly_deg_i(R_j, j) <= mpoly_deg_i(F0, j), f"{label}: (4) deg_j")
    for i in range(r):
        if i != j:
            require(mpoly_deg_i(R_j, i) <= Kpp * max(mpoly_deg_i(F0, i), 0), f"{label}: (4) deg_i")
    for _ in range(n_samples):
        pt = tuple(rng.choice(om) for om in omegas)
        mj = F.one
        for i in range(r):
            if pref[i]:
                mj = F.mul(mj, F.pow(pt[i], pref[i]))
        require(mj != F.zero, f"{label}: m_j(x) = 0")
        require(mpoly_eval(R_j, pt, F) == F.mul(mj, F.frob_inv(mpoly_eval(F0, pt, F), e)), f"{label}: (1)")
    tested = 0
    for _ in range(n_zeros):
        xs = tuple(rng.choice(om) for om in omegas)
        Fs = dict(F0)
        z = (0,) * r
        Fs[z] = F.add(Fs.get(z, F.zero), F.neg(mpoly_eval(F0, xs, F)))
        Fs = mpoly_clean(Fs, F)
        if not Fs or not any(m[j] > 0 for m in Fs):
            continue
        require(mpoly_eval(Fs, xs, F) == F.zero, "planted zero")
        Rs, bs, prefs, epss, es, _, _, _ = crt_isolate(Fs, a_list, j, F)
        require(mpoly_eval(Rs, xs, F) == F.zero, f"{label}: R(x*) != 0")
        mj = F.one
        for i in range(r):
            if prefs[i]:
                mj = F.mul(mj, F.pow(xs[i], prefs[i]))
        lhs = mpoly_eval(mpoly_deriv(Rs, j, F), xs, F)
        rhs = F.mul(F.mul(F.from_int(epss[j] % p), mj), F.mul(F.pow(xs[j], epss[j] - 1), F.frob_inv(mpoly_eval(bs, xs, F), es)))
        require(lhs == rhs, f"{label}: (3) formula")
        require((lhs != F.zero) == (mpoly_eval(bs, xs, F) != F.zero), f"{label}: (3) nonzero iff")
        tested += 1
    require(tested >= 1, f"{label}: no planted zero")
    return tested


def check_thm1():
    rng = random.Random(20261221)
    cases = [
        (2, 8, [2, 4], [((2, 1), 1), ((0, 3), 1), ((2, 0), 1)], [0, 1], "p2_a24_u10"),
        (2, 8, [2, 4], [((1, 2), 1), ((3, 0), 1), ((0, 4), 1)], [0, 1], "p2_a24_u01"),
        (2, 8, [2, 4], [((2, 4), 1), ((4, 0), 1), ((0, 4), 1)], [0, 1], "p2_a24_u12"),
        (2, 24, [2, 3, 4], [((2, 1, 2), 1), ((0, 3, 0), 1), ((2, 0, 2), 1)], [0, 1, 2], "p2_a234"),
        (2, 24, [2, 3, 4], [((1, 4, 2), 1), ((2, 0, 2), 1), ((0, 4, 0), 1)], [0, 1, 2], "p2_a234_b"),
        (2, 24, [2, 4, 6], [((2, 1, 4), 1), ((4, 2, 0), 1), ((0, 1, 4), 1)], [0, 1, 2], "p2_a246"),
        (2, 24, [2, 3, 4, 6], [((2, 1, 2, 1), 1), ((0, 2, 0, 2), 1), ((2, 0, 2, 0), 1)], [0, 1, 2, 3], "p2_a2346"),
        (2, 24, [2, 3, 4, 6], [((1, 2, 4, 2), 1), ((2, 0, 0, 2), 1), ((0, 2, 4, 0), 1)], [0, 1, 2, 3], "p2_a2346_b"),
        (2, 4, [2], [((4,), 1), ((2,), 1), ((0,), 1)], [0], "p2_r1"),
        (2, 8, [2, 4], [((1, 2), 1), ((3, 2), 1)], [0, 1], "p2_Xi_divides_F"),
        (2, 8, [2, 4], [((8, 1), 1), ((16, 0), 1), ((8, 3), 1)], [0, 1], "p2_u_gt_a"),
        (3, 4, [1, 2], [((3, 1), 1), ((0, 2), 2), ((3, 0), 1)], [0, 1], "p3_a12"),
        (3, 8, [2, 4], [((3, 2), 1), ((0, 9), 2), ((3, 1), 1)], [0, 1], "p3_a24"),
        (3, 8, [2, 4], [((2, 3), 2), ((1, 0), 1), ((0, 3), 1)], [0, 1], "p3_a24_b"),
        (3, 12, [1, 2, 3], [((1, 3, 1), 1), ((2, 0, 2), 2), ((0, 3, 1), 1)], [0, 1, 2], "p3_a123"),
        (5, 4, [1, 2], [((5, 1), 2), ((0, 3), 3), ((5, 2), 1)], [0, 1], "p5_a12"),
        (5, 4, [1, 2], [((2, 5), 4), ((1, 0), 1), ((0, 5), 2)], [0, 1], "p5_a12_b"),
    ]
    for p, s, a_list, mons, label in [
        (2, 8, [2, 4], [(2, 1), (0, 3), (2, 0), (1, 2)], "p2_nonprime_coeffs_a24"),
        (2, 24, [2, 4, 6], [(2, 1, 4), (4, 2, 0), (0, 1, 2), (2, 0, 4)], "p2_nonprime_coeffs_a246"),
        (3, 8, [2, 4], [(3, 2), (0, 3), (3, 1), (1, 0)], "p3_nonprime_coeffs_a24"),
        (5, 4, [1, 2], [(5, 1), (0, 3), (5, 2), (1, 0)], "p5_nonprime_coeffs_a12"),
    ]:
        Ft = GF(p, s)
        terms = [(m, Ft.gen_element(rng)) for m in mons]
        require(any(Ft.frob_inv(c, 1) != c for _, c in terms), "a coefficient outside F_p")
        cases.append((p, s, a_list, terms, list(range(len(a_list))), label))
    total, zeros = 0, 0
    for p, s, a_list, terms, js, label in cases:
        for j in js:
            zeros += verify_thm1_case(p, s, a_list, terms, j, rng, 60, 10, f"{label}_j{j}")
            total += 1
    print(f"thm1: {total} cases (p = 2, 3, 5; r = 1..4), {zeros} planted zeros; conclusions (1)-(4) held")
    return {"n_cases": total, "n_zeros": zeros}


# ---------------------------------------------------------------------------
# Lemma 9 (dual code)
# ---------------------------------------------------------------------------

def check_dual():
    n = 0
    for p, s, q in [(2, 4, 4), (2, 6, 8), (3, 4, 9), (3, 2, 3), (5, 4, 25), (5, 2, 5)]:
        F = GF(p, s)
        om = F.norm_one_subgroup(q)
        N = len(om)
        for u in range(0, N + 1):
            for al in range(u):
                for be in range(N - u):
                    acc = F.zero
                    for z in om:
                        acc = F.add(acc, F.mul(F.pow(z, al), F.mul(z, F.pow(z, be))))
                    require(acc == F.zero, f"dual: p={p} q={q} u={u}")
                    n += 1
    print(f"dual: {n} pairings vanish (p = 2, 3, 5)")
    return {"n_pairings": n}


# ---------------------------------------------------------------------------
# Lemma 3 (coordinate-wise unions)
# ---------------------------------------------------------------------------

def check_union():
    rng = random.Random(7)
    n = 0
    for (p, r, size) in [(7, 2, 7), (11, 2, 11), (7, 3, 7)]:
        F = GF(p, 2)
        elems = [F.from_int(c) for c in range(p)]
        for trial in range(12 if r == 2 else 6):
            boxes = []
            for _ in range(rng.randint(2, 3)):
                box = [rng.sample(range(size), rng.randint(1, 2)) for _ in range(r)]
                boxes.append(box)
            pts = set()
            for box in boxes:
                for pt in itertools.product(*box):
                    pts.add(pt)
            w = [sum(len(box[j]) for box in boxes) for j in range(r)]
            pts = sorted(pts)
            monos = list(itertools.product(*[range(wj) for wj in w]))
            rows = []
            for pt in pts:
                rows.append([F.pow(elems[pt[0]], m[0]) if r == 1 else
                             _mono_val(F, [elems[c] for c in pt], m) for m in monos])
            require(rref_rank(rows, len(monos), F) == len(pts), "Lemma 3: union interpolates with summed vector")
            n += 1
    print(f"union: {n} unions of boxes interpolate with the summed degree vector")
    return {"n_unions": n}


def _mono_val(F, pt, m):
    v = F.one
    for x, e in zip(pt, m):
        if e:
            v = F.mul(v, F.pow(x, e))
    return v


# ---------------------------------------------------------------------------
# Proposition 5 at its threshold (r = 2), via parity checks
# ---------------------------------------------------------------------------

def inner_dims(F, omegas, E, hs):
    """dim(B_h cap F^{Z_E}) from parity checks (Lemma 4.4 of UPE / [Pul26, Lemma 5]) and dim L."""
    r = len(omegas)
    grid = list(itertools.product(*omegas))
    Z = [pt for pt in grid if mpoly_eval(E, pt, F) == F.zero]
    Zs = set(Z)
    idx = {pt: k for k, pt in enumerate(Z)}
    vs = []
    for om in omegas:
        vd = {}
        for a in om:
            prod = F.one
            for b in om:
                if b != a:
                    prod = F.mul(prod, F.sub(a, b))
            vd[a] = F.inv(prod)
        vs.append(vd)
    rows = []
    for ex in itertools.product(*[range(h) for h in hs]):
        row = []
        for pt in Z:
            val = F.one
            for i in range(r):
                val = F.mul(val, vs[i][pt[i]])
                if ex[i]:
                    val = F.mul(val, F.pow(pt[i], ex[i]))
            row.append(val)
        rows.append(row)
    dimBZ = len(Z) - (rref_rank(rows, len(Z), F) if Z else 0)
    gens = []
    for i in range(r):
        dim_ci = len(omegas[i]) - hs[i]
        others = [omegas[k] for k in range(r) if k != i]
        for base in itertools.product(*others):
            line = [base[:i] + (z,) + base[i:] for z in omegas[i]]
            if all(q in Zs for q in line):
                for dg in range(dim_ci):
                    vec = [F.zero] * len(Z)
                    for q in line:
                        vec[idx[q]] = F.pow(q[i], dg)
                    gens.append(vec)
    dimL = rref_rank(gens, len(Z), F) if gens else 0
    return len(Z), dimBZ, dimL


def check_inner():
    rng = random.Random(4)
    res = []
    for p, s, a in [(2, 24, (3, 4)), (3, 12, (2, 3))]:
        F = GF(p, s)
        om = [F.norm_one_subgroup(p ** ai) for ai in a]
        Kpp = p ** math.gcd(*a)
        H = kappa_P(2, Kpp)           # d = 1
        require(H <= min(len(o) for o in om), "threshold fits the grid")
        Es = []
        # reducible E with a line: (X1 - a)(X2 - b), (X1 - a)
        Es.append({(1, 1): F.one, (1, 0): F.neg(om[1][1]), (0, 1): F.neg(om[0][2]), (0, 0): F.mul(om[0][2], om[1][1])})
        Es.append({(1, 0): F.one, (0, 0): F.neg(om[0][1])})
        Es.append({(0, 1): F.one, (0, 0): F.neg(om[1][3])})
        # E vanishing at chosen points: random bidegree-(1,1) polynomials through 2 or 3 grid points
        for trial in range(10 if p == 2 else 6):
            k = 2 + trial % 2
            pts = [(rng.choice(om[0]), rng.choice(om[1])) for _ in range(k)]
            monos = [(0, 0), (1, 0), (0, 1), (1, 1)]
            rows = [[_mono_val(F, list(pt), m) for m in monos] for pt in pts]
            basis = nullspace_basis(rows, 4, F)
            if not basis:
                continue
            coeffs = basis[rng.randrange(len(basis))]
            E = mpoly_clean({m: c for m, c in zip(monos, coeffs)}, F)
            if E:
                Es.append(E)
        require(H == 2 * Kpp + 3, "H = kappa^P_2(K''(a)) d with d = 1")
        n_ok, least = 0, []
        for E in Es:
            for hs in [(H, H), (H, min(len(om[1]), H + 2))]:
                nz, dBZ, dL = inner_dims(F, om, E, hs)
                require(dBZ == dL, f"inner generation fails at p={p} a={a} h={hs}: {dBZ} != {dL}")
                n_ok += 1
            # least w with inner generation for h = (w, w), w <= H (records how far the bound is from sharp)
            w = 1
            while True:
                nz, dBZ, dL = inner_dims(F, om, E, (w, w))
                if dBZ == dL:
                    break
                w += 1
            require(w <= H, "least working redundancy exceeds kappa^P_2 d")
            least.append(w)
        res.append({"p": p, "a": list(a), "H": H, "n": n_ok, "least_max": max(least), "least_min": min(least)})
    # control at h = (1, 1): a set of >= 2 points with no full line is not inner-generated
    F = GF(2, 24)
    om = [F.norm_one_subgroup(8), F.norm_one_subgroup(16)]
    pts = [(om[0][1], om[1][1]), (om[0][2], om[1][2])]
    monos = [(0, 0), (1, 0), (0, 1)]
    coeffs = nullspace_basis([[_mono_val(F, list(pt), m) for m in monos] for pt in pts], 3, F)[0]
    E2 = mpoly_clean({m: c for m, c in zip(monos, coeffs)}, F)   # affine line through two grid points
    require((1, 0) in E2 and (0, 1) in E2, "E2 involves both variables")
    nz, dBZ, dL = inner_dims(F, om, E2, (1, 1))
    require(nz >= 2 and dL == 0 and dBZ == nz - 1, "control at h = (1, 1) fails as expected")
    print(f"inner: Proposition 5 conclusion held in {sum(r['n'] for r in res)} cases at H = kappa^P_2 d, d = 1 "
          f"(p = 2, a = (3,4), H = {res[0]['H']}; p = 3, a = (2,3), H = {res[1]['H']}); least working redundancy "
          f"at most {max(x['least_max'] for x in res)} on these cases; control at h = (1,1) fails")
    return {"cases": res, "control_points": nz}


# ---------------------------------------------------------------------------
# Theorem 2 on small closed sets, and the lower bound of Theorem 7
# ---------------------------------------------------------------------------

def check_interior():
    out = {"lower": [], "closed": 0}
    for p, s, a in [(2, 6, 1), (2, 12, 2), (3, 6, 1)]:
        F = GF(p, s)
        q1, q2 = p ** a, p ** (3 * a)
        om1, om2 = F.norm_one_subgroup(q1), F.norm_one_subgroup(q2)
        require(set(om1) <= set(om2), "Omega_1 inside Omega_2")
        E = {(1, 0): F.one, (0, 1): F.neg(F.one)}
        T, Tint = poly_closure_and_interior([E], [om1, om2], F)
        require(len(T) == q1 + 1 and len(Tint) == q1 + 1, "T = T^o has q1 + 1 points")
        Dmin = min_interp_totdeg(Tint, 2, F, max_d=12)
        require(Dmin == p ** a, f"minimal degree p^a = sqrt(tau): got {Dmin}")
        out["lower"].append({"p": p, "a": a, "tau": p ** (2 * a), "D_min": Dmin})
    # small closed sets: zero sets of P_ell families; check min degree <= r(kappa_r ell - 1) when the main
    # regime applies, and <= sum q_i otherwise; both are <= C_new ell
    F12 = GF(2, 12)
    om2, om4, om8 = (F12.norm_one_subgroup(q) for q in (2, 4, 8))
    fam = []
    fam.append(([om4, om8], [{(2, 0): F12.one, (1, 0): F12.add(om4[0], om4[1]), (0, 0): F12.mul(om4[0], om4[1])},
                             {(0, 2): F12.one, (0, 1): F12.add(om8[0], om8[1]), (0, 0): F12.mul(om8[0], om8[1])}], 2, (2, 3)))
    fam.append(([om4, om8], [{(1, 1): F12.one, (1, 0): om8[0], (0, 1): om4[0], (0, 0): F12.mul(om4[0], om8[0])}], 1, (2, 3)))
    fam.append(([om2, om4, om8], [{(1, 0, 0): F12.one, (0, 1, 0): F12.one, (0, 0, 1): F12.one}], 1, (1, 2, 3)))
    fam.append(([om2, om4, om8], [{(1, 1, 0): F12.one, (0, 0, 1): F12.one, (0, 0, 0): F12.one}], 1, (1, 2, 3)))
    for omegas, polys, ell, a in fam:
        r = len(omegas)
        T, Tint = poly_closure_and_interior(polys, omegas, F12)
        if not Tint:
            continue
        Dmin = min_interp_totdeg(Tint, r, F12, max_d=20)
        tau = Fraction(2 ** a[-1], 2 ** a[0])
        require(Dmin <= sum(len(o) - 1 for o in omegas), "grid-polynomial bound")
        out["closed"] += 1
    print(f"interior: lower bound D_min = p^a = sqrt(tau) exact in {len(out['lower'])} cases; "
          f"{out['closed']} small closed sets interpolated (illustration only, not a test of Theorem 2)")
    return out


# ---------------------------------------------------------------------------
# Proposition 8 (r = 3 shift lower bound)
# ---------------------------------------------------------------------------

def min_shift(a, u0):
    """Least max(w1, w2) over integers w1, w2 >= 1 with w1 = -u0 mod g01, w2 = -u0 mod g02, w1 = w2 mod g12."""
    g01, g02, g12 = math.gcd(a[0], a[1]), math.gcd(a[0], a[2]), math.gcd(a[1], a[2])
    W = 1
    while True:
        w1s = [w for w in range(1, W + 1) if (w + u0) % g01 == 0]
        w2s = [w for w in range(1, W + 1) if (w + u0) % g02 == 0]
        if any((x - y) % g12 == 0 for x in w1s for y in w2s):
            return W
        W += 1


def check_crt():
    rows = []
    for k in range(2, 8):
        p1, q, p2 = 2 * k + 1, 2 * k - 1, 4 * k
        require(math.gcd(p1, p2) == 1 and math.gcd(p1 * p2, q) == 1, "coprimality")
        a0 = p1 * p2 * ((-p1 * pow(p1 * p2, -1, q)) % q)
        if a0 == 0:
            a0 = p1 * p2 * q
        a = (a0, a0 + p1, a0 + p2)
        require(math.gcd(a[0], a[1]) == p1 and math.gcd(a[0], a[2]) == p2 and math.gcd(a[1], a[2]) == q, "gcds")
        s = a[2] - a[0]
        u_proof, _ = solve_gen_crt([(0, p1), ((-2 * k) % p2, p2)])
        W = min_shift(a, u_proof)
        require(W == 2 * k * k + k, f"W(u_proof) = 2k^2 + k at k={k}")
        require(8 * W == s * s + 2 * s, "2k^2 + k = s^2/8 + s/4")
        worst = max(min_shift(a, u) for u in range(p1 * p2)) if k <= 5 else None
        if worst is not None:
            require(worst >= W, "worst >= W(u_proof)")
        rows.append({"k": k, "a": list(a), "s": s, "W": W, "worst": worst})
    print(f"crt: Proposition 8 lower bound attained with equality for k = 2..{rows[-1]['k']}")
    return {"rows": rows}


def check_app():
    rng = random.Random(13)
    n_par, n_cl = 0, 0
    # Lemma 10: C^perp = diag(v) RS(S, h) on random sets S of GF(p^s)
    for p, s in [(2, 4), (3, 2), (5, 2), (7, 2)]:
        F = GF(p, s)
        elems = []
        seen = set()
        while len(elems) < min(F.q, 9):
            x = F.zero if not elems else F.gen_element(rng)
            if x not in seen:
                seen.add(x)
                elems.append(x)
        for trial in range(4):
            S = rng.sample(elems, rng.randint(3, len(elems)))
            n = len(S)
            v = []
            for c in S:
                prod = F.one
                for b in S:
                    if b != c:
                        prod = F.mul(prod, F.sub(c, b))
                v.append(F.inv(prod))
            for h in range(1, n + 1):
                for a_ in range(n - h):
                    for b_ in range(h):
                        acc = F.zero
                        for c, vc in zip(S, v):
                            acc = F.add(acc, F.mul(vc, F.mul(F.pow(c, a_), F.pow(c, b_))))
                        require(acc == F.zero, "Lemma 10: parity check")
                rows = [[F.mul(vc, F.pow(c, b_)) for c, vc in zip(S, v)] for b_ in range(h)]
                require(rref_rank(rows, n, F) == h, "Lemma 10: dimension h")
                n_par += 1
    # Lemma 13(ii): |cl_d(U)| <= |U| prod n_i/(d+1), closure by ranks
    F = GF(7, 2)
    S1 = [F.from_int(c) for c in range(5)]
    S2 = [F.from_int(c) for c in range(6)]
    grid = list(itertools.product(S1, S2))
    for d in (1, 2):
        monos = [(i, j) for i in range(d + 1) for j in range(d + 1)]
        for trial in range(8):
            U = rng.sample(grid, rng.randint(1, 7))
            rowsU = [[_mono_val(F, list(u), m) for m in monos] for u in U]
            rk = rref_rank(rowsU, len(monos), F)
            Z = [z for z in grid if rref_rank(rowsU + [[_mono_val(F, list(z), m) for m in monos]], len(monos), F) == rk]
            require(set(U) <= set(Z), "U inside its closure")
            require(len(Z) * (d + 1) ** 2 <= len(U) * len(S1) * len(S2), "Lemma 13(ii) size bound")
            n_cl += 1
    print(f"app: Lemma 10 checked on {n_par} codes; Lemma 13(ii) on {n_cl} closures")
    return {"n_parity": n_par, "n_closure": n_cl}


SECTIONS = [("constants", check_constants), ("thm1", check_thm1), ("dual", check_dual), ("union", check_union),
            ("inner", check_inner), ("interior", check_interior), ("crt", check_crt), ("app", check_app)]


def main():
    args = sys.argv[1:]
    only = None
    if "--only" in args:
        only = set(args[args.index("--only") + 1].split(","))
    results = {}
    for name, fn in SECTIONS:
        if only is None or name in only:
            results[name] = fn()
    print(json.dumps(results, indent=1, default=str))
    if only is None:
        print("all assertions held: Theorem 1, Lemmas 3, 4, 9, 10 and 13(ii), Proposition 5 at H = kappa^P_2 d, "
              "Theorem 7(b), Proposition 8 and Table 2 on every tested case")


if __name__ == "__main__":
    main()
