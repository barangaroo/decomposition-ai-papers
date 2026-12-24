#!/usr/bin/env python3
"""Exact checks of the ring case (Z/p^rZ and Galois-ring GR(p^r, d) qudits) on small instances.

Checks, in exact arithmetic over Z/p^rZ and GR(p^r, d), the identities behind thm:chainring,
lem:dlv-ring, lem:grs-ring, lem:signs, lem:ringbinom, lem:teich, lem:split, lem:trace, thm:rings,
prop:occupancy and lem:moduli, for p^r in {4, 8, 9} and s in {3, 4}. It does not check the paper's
proofs or its asymptotic statements. No floating point is used.
Run: python3 -B check_rings.py  (--base: r = 1 only; --mutate: mutation tests).
Expected last line: check_rings: all assertions passed
"""
import functools
import math
import random
import sys
from fractions import Fraction
from itertools import combinations, product

import common

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


# ---------------------------------------------------------------------------
# Exact Galois Ring GR(p^r, deg) arithmetic: elements are tuples mod p^r
# ---------------------------------------------------------------------------
class GaloisRing:
    def __init__(self, p, r, irred_coeffs):
        """irred_coeffs = (c_0, ..., c_d) monic (c_d = 1) irreducible mod p."""
        self.p = p
        self.r = r
        self.mod = p ** r
        self.d = len(irred_coeffs) - 1
        assert irred_coeffs[-1] % self.mod == 1
        self.poly = tuple(c % self.mod for c in irred_coeffs)
        self.zero = (0,) * self.d
        self.one = (1,) + (0,) * (self.d - 1)
        self.q = p ** self.d
        self.M = self.q - 1

    def add(self, a, b):
        m = self.mod
        return tuple((x + y) % m for x, y in zip(a, b))

    def sub(self, a, b):
        m = self.mod
        return tuple((x - y) % m for x, y in zip(a, b))

    def neg(self, a):
        m = self.mod
        return tuple((-x) % m for x in a)

    def scale(self, c, a):
        m = self.mod
        c %= m
        return tuple((c * x) % m for x in a)

    def mul(self, a, b):
        m, d, poly = self.mod, self.d, self.poly
        acc = [0] * (2 * d - 1)
        for i in range(d):
            ai = a[i]
            if ai:
                for j in range(d):
                    acc[i + j] += ai * b[j]
        for k in range(2 * d - 2, d - 1, -1):
            fk = acc[k] % m
            if fk:
                base = k - d
                for j in range(d + 1):
                    acc[base + j] -= fk * poly[j]
        return tuple(x % m for x in acc[:d])

    def pow(self, a, e):
        res = self.one
        base = a
        while e > 0:
            if e & 1:
                res = self.mul(res, base)
            base = self.mul(base, base)
            e >>= 1
        return res

    def is_unit(self, a):
        return any(x % self.p != 0 for x in a)

    def inv(self, a):
        # Inverse in F_{p^d} (a^(q-2) mod p), then Newton-Hensel lifting
        assert self.is_unit(a), f"non-unit in GR: {a}"
        x = self.pow(a, self.q - 2)
        # x * a === 1 (mod p); Newton lift: x <- x * (2 - a * x) doubles precision each step
        two = (2 % self.mod,) + (0,) * (self.d - 1)
        k = 1
        while k < self.r:
            x = self.mul(x, self.sub(two, self.mul(a, x)))
            k *= 2
        assert self.mul(a, x) == self.one
        return x

    def teich(self, a):
        cur = a
        for _ in range(self.r - 1):
            cur = self.pow(cur, self.q)
        return cur

    def frob_lift(self, a):
        """Ring automorphism of GR(p^r, d) lifting x -> x^p on F_{p^d}."""
        # The image of the generator u is the root of h(X) congruent to u^p mod p,
        # found by Hensel lifting (u itself need not be a Teichmuller element).
        if not hasattr(self, "_u_frob"):
            u = (0, 1) + (0,) * (self.d - 2)
            # Evaluate h(X) and h'(X) in R
            def eval_h(x):
                acc = self.zero
                for c in reversed(self.poly):
                    acc = self.add(self.mul(acc, x), (c,) + (0,) * (self.d - 1))
                return acc

            def eval_hp(x):
                acc = self.zero
                for deg in range(self.d, 0, -1):
                    c = (deg * self.poly[deg]) % self.mod
                    acc = self.add(self.mul(acc, x), (c,) + (0,) * (self.d - 1))
                return acc

            y = self.pow(u, self.p)
            for _ in range(self.r):
                hy = eval_h(y)
                hpy = eval_hp(y)
                y = self.sub(y, self.mul(hy, self.inv(hpy)))
            assert eval_h(y) == self.zero
            self._u_frob = y
        res = self.zero
        up = self.one
        for c in a:
            if c:
                res = self.add(res, self.scale(c, up))
            up = self.mul(up, self._u_frob)
        return res

    def trace(self, a):
        """Tr_{GR(p^r, d) / Z/p^rZ}(a) = sum_{j=0}^{d-1} sigma^j(a), lies in Z/p^rZ."""
        tot = self.zero
        cur = a
        for _ in range(self.d):
            tot = self.add(tot, cur)
            cur = self.frob_lift(cur)
        assert all(x == 0 for x in tot[1:]), f"trace not in base ring: {tot}"
        return tot[0]

    def mod_p_eq(self, a, b):
        return all((x - y) % self.p == 0 for x, y in zip(a, b))

    def mat_inv(self, M):
        """Invert square matrix over GR(p^r, d) via Gauss-Jordan (fails if not invertible mod p)."""
        n = len(M)
        A = [list(row) + [self.one if i == j else self.zero for j in range(n)] for i, row in enumerate(M)]
        for col in range(n):
            hit = next((r for r in range(col, n) if self.is_unit(A[r][col])), None)
            assert hit is not None, "matrix not invertible mod p"
            A[col], A[hit] = A[hit], A[col]
            iv = self.inv(A[col][col])
            A[col] = [self.mul(iv, x) for x in A[col]]
            for r in range(n):
                if r != col and A[r][col] != self.zero:
                    fac = A[r][col]
                    A[r] = [self.sub(A[r][j], self.mul(fac, A[col][j])) for j in range(2 * n)]
        invM = [row[n:] for row in A]
        # Verify M * invM = I
        for i in range(n):
            for j in range(n):
                s = self.zero
                for k in range(n):
                    s = self.add(s, self.mul(M[i][k], invM[k][j]))
                assert s == (self.one if i == j else self.zero)
        return invM


def find_teich_gen(GR):
    """Find generator g of Teichmuller subgroup mu_{p^d - 1} in GR^x."""
    divs = []
    M = GR.M
    x = M
    q = 2
    while q * q <= x:
        if x % q == 0:
            divs.append(q)
            while x % q == 0:
                x //= q
        q += 1
    if x > 1:
        divs.append(x)
    # Simple elements first
    candidates = [(0, 1) + (0,) * (GR.d - 2)]
    for coeffs in product(range(GR.p), repeat=GR.d):
        if any(coeffs):
            candidates.append(coeffs)
    for c in candidates:
        g = GR.teich(c)
        if g == GR.zero:
            continue
        if GR.pow(g, M) != GR.one:
            continue
        if all(GR.pow(g, M // q) != GR.one for q in divs):
            return g
    raise RuntimeError("no Teichmuller generator found")


# ---------------------------------------------------------------------------
# Base case r = 1
# ---------------------------------------------------------------------------
def check_base():
    rho = Fraction(1, 100)
    rho_1 = Fraction(1, 1) / ((Fraction(1) + Fraction(1) / rho) ** 1 - 1)
    assert rho_1 == rho
    # GR(2, 6) = GF(64) with u^6 + u + 1 = 0: Frobenius digit identity (lem:frobenius, r = 1)
    F64 = GaloisRing(2, 1, (1, 1, 0, 0, 0, 0, 1))
    g = find_teich_gen(F64)
    K1 = [F64.zero] + [F64.pow(g, 21 * i) for i in range(3)]
    a = F64.pow(g, 5)
    ep = 19
    for c in K1:
        lhs = F64.pow(F64.sub(c, a), ep)
        rhs = F64.one
        for j in range(6):
            if (ep >> j) & 1:
                rhs = F64.mul(rhs, F64.sub(F64.pow(c, 2 ** (j % 2)), F64.pow(a, 2 ** j)))
        assert lhs == rhs
    # CCZ_2 stabilizers over Z/2Z: 3 generators, 8 distinct eigenvalue triples
    check_ccz_stabilizers(2, 1)
    print("base case r = 1: rho_1 = rho, Frobenius digit identity in GF(64), CCZ_2 stabilizers checked")


# ---------------------------------------------------------------------------
# [1] thm:chainring: chain-ring product-expansion transfer
# ---------------------------------------------------------------------------
def check_1_chain_ring_pe(mutate=None):
    # The formula rho_r = 1/((1 + 1/rho)^r - 1) recovers rho at r = 1 and decreases in r
    rho = Fraction(1, 7)
    vals = [Fraction(1) / ((Fraction(1) + Fraction(1) / rho) ** r - 1) for r in range(1, 5)]
    assert vals[0] == rho
    assert all(vals[i] > vals[i + 1] > 0 for i in range(3))
    # Two-direction product with C_1 = C_2 = span{(1,1,1)} (length 3, distance 3), a direct summand
    # of (Z/p^rZ)^3. Codewords of B_h are the 3x3 matrices (rm[i] + cm[j]); rho over F_p is
    # computed exactly by enumerating B_h(F_p), and p-adic peeling over Z/p^rZ is checked against
    # the bound (1 + 1/rho)^r - 1.
    def check_pe_ring(p, r):
        mod = p ** r

        def decompose_fp(mat):
            """Minimum weight |rm| + |cm| over decompositions mat = (rm[i] + cm[j]) over F_p."""
            best = (999, None, None)
            for rmask in product(range(p), repeat=3):
                # Subtract rmask[i] from row i; every column must then be constant mod p
                ok = True
                colv = [0, 0, 0]
                for j in range(3):
                    diffs = [(mat[i][j] - rmask[i]) % p for i in range(3)]
                    if diffs[0] == diffs[1] == diffs[2]:
                        colv[j] = diffs[0]
                    else:
                        ok = False
                        break
                if ok:
                    wt = sum(1 for x in rmask if x) + sum(1 for x in colv if x)
                    if wt < best[0]:
                        best = (wt, list(rmask), colv)
            assert best[0] < 999
            return best

        # Exact rho over F_p from all nonzero codewords of B_h(F_p)
        rho_fp = Fraction(1, 1)
        for rm in product(range(p), repeat=3):
            for cm in product(range(p), repeat=3):
                mat = [[(rm[i] + cm[j]) % p for j in range(3)] for i in range(3)]
                w = sum(1 for i in range(3) for j in range(3) if mat[i][j])
                if w == 0:
                    continue
                bwt, _, _ = decompose_fp(mat)
                # normalized: (bwt/3) <= rho^(-1) * (w/9)  <=>  rho <= w / (3 * bwt)
                rho_fp = min(rho_fp, Fraction(w, 3 * bwt))
        assert rho_fp > 0
        # Peeling on 250 codewords of B_h(Z/p^rZ), including one adversarial p-adic word
        rng = random.Random(1000 + p * 10 + r)
        max_ratio = Fraction(0)
        peel_growth_seen = False
        for idx in range(250):
            if idx == 0 and p == 2 and r == 2:
                # rm = (1, 2, 0), cm = (1, 0, 0): entry (0, 0) equals 2, zero mod 2 but nonzero mod 4
                rm = [1, 2, 0]
                cm = [1, 0, 0]
            else:
                rm = [rng.randrange(mod) for _ in range(3)]
                cm = [rng.randrange(mod) for _ in range(3)]
            x = [[(rm[i] + cm[j]) % mod for j in range(3)] for i in range(3)]
            wx0 = sum(1 for i in range(3) for j in range(3) if x[i][j])
            if wx0 == 0:
                continue
            cur = [row[:] for row in x]
            Y_rm = [0, 0, 0]
            Y_cm = [0, 0, 0]
            mu0 = Fraction(wx0, 9)
            mu_prev = mu0
            for t in range(r):
                cbar = [[cur[i][j] % p for j in range(3)] for i in range(3)]
                wbar = sum(1 for i in range(3) for j in range(3) if cbar[i][j])
                bwt, rbar, cbar_v = decompose_fp(cbar)
                assert Fraction(bwt, 3) <= (Fraction(1) / rho_fp) * Fraction(wbar, 9)
                for i in range(3):
                    Y_rm[i] = (Y_rm[i] + (p ** t) * rbar[i]) % mod
                for j in range(3):
                    Y_cm[j] = (Y_cm[j] + (p ** t) * cbar_v[j]) % mod
                z = [[(cur[i][j] - rbar[i] - cbar_v[j]) % mod for j in range(3)] for i in range(3)]
                assert all(z[i][j] % p == 0 for i in range(3) for j in range(3))
                if t + 1 < r:
                    nxt = [[0 if z[i][j] == 0 else (z[i][j] // p) for j in range(3)] for i in range(3)]
                    mu_nxt = Fraction(sum(1 for i in range(3) for j in range(3) if nxt[i][j]), 9)
                    if mu_nxt > mu_prev:
                        peel_growth_seen = True
                    assert mu_nxt <= (Fraction(1) + Fraction(1) / rho_fp) * mu_prev
                    cur = nxt
                    mu_prev = mu_nxt
            # Exact reconstruction in Z/p^rZ
            for i in range(3):
                for j in range(3):
                    assert (Y_rm[i] + Y_cm[j]) % mod == x[i][j]
            peeled_bwt = sum(1 for v in Y_rm if v) + sum(1 for v in Y_cm if v)
            ratio = Fraction(peeled_bwt, 3) / mu0
            max_ratio = max(max_ratio, ratio)
            bound = (Fraction(1) + Fraction(1) / rho_fp) ** r - 1
            if mutate == "M1_naive_rho_r_eq_rho":
                bound = Fraction(1) / rho_fp
            assert ratio <= bound, f"p={p}, r={r}: ratio={ratio} > bound={bound}"
        return rho_fp, max_ratio, peel_growth_seen

    r2, m2, g2 = check_pe_ring(2, 2)
    r3, m3, g3 = check_pe_ring(3, 2)
    r23, m23, g23 = check_pe_ring(2, 3)
    assert g2 and g3 and g23, "expected support growth during peeling"
    # Direct summand: every x in (Z/4Z)^3 with 2x in span{(1,1,1)} has x mod 2 in span{(1,1,1)}
    for x in product(range(4), repeat=3):
        tx = tuple((2 * v) % 4 for v in x)
        if tx[0] == tx[1] == tx[2]:
            xm = tuple(v % 2 for v in x)
            assert xm[0] == xm[1] == xm[2]
    # Tightness witness over Z/4Z (rho_1 = 5/9): rm = (0, 1, 2), cm = (0, 2, 3) gives
    # [[0,2,3],[1,3,0],[2,0,1]] of weight 6 whose minimum decomposition weight is 4, ratio 2 > 9/5
    opt_mat = [[0, 2, 3], [1, 3, 0], [2, 0, 1]]
    opt_w = sum(1 for i in range(3) for j in range(3) if opt_mat[i][j])
    min_bwt = 999
    for rm_o in product(range(4), repeat=3):
        colv_o = []
        ok_o = True
        for j in range(3):
            diffs = [(opt_mat[i][j] - rm_o[i]) % 4 for i in range(3)]
            if diffs[0] == diffs[1] == diffs[2]:
                colv_o.append(diffs[0])
            else:
                ok_o = False
                break
        if ok_o:
            min_bwt = min(min_bwt, sum(1 for v in rm_o if v) + sum(1 for v in colv_o if v))
    assert r2 == Fraction(5, 9)
    assert opt_w == 6 and min_bwt == 4 and Fraction(3 * min_bwt, opt_w) == Fraction(2, 1) > Fraction(1) / r2
    print(f"thm:chainring: peeling bound checked over Z/4Z (rho_1 = {r2}, largest peeled ratio {m2}), "
          f"Z/9Z (rho_1 = {r3}), Z/8Z (rho_1 = {r23}); tightness witness ratio 2 > 9/5 over Z/4Z")


# ---------------------------------------------------------------------------
# [2] lem:dlv-ring, lem:grs-ring, lem:signs over Z/p^rZ
# ---------------------------------------------------------------------------
def check_2_dlv_ring(mutate=None):
    # (a) lem:dlv-ring: min over v != 0 of Pr_{alpha in (Z/p^rZ)^2}[alpha . v != 0] equals 1 - 1/p >= 1/2
    for p, r in ((2, 2), (2, 3), (3, 2)):
        mod = p ** r
        min_pr = Fraction(1, 1)
        for v in product(range(mod), repeat=2):
            if v == (0, 0):
                continue
            nz = sum(1 for a in product(range(mod), repeat=2) if (a[0] * v[0] + a[1] * v[1]) % mod != 0)
            pr = Fraction(nz, mod * mod)
            min_pr = min(min_pr, pr)
        tgt = Fraction(p - 1, p)
        if mutate == "M2_wrong_alpha_prob_p2":
            assert min_pr > tgt
        assert min_pr == tgt and min_pr >= Fraction(1, 2)

    # (b) lem:grs-ring: over GR(4, 2) and GR(9, 2), C^perp = D^(-1) diag(v) RS_R(S, n-k) for C = D RS_R(S, k)
    for p, r, irred in ((2, 2, (1, 1, 1)), (3, 2, (1, 0, 1))):
        GR = GaloisRing(p, r, irred)
        g = find_teich_gen(GR)
        S = [GR.zero] + [GR.pow(g, i) for i in range(GR.M)]  # Teichmuller set with 0, injective mod p
        n = len(S)
        k = 2
        # Lagrange weights v_c = prod_{c' != c} (c - c')^(-1)
        vs = []
        for c in S:
            pr = GR.one
            for cp in S:
                if cp != c:
                    pr = GR.mul(pr, GR.sub(c, cp))
            vs.append(GR.inv(pr))
        # sum_c v_c c^d = 0 for 0 <= d < n - 1 and = 1 for d = n - 1
        for d in range(n):
            tot = GR.zero
            for c, vc in zip(S, vs):
                tot = GR.add(tot, GR.mul(vc, GR.pow(c, d)))
            assert tot == (GR.one if d == n - 1 else GR.zero)
        # Orthogonality of D RS(S, k) and D^(-1) diag(v) RS(S, n-k)
        D = [GR.pow(g, i + 1) for i in range(n)]
        Di = [GR.inv(x) for x in D]
        for d1 in range(k):
            for d2 in range(n - k):
                ip = GR.zero
                for i in range(n):
                    c1 = GR.mul(D[i], GR.pow(S[i], d1))
                    c2 = GR.mul(GR.mul(Di[i], vs[i]), GR.pow(S[i], d2))
                    ip = GR.add(ip, GR.mul(c1, c2))
                assert ip == GR.zero

    # (c) lem:signs over Z/4Z, Z/8Z, Z/9Z for s = 3, 4: incidence diamond, delta^2 = 0 and the
    #     sign in Dinur-Lin-Vidick Claims 8.7-8.8
    def check_koszul_ring(mod, s):
        # Incidence sign on subsets I of {0..s-1} (bitmasks) with endpoint sign +1 or -1
        def eps(I_mask, i, end_sgn):
            pos = bin(I_mask & ((1 << i) - 1)).count("1")
            return (-1 if (pos & 1) else 1) * end_sgn

        # Diamond identity for every I and every i < j not in I
        for I_mask in range(1 << s):
            for i in range(s):
                if (I_mask >> i) & 1:
                    continue
                for j in range(i + 1, s):
                    if (I_mask >> j) & 1:
                        continue
                    for si in (-1, 1):
                        for sj in (-1, 1):
                            p1 = eps(I_mask | (1 << i), i, si) * eps(I_mask | (1 << i) | (1 << j), j, sj)
                            p2 = eps(I_mask | (1 << j), j, sj) * eps(I_mask | (1 << i) | (1 << j), i, si)
                            if mutate == "M4_drop_koszul_sign_ring" and mod == 9:
                                p1, p2 = si * sj, si * sj
                            assert (p1 + p2) % mod == 0

        rng = random.Random(2000 + mod * 10 + s)

        def delta(w_dict, deg_from):
            """Signed coboundary from deg_from-subsets to (deg_from + 1)-subsets of {0..s-1}."""
            out = {}
            for m in range(1 << s):
                if bin(m).count("1") != deg_from + 1:
                    continue
                val = 0
                for i in range(s):
                    if (m >> i) & 1:
                        sub = m ^ (1 << i)
                        val = (val + eps(m, i, 1) * w_dict.get(sub, 0)) % mod
                out[m] = val
            return out

        # Draw w on (s-2)-subsets until 2 delta(w) != 0, so that the sign check below is not vacuous
        for _attempt in range(100):
            w = {m: rng.randrange(mod) for m in range(1 << s) if bin(m).count("1") == s - 2}
            d1 = delta(w, s - 2)
            if any((2 * x) % mod != 0 for x in d1.values()):
                break
        d2 = delta(d1, s - 1)
        assert all(v == 0 for v in d2.values())
        # Sign check: y = delta(v) for random v on (s-3)-subsets is a nonzero cocycle built without w.
        # z := w + y has delta(z) = delta(w); z - w is a cocycle; z + w has image 2 delta(w) != 0.
        v = {m: rng.randrange(1, mod) for m in range(1 << s) if bin(m).count("1") == s - 3}
        y = delta(v, s - 3)
        assert any(x != 0 for x in y.values())
        z = {m: (w[m] + y[m]) % mod for m in w}
        assert delta(z, s - 2) == d1
        z_minus = {m: (z[m] - w[m]) % mod for m in z}
        assert all(x == 0 for x in delta(z_minus, s - 2).values())
        assert any((2 * x) % mod != 0 for x in d1.values())
        image_plus = delta({m: (z[m] + w[m]) % mod for m in z}, s - 2)
        assert image_plus == {m: (2 * x) % mod for m, x in d1.items()}
        assert any(x != 0 for x in image_plus.values())

    for mod in (4, 8, 9):
        for s in (3, 4):
            check_koszul_ring(mod, s)
    print("lem:dlv-ring: min Pr[alpha . v != 0] = 1 - 1/p over (Z/p^rZ)^2 for p^r in {4, 8, 9}; "
          "lem:grs-ring: GRS duals over GR(4,2), GR(9,2); lem:signs: diamond, delta^2 = 0, Claim 8.8 sign over Z/4Z, Z/8Z, Z/9Z")


# ---------------------------------------------------------------------------
# [3] lem:ringbinom, lem:teich, ring Fourier idempotents, lem:split
# ---------------------------------------------------------------------------
def check_3_teich_frob_and_fourier(mutate=None):
    # (a) lem:ringbinom: x = y (mod p) implies x^{p^{r-1}} = y^{p^{r-1}} (mod p^r), exhaustively
    for p, r in ((2, 2), (2, 3), (3, 2), (3, 3)):
        mod = p ** r
        e = p ** (r - 1)
        for x in range(mod):
            for y in range(mod):
                if (x - y) % p == 0:
                    assert pow(x, e, mod) == pow(y, e, mod)

    # (b) lem:teich: Teichmuller p^(r-1) Frobenius-digit identity in GR(4, 6), GR(8, 6), GR(9, 6)
    configs = [
        ("GR(4,6)", 2, 2, (1, 1, 0, 0, 0, 0, 1), 1, (2, 3), [0, 1, 5, 19, 42, 62]),
        ("GR(8,6)", 2, 3, (1, 1, 0, 0, 0, 0, 1), 1, (2, 3), [0, 1, 7, 29, 62]),
        # u^6 + u + 2 is irreducible over F_3 (checked independently in stress_rings.py)
        ("GR(9,6)", 3, 2, (2, 1, 0, 0, 0, 0, 1), 1, (2, 3), [0, 1, 11, 200, 727]),
    ]
    # |K| = Q^(s-1) mod p^r is not 1 for t = 1, s = 4: 3^3 mod 4, 3^3 mod 8, 8^3 mod 9
    assert (27 % 4 == 3) and (27 % 8 == 3) and (512 % 9 == 8)
    for name, p, r, poly, f, ms, eps_list in configs:
        GR = GaloisRing(p, r, poly)
        g = find_teich_gen(GR)
        P = p ** f
        M = GR.M
        pr1 = p ** (r - 1)
        a = GR.pow(g, 5)
        for mi in ms:
            assert GR.pow(a, P ** mi) != a
        for mi in ms:
            step = M // (P ** mi - 1)
            # Up to 12 elements of the Teichmuller subring of order P^mi, plus 0
            Ki = [GR.zero] + [GR.pow(g, step * i) for i in range(min(P ** mi - 1, 12))]
            for ep in eps_list:
                e = ep if (mutate == "M3_drop_pr_minus_1_frob" and name == "GR(4,6)" and ep == 1) else (pr1 * ep) % M
                digits = []  # base-P digits of ep
                tmp = ep
                for _ in range(6):
                    digits.append(tmp % P)
                    tmp //= P
                for c in Ki:
                    lhs = GR.pow(GR.teich(GR.sub(c, a)), e)
                    rhs = GR.one
                    for j, dj in enumerate(digits):
                        if dj:
                            base_t = GR.sub(GR.pow(c, P ** (j % mi)), GR.pow(a, P ** j))
                            rhs = GR.mul(rhs, GR.pow(base_t, pr1 * dj))
                    assert lhs == rhs, f"{name} ep={ep} mi={mi} c={c}: {lhs} != {rhs}"

    # (c) lem:fourier over R = GR(4, 2), GR(9, 2): idempotents with Q^(-1), and [chi]^s = |K| [chi]
    for p, r, irred, t, s in ((2, 2, (1, 1, 1), 1, 4), (3, 2, (1, 0, 1), 1, 4), (3, 2, (1, 0, 1), 2, 3)):
        GR = GaloisRing(p, r, irred)
        g = find_teich_gen(GR)
        M = GR.M
        Q = M ** t
        assert Q % p != 0
        Q_inv = pow(Q, -1, GR.mod)
        if mutate == "M5_assume_Q_eq_1_GR9" and p == 3 and r == 2 and t == 1:
            Q_inv = 1
        # |K| = Q^(s-1) = (-1)^(t(s-1)) (mod p)
        K_sz = Q ** (s - 1)
        assert (K_sz - ((-1) ** (t * (s - 1)))) % p == 0
        K_inv = pow(K_sz, -1, GR.mod)
        assert (K_sz * K_inv) % GR.mod == 1
        H = list(product(range(M), repeat=t))

        def chi(alpha, x):
            ex = sum(a_i * x_i for a_i, x_i in zip(alpha, x)) % M
            return GR.pow(g, ex)

        # Idempotents e_alpha for all alpha (t = 1) or the first 8 (t = 2)
        alphas = H if t == 1 else H[:8]
        e_map = {}
        for a in alphas:
            e_map[a] = {x: GR.scale(Q_inv, chi(a, tuple((-xi) % M for xi in x))) for x in H}
        # Resolution of the identity when all alpha are present
        if t == 1:
            for x in H:
                s_val = GR.zero
                for a in alphas:
                    s_val = GR.add(s_val, e_map[a][x])
                assert s_val == (GR.one if x == (0,) else GR.zero), f"sum e_alpha != 1 at x={x}: {s_val}"
        # Eigenvalue property [h] e_alpha = chi_alpha(h) e_alpha
        h0 = tuple(1 for _ in range(t))
        for a in alphas:
            for x in H:
                shifted = tuple((x_i - h0_i) % M for x_i, h0_i in zip(x, h0))
                assert e_map[a][shifted] == GR.mul(chi(a, h0), e_map[a][x])
        # [chi_alpha]^s = Q^(s-1) [chi_alpha] = |K| [chi_alpha] (s-fold convolution)
        a = alphas[1]
        cur = {x: chi(a, x) for x in H}
        for _ in range(s - 1):
            nxt = {x: GR.zero for x in H}
            for x in H:
                for y in H:
                    z = tuple((x_i + y_i) % M for x_i, y_i in zip(x, y))
                    nxt[z] = GR.add(nxt[z], GR.mul(cur[x], chi(a, y)))
            cur = nxt
        for x in H:
            assert cur[x] == GR.scale(K_sz, chi(a, x))

    # (d) lem:split: closed-form M^(-1) dual functional after deleting a row, and pi o iota = id_{R^S}
    for p, r, irred in ((2, 2, (1, 1, 1)), (3, 2, (1, 0, 1))):
        GR = GaloisRing(p, r, irred)
        g = find_teich_gen(GR)
        # 4x2 matrix A = [r0^T; A'] where A' has the invertible 2x2 submatrix M (rows 1, 2)
        A = [
            [GR.pow(g, 1), GR.pow(g, 2)],
            [GR.one, GR.pow(g, 1)],
            [GR.one, GR.one],
            [GR.zero, GR.pow(g, 1)],
        ]
        M_sub = [A[1], A[2]]
        Minv = GR.mat_inv(M_sub)
        # lam = [1, -(r0^T M^(-1))[0], -(r0^T M^(-1))[1], 0]
        r0_Minv = [GR.zero, GR.zero]
        for j in range(2):
            for k in range(2):
                r0_Minv[j] = GR.add(r0_Minv[j], GR.mul(A[0][k], Minv[k][j]))
        lam = [GR.one, GR.neg(r0_Minv[0]), GR.neg(r0_Minv[1]), GR.zero]
        for j in range(2):
            s_val = GR.zero
            for i in range(4):
                s_val = GR.add(s_val, GR.mul(lam[i], A[i][j]))
            assert s_val == GR.zero
        assert lam[0] == GR.one
        # Information set S of size 2 for the character evaluation matrix G_{a, x} = chi_a(x)
        S_idx = [0, 1]  # g^0, g^1
        M_S = [[GR.pow(g, a * x) for x in S_idx] for a in range(2)]
        MS_inv = GR.mat_inv(M_S)
        # Systematic basis F_z(w) = delta_{z, w} on S
        F_vals = []
        for z in range(2):
            row = [GR.zero] * GR.M
            for x in range(GR.M):
                acc = GR.zero
                for a in range(2):
                    acc = GR.add(acc, GR.mul(MS_inv[z][a], GR.pow(g, a * x)))
                row[x] = acc
            assert row[S_idx[0]] == (GR.one if z == 0 else GR.zero)
            assert row[S_idx[1]] == (GR.one if z == 1 else GR.zero)
            F_vals.append(row)
        # T_S(F_x, F_y, F_z) = 1_{x=y=z} in GR(p^r, 2)
        for x, y, z in product(range(2), repeat=3):
            acc = GR.zero
            for w in S_idx:
                acc = GR.add(acc, GR.mul(GR.mul(F_vals[x][w], F_vals[y][w]), F_vals[z][w]))
            assert acc == (GR.one if x == y == z else GR.zero)
    print("lem:ringbinom: checked exhaustively for p^r in {4, 8, 9, 27}; lem:teich: digit identity in GR(4,6), GR(8,6), GR(9,6); "
          "lem:fourier and lem:split checked over GR(4,2), GR(9,2)")


# ---------------------------------------------------------------------------
# [4] lem:trace, thm:rings: trace-dual bases, CCZ_{p^r} stabilizers, teleportation, repetition
# ---------------------------------------------------------------------------
def check_ccz_stabilizers(p, r):
    mod = p ** r
    N_states = mod ** 3
    # S1 = X1 CZ_{2,3}, S2 = X2 CZ_{1,3}, S3 = X3 CZ_{1,2} on computational basis states;
    # phase exponents in Z/modZ stand for w^e with w = exp(2 pi i / mod).
    for x1, x2, x3 in product(range(mod), repeat=3):
        # S1 S2 |x1, x2, x3>: S2 gives w^(x1 x3) |x1, x2+1, x3>, then S1 gives w^((x2+1) x3) |x1+1, x2+1, x3>
        # S2 S1 |x1, x2, x3>: S1 gives w^(x2 x3) |x1+1, x2, x3>, then S2 gives w^((x1+1) x3) |x1+1, x2+1, x3>
        assert (x1 * x3 + (x2 + 1) * x3 - x2 * x3 - (x1 + 1) * x3) % mod == 0
        assert (x1 * x2 + (x3 + 1) * x2 - x3 * x2 - (x1 + 1) * x2) % mod == 0
        assert (x2 * x1 + (x3 + 1) * x1 - x3 * x1 - (x2 + 1) * x1) % mod == 0
    # Eigenvalues w^(-z_i) on Z^z |CCZ_{mod}>
    eigs = set()
    for z1, z2, z3 in product(range(mod), repeat=3):
        # The amplitude of |x1, x2, x3> in Z^z |CCZ> is w^(x1 x2 x3 + z1 x1 + z2 x2 + z3 x3); S1 maps
        # |x> to w^(x2 x3) |x + e1>, so the coefficient of |y> changes by w^(-z1). Checked at three points y.
        sample = [(0, 0, 0), (1, 2 % mod, 3 % mod), (mod - 1, mod - 1, 1)]
        for y1, y2, y3 in sample:
            e1 = (((y1 - 1) * y2 * y3 + z1 * (y1 - 1) + y2 * y3) - (y1 * y2 * y3 + z1 * y1)) % mod
            e2 = (((y2 - 1) * y1 * y3 + z2 * (y2 - 1) + y1 * y3) - (y1 * y2 * y3 + z2 * y2)) % mod
            e3 = (((y3 - 1) * y1 * y2 + z3 * (y3 - 1) + y1 * y2) - (y1 * y2 * y3 + z3 * y3)) % mod
            assert e1 == (-z1) % mod and e2 == (-z2) % mod and e3 == (-z3) % mod
        eigs.add(((-z1) % mod, (-z2) % mod, (-z3) % mod))
    assert len(eigs) == N_states


def check_4_trace_distill_rep():
    # (a) lem:trace: trace-dual Z/p^rZ-bases (1, theta_2) and (theta_1^*, theta_2^*) in GR(4,2), GR(8,2), GR(9,2)
    for name, p, r, irred in (
        ("GR(4,2)", 2, 2, (1, 1, 1)),
        ("GR(8,2)", 2, 3, (1, 1, 1)),
        ("GR(9,2)", 3, 2, (1, 0, 1)),
    ):
        GR = GaloisRing(p, r, irred)
        th = [GR.one, (0, 1)]
        # Gram matrix G_{ij} = Tr(th_i th_j) in Z/p^rZ
        G = [[GR.trace(GR.mul(th[i], th[j])) for j in range(2)] for i in range(2)]
        detG = (G[0][0] * G[1][1] - G[0][1] * G[1][0]) % GR.mod
        assert detG % p != 0, f"{name}: Gram matrix not invertible mod p: {G}"
        di = pow(detG, -1, GR.mod)
        Ginv = [
            [(G[1][1] * di) % GR.mod, (-G[0][1] * di) % GR.mod],
            [(-G[1][0] * di) % GR.mod, (G[0][0] * di) % GR.mod],
        ]
        th_star = [GR.add(GR.scale(Ginv[i][0], th[0]), GR.scale(Ginv[i][1], th[1])) for i in range(2)]
        for i in range(2):
            for j in range(2):
                tr_ij = GR.trace(GR.mul(th[i], th_star[j]))
                assert tr_ij == (1 if i == j else 0)
        # gamma_tr = theta_1^* gives phi(1) = 1 and phi(theta_2) = 0
        gamma_tr = th_star[0]
        assert GR.trace(GR.mul(gamma_tr, GR.one)) == 1
        assert GR.trace(GR.mul(gamma_tr, th[1])) == 0

    # (b) thm:rings: CCZ_{p^r} stabilizers with 64, 512, 729 distinct eigenvalue triples
    for p, r in ((2, 2), (2, 3), (3, 2)):
        check_ccz_stabilizers(p, r)

    # (c) Teleportation identity over Z/4Z, Z/8Z, Z/9Z:
    #     (x1+m1)(x2+m2)(x3+m3) - m1 x2 x3 - m2 x1 x3 - m3 x1 x2 - m1 m2 x3 - m1 m3 x2 - m2 m3 x1 - m1 m2 m3 = x1 x2 x3
    for p, r in ((2, 2), (2, 3), (3, 2)):
        mod = p ** r
        rng = random.Random(3000 + mod)
        pts = list(product(range(mod), repeat=6)) if mod == 4 else [tuple(rng.randrange(mod) for _ in range(6)) for _ in range(600)]
        for x1, x2, x3, m1, m2, m3 in pts:
            raw = (x1 + m1) * (x2 + m2) * (x3 + m3)
            corr = m1 * x2 * x3 + m2 * x1 * x3 + m3 * x1 * x2 + m1 * m2 * x3 + m1 * m3 * x2 + m2 * m3 * x1 + m1 * m2 * m3
            assert (raw - corr - x1 * x2 * x3) % mod == 0
        # M_c: x -> c x is a bijection of Z/p^rZ exactly when c is a unit
        for c in range(1, mod):
            image_size = len({(c * x) % mod for x in range(mod)})
            assert (image_size == mod) == (c % p != 0)
        # Clifford correction at s = 3: f(x) = prod (x_i + m_i) - prod x_i has zero mixed third
        # difference in (x1, x2, x3), i.e. no x1 x2 x3 term. At s = 4 with m = (1, 0, 0, 0) the mixed
        # third difference in (x2, x3, x4) equals 1, so the correction has the cubic term m1 x2 x3 x4.
        def mixed_third_difference(func, positions, length):
            total = 0
            for bits in product((0, 1), repeat=3):
                x = [0] * length
                for pos, b in zip(positions, bits):
                    x[pos] = b
                total += (-1) ** (3 - sum(bits)) * func(x)
            return total % mod

        for m in ((1, 0, 0), (1, 2 % mod, 3 % mod), (mod - 1, 1, mod - 1)):
            f3 = lambda x, m=m: (math.prod(x[i] + m[i] for i in range(3)) - math.prod(x)) % mod
            assert mixed_third_difference(f3, (0, 1, 2), 3) == 0
        m4 = (1, 0, 0, 0)
        f4 = lambda x: (math.prod(x[i] + m4[i] for i in range(4)) - math.prod(x)) % mod
        assert mixed_third_difference(f4, (1, 2, 3), 4) == 1

    # (d) Repetition checks Z_a Z_{a+1}^(-1) over Z/4Z and Z/9Z preserve X and Z distances
    for mod in (4, 9):
        R = 3
        # An X-vector commuting with Z_0 Z_1^(-1) and Z_1 Z_2^(-1) has x0 = x1 = x2 (mod mod)
        valid_x = [v for v in product(range(mod), repeat=R) if (v[0] - v[1]) % mod == 0 and (v[1] - v[2]) % mod == 0]
        assert len(valid_x) == mod and all(v == (0,) * R or all(x != 0 for x in v) for v in valid_x)
        # A Z-vector (b0, b1, b2) differs from (b0+b1+b2, 0, 0) by a combination of (1,-1,0) and (0,1,-1)
        for b in product(range(mod), repeat=R):
            s_b = sum(b) % mod
            # b - (s_b, 0, 0) = (-b1-b2, b1, b2) = (-b1-b2)*(1,-1,0) + (-b2)*(0,1,-1)
            c1 = (-b[1] - b[2]) % mod
            c2 = (-b[2]) % mod
            assert (b[0] - s_b - c1) % mod == 0
            assert (b[1] + c1 - c2) % mod == 0
            assert (b[2] + c2) % mod == 0
    print("lem:trace: trace-dual bases over GR(4,2), GR(8,2), GR(9,2); thm:rings: CCZ_{p^r} stabilizers with 64, 512, 729 "
          "eigenvalue triples, teleportation identity, cubic term at s = 4, repetition checks")


# ---------------------------------------------------------------------------
# [5] prop:occupancy, lem:moduli, thm:chainring constants
# ---------------------------------------------------------------------------
def kappa_seq(P, mmax):
    """Constants of doi:10.5281/zenodo.25461804, Corollary 3:
    kappa_1(P) = 2, kappa_2(P) = 2P + 3, kappa_m(P) = sum_{k=1}^{m-1} C(m-1, k-1) kappa_k(P) + 2(m-1)."""
    K = {1: 2, 2: 2 * P + 3}
    for m in range(3, mmax + 1):
        K[m] = sum(math.comb(m - 1, k - 1) * K[k] for k in range(1, m)) + 2 * (m - 1)
    return K


def check_5_occupancy_moduli_constants(mutate=None):
    # (a) kappa_m(P)
    K2 = kappa_seq(2, 6)
    assert K2[3] == 20 and K2[4] == 89 and K2[6] == 3707
    assert (K2[2], K2[3], K2[4], K2[5], K2[6]) == (7, 20, 89, 514, 3707)
    assert kappa_seq(3, 4)[3] == 24
    assert (kappa_seq(3, 4)[2], kappa_seq(3, 4)[4]) == (9, 107)
    K5 = kappa_seq(5, 4)
    assert (K5[2], K5[3], K5[4]) == (13, 32, 143)

    # (b) thm:chainring: exact rho_r = 1/((1 + 1/rho_1)^r - 1) for s = 3, nu = 1/8,
    #     rho_1 = (1/3) (1/(8 kappa_3(P)))^3
    for p, r, f in ((2, 1, 1), (2, 2, 1), (2, 3, 1), (3, 1, 1), (3, 2, 1), (5, 1, 1)):
        P = p ** f
        K3 = kappa_seq(P, 3)[3]
        rho1 = Fraction(1, 3) * (Fraction(1, 8 * K3) ** 3)
        rho_r = Fraction(1) / ((Fraction(1) + Fraction(1) / rho1) ** r - 1)
        assert rho_r > 0 and (r == 1) == (rho_r == rho1)
        if P == 2:
            assert rho1 == Fraction(1, 12288000)
            if r == 2:
                assert rho_r == Fraction(1, 12288000 * 12288002)

    # (c) prop:occupancy: for GR(9, 6), M = 9^3 - 1 = 728 is even. At D = 8, delta = 1/10:
    #     2 D delta - 1 = 3/5 and 2 h(delta) = (1/5) log(10^10 / 9^9); multiplying by 5 and
    #     exponentiating gives the integer comparison 3^3 * 9^9 > 10^10 > 2^3 * 9^9.
    assert (9 ** 3 - 1) % 2 == 0
    lhs_base = 3 if mutate == "M6_use_log3_even_M_GR" else 2
    assert (lhs_base ** 3) * (9 ** 9) < 10 ** 10
    assert (3 ** 3) * (9 ** 9) > 10 ** 10

    # (d) lem:moduli: primorial moduli m_i = r + (i-1) L_s, r = 1 mod L_s, pairwise coprime (s = 3..6)
    for s in (3, 4, 5, 6):
        Ls = 1
        for ell in range(2, s):
            if all(ell % q != 0 for q in range(2, ell)):
                Ls *= ell
        rext = 1 + 10 * Ls
        ms = [rext + i * Ls for i in range(s)]
        for a, b in combinations(ms, 2):
            assert math.gcd(a, b) == 1
    print(f"prop:occupancy: 2^3 * 9^9 < 10^10 < 3^3 * 9^9 for even M = 728; lem:moduli: s in {{3, 4, 5, 6}}; "
          f"thm:chainring: kappa_3(2) = {K2[3]}, kappa_4(2) = {K2[4]}, kappa_6(2) = {K2[6]}, rho_1 = 1/12288000 for P = 2")


MUTANTS = [
    (name, functools.partial(fn, mutate=name))
    for name, fn in (
        ("M1_naive_rho_r_eq_rho", check_1_chain_ring_pe),
        ("M2_wrong_alpha_prob_p2", check_2_dlv_ring),
        ("M3_drop_pr_minus_1_frob", check_3_teich_frob_and_fourier),
        ("M4_drop_koszul_sign_ring", check_2_dlv_ring),
        ("M5_assume_Q_eq_1_GR9", check_3_teich_frob_and_fourier),
        ("M6_use_log3_even_M_GR", check_5_occupancy_moduli_constants),
    )
]


def run_mutants():
    """Run every mutation; each must be rejected by an AssertionError. Returns the count."""
    killed = 0
    for name, fn in MUTANTS:
        try:
            fn()
        except AssertionError:
            killed += 1
            print(f"{name}: killed")
        else:
            raise AssertionError(f"mutation {name} was not rejected")
    assert killed == len(MUTANTS)
    print(f"check_rings: {killed} of {len(MUTANTS)} mutations killed")
    return killed


def main():
    args = sys.argv[1:]
    if args == ["--base"]:
        check_base()
    elif args == ["--mutate"]:
        run_mutants()
    else:
        assert args == [], f"unknown arguments: {args}"
        check_base()
        check_1_chain_ring_pe()
        check_2_dlv_ring()
        check_3_teich_frob_and_fourier()
        check_4_trace_distill_rep()
        check_5_occupancy_moduli_constants()
    print("check_rings: all assertions passed")


if __name__ == "__main__":
    main()
