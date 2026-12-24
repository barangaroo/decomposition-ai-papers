#!/usr/bin/env python3
"""Independent recomputation for the ring case, written separately from check_rings.py (no shared code).

Checks in exact arithmetic over Z/p^rZ, F_2[x]/(x^3) and GR(p^r, d), on small instances: irreducibility
of the defining polynomials; exact product-expansion constants and peeling (thm:chainring); signs and a
contracting homotopy on torsion cochains (lem:signs); lem:fourier, lem:split, lem:ringbinom; a Z/4Z
example with torsion, M_c teleportation and twirling (thm:rings); lem:frobenius with P = 4. It does not
check the paper's proofs or asymptotic statements. No floating point is used.
Run: python3 -B stress_rings.py   Expected last line: stress_rings: all assertions passed
"""
import math
import random
import sys
from fractions import Fraction
from itertools import product

import common

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


class GR:
    def __init__(self, p, r, poly):
        self.p, self.r, self.mod = p, r, p ** r
        self.d = len(poly) - 1
        assert poly[-1] % self.mod == 1
        self.poly = tuple(c % self.mod for c in poly)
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
        return tuple((c * x) % m for x in a)

    def mul(self, a, b):
        m, d, poly = self.mod, self.d, self.poly
        buf = [0] * (2 * d - 1)
        for i in range(d):
            for j in range(d):
                buf[i + j] += a[i] * b[j]
        for k in range(2 * d - 2, d - 1, -1):
            c = buf[k] % m
            if c:
                for j in range(d + 1):
                    buf[k - d + j] -= c * poly[j]
        return tuple(x % m for x in buf[:d])

    def pow(self, a, e):
        res, b = self.one, a
        while e:
            if e & 1:
                res = self.mul(res, b)
            b = self.mul(b, b)
            e >>= 1
        return res

    def is_unit(self, a):
        return any(x % self.p != 0 for x in a)

    def inv(self, a):
        assert self.is_unit(a)
        x = self.pow(a, self.q - 2)
        two = (2 % self.mod,) + (0,) * (self.d - 1)
        for _ in range(self.r):
            x = self.mul(x, self.sub(two, self.mul(a, x)))
        assert self.mul(a, x) == self.one
        return x

    def teich(self, a):
        res = a
        for _ in range(self.r - 1):
            res = self.pow(res, self.q)
        return res

    def mat_inv(self, M):
        n = len(M)
        A = [list(row) + [self.one if i == j else self.zero for j in range(n)] for i, row in enumerate(M)]
        for c in range(n):
            piv = next(r for r in range(c, n) if self.is_unit(A[r][c]))
            A[c], A[piv] = A[piv], A[c]
            iv = self.inv(A[c][c])
            A[c] = [self.mul(iv, x) for x in A[c]]
            for r in range(n):
                if r != c and A[r][c] != self.zero:
                    f = A[r][c]
                    A[r] = [self.sub(A[r][j], self.mul(f, A[c][j])) for j in range(2 * n)]
        invM = [row[n:] for row in A]
        for i in range(n):
            for j in range(n):
                s = self.zero
                for k in range(n):
                    s = self.add(s, self.mul(M[i][k], invM[k][j]))
                assert s == (self.one if i == j else self.zero)
        return invM


def is_irred_mod_p(poly, p):
    """Exact Rabin/brute-force irreducibility check of monic poly over F_p (deg <= 6)."""
    d = len(poly) - 1
    assert poly[-1] % p == 1
    def pmod(a, b):
        a = [x % p for x in a]
        b = [x % p for x in b]
        while len(b) > 1 and b[-1] == 0:
            b.pop()
        while len(a) >= len(b) and any(a):
            while len(a) > 1 and a[-1] == 0:
                a.pop()
            if len(a) < len(b):
                break
            coef = (a[-1] * pow(b[-1], -1, p)) % p
            shift = len(a) - len(b)
            for j in range(len(b)):
                a[shift + j] = (a[shift + j] - coef * b[j]) % p
            while len(a) > 1 and a[-1] == 0:
                a.pop()
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return tuple(a)

    for deg in range(1, d // 2 + 1):
        for low in product(range(p), repeat=deg):
            div = low + (1,)
            if pmod(poly, div) == (0,):
                return False
    return True


def test_irreducibility():
    for name, poly, p in [
        ("u^2+u+1 mod 2", (1, 1, 1), 2),
        ("u^2+1 mod 3", (1, 0, 1), 3),
        ("u^6+u+1 mod 2", (1, 1, 0, 0, 0, 0, 1), 2),
        ("u^6+u+2 mod 3", (2, 1, 0, 0, 0, 0, 1), 3),
    ]:
        assert is_irred_mod_p(poly, p), f"reducible: {name}"
    # Control: u^2 + 1 = (u + 1)^2 mod 2 is reducible
    assert not is_irred_mod_p((1, 0, 1), 2)
    print("stress_rings: u^2+u+1 (mod 2), u^2+1 (mod 3), u^6+u+1 (mod 2), u^6+u+2 (mod 3) irreducible")


def test_chainring():
    """thm:chainring for C_1 = C_2 = span{(1,1,1)}: exact rho over Z/4Z and Z/8Z from all
    decompositions, compared with the lower bound 1/((1 + 1/rho_1)^r - 1)."""
    def exact_rho(mod, n=3):
        # Minimal decomposition weight for every word (rm[i] + cm[j]) of B_h(Z/modZ)
        worst_ratio = Fraction(0)
        worst_ex = None
        min_wt = {}
        for rm in product(range(mod), repeat=n):
            bwt_r = sum(1 for x in rm if x != 0)
            for cm in product(range(mod), repeat=n):
                bwt = bwt_r + sum(1 for x in cm if x != 0)
                mat = tuple((rm[i] + cm[j]) % mod for i in range(n) for j in range(n))
                prev = min_wt.get(mat)
                if prev is None or bwt < prev:
                    min_wt[mat] = bwt
        for mat, bwt in min_wt.items():
            w = sum(1 for x in mat if x != 0)
            if w == 0:
                continue
            # ratio = (sum_i n_i |A_i|_i) / |x| = (n * bwt) / w
            ratio = Fraction(n * bwt, w)
            if ratio > worst_ratio:
                worst_ratio = ratio
                worst_ex = (mat, bwt, w)
        return Fraction(1) / worst_ratio, worst_ratio, worst_ex

    rho_f2, inv_f2, ex_f2 = exact_rho(2)
    rho_z4, inv_z4, ex_z4 = exact_rho(4)
    rho_z8, inv_z8, ex_z8 = exact_rho(8)
    print(f"stress_rings thm:chainring: C = span{{(1,1,1)}}: F_2 rho = {rho_f2}, Z/4Z rho = {rho_z4}, Z/8Z rho = {rho_z8}")
    print(f"stress_rings thm:chainring: extremal Z/4Z word {ex_z4[0]}, decomposition weight {ex_z4[1]}, weight {ex_z4[2]}")
    assert rho_f2 == Fraction(5, 9)
    # The word rm = (1, 2, 0), cm = (1, 0, 0) over Z/4Z has weight 7
    adv_mat = [[(rm + cm) % 4 for cm in (1, 0, 0)] for rm in (1, 2, 0)]
    adv_w = sum(1 for r in adv_mat for x in r if x != 0)
    assert adv_w == 7
    # Lower bound of thm:chainring for r = 2, 3
    assert rho_z4 >= Fraction(1) / ((1 + inv_f2) ** 2 - 1)
    assert rho_z8 >= Fraction(1) / ((1 + inv_f2) ** 3 - 1)

    # Length-2 code span{(1,1)} over F_2, Z/4Z, F_3, Z/9Z
    rho_f2_2, _, _ = exact_rho(2, n=2)
    rho_z4_2, _, _ = exact_rho(4, n=2)
    rho_f3_2, _, _ = exact_rho(3, n=2)
    rho_z9_2, _, _ = exact_rho(9, n=2)
    assert rho_z4_2 >= Fraction(1) / ((1 + 1 / rho_f2_2) ** 2 - 1)
    assert rho_z9_2 >= Fraction(1) / ((1 + 1 / rho_f3_2) ** 2 - 1)
    print(f"stress_rings thm:chainring: C = span{{(1,1)}}: F_2 rho = {rho_f2_2}, Z/4Z rho = {rho_z4_2}; F_3 rho = {rho_f3_2}, Z/9Z rho = {rho_z9_2}")

    # The direct-summand hypothesis matters: C = {(x, y) in (Z/4Z)^2 : x = y mod 2} contains
    # (2, 0) = 2 (1, 0), but (1, 0) mod 2 is not in C mod 2 = span{(1, 1)}.
    C = [(x, y) for x in range(4) for y in range(4) if (x - y) % 2 == 0]
    C_mod2 = {(x % 2, y % 2) for x, y in C}
    assert (2, 0) in C and C_mod2 == {(0, 0), (1, 1)} and (1, 0) not in C_mod2

    # Peeling over the chain ring F_2[x]/(x^3) (r = 3), C = span{(1,1,1)}, rho_1 = 5/9.
    # Elements (a0, a1, a2) stand for a0 + a1 pi + a2 pi^2 with pi^3 = 0.
    def f2x_add(a, b):
        return tuple((x ^ y) for x, y in zip(a, b))

    rng = random.Random(77)
    max_ratio = Fraction(0)
    for _ in range(300):
        rm = [(rng.randrange(2), rng.randrange(2), rng.randrange(2)) for _ in range(3)]
        cm = [(rng.randrange(2), rng.randrange(2), rng.randrange(2)) for _ in range(3)]
        x = [[f2x_add(rm[i], cm[j]) for j in range(3)] for i in range(3)]
        w0 = sum(1 for i in range(3) for j in range(3) if x[i][j] != (0, 0, 0))
        if w0 == 0:
            continue
        # Peel the pi^0, pi^1, pi^2 layers
        cur = [row[:] for row in x]
        Y_rm = [[0, 0, 0] for _ in range(3)]
        Y_cm = [[0, 0, 0] for _ in range(3)]
        for t in range(3):
            cbar = [[cur[i][j][0] for j in range(3)] for i in range(3)]
            best = (999, None, None)
            for rmask in product(range(2), repeat=3):
                colv = [0, 0, 0]
                ok = True
                for j in range(3):
                    d = [(cbar[i][j] ^ rmask[i]) for i in range(3)]
                    if d[0] == d[1] == d[2]:
                        colv[j] = d[0]
                    else:
                        ok = False
                        break
                if ok:
                    wt = sum(rmask) + sum(colv)
                    if wt < best[0]:
                        best = (wt, list(rmask), colv)
            _, rb, cb = best
            for i in range(3):
                Y_rm[i][t] = rb[i]
                Y_cm[i][t] = cb[i]
            cur = [[(cur[i][j][1], cur[i][j][2], 0) for j in range(3)] for i in range(3)]
        for i in range(3):
            for j in range(3):
                assert tuple(Y_rm[i][k] ^ Y_cm[j][k] for k in range(3)) == x[i][j]
        bwt = sum(1 for v in Y_rm if any(v)) + sum(1 for v in Y_cm if any(v))
        ratio = Fraction(3 * bwt, w0)
        max_ratio = max(max_ratio, ratio)
    bound3 = (1 + inv_f2) ** 3 - 1
    assert max_ratio <= bound3
    print(f"stress_rings thm:chainring: F_2[x]/(x^3) peeling: largest ratio {max_ratio} <= bound {bound3}")

    # s = 3 product of span{(1,1)} codes on the 2x2x2 cube
    def exact_rho_s3(mod):
        min_bwt = {}
        for r1 in product(range(mod), repeat=4):  # indexed by (j, k)
            w1 = sum(1 for v in r1 if v)
            for r2 in product(range(mod), repeat=4):  # indexed by (i, k)
                w2 = w1 + sum(1 for v in r2 if v)
                for r3 in product(range(mod), repeat=4):  # indexed by (i, j)
                    w = w2 + sum(1 for v in r3 if v)
                    arr = tuple((r1[j*2+k] + r2[i*2+k] + r3[i*2+j]) % mod for i in range(2) for j in range(2) for k in range(2))
                    prev = min_bwt.get(arr)
                    if prev is None or w < prev:
                        min_bwt[arr] = w
        worst = Fraction(0)
        for arr, bwt in min_bwt.items():
            wt = sum(1 for x in arr if x)
            if wt:
                worst = max(worst, Fraction(2 * bwt, wt))
        return Fraction(1) / worst, worst

    r1_s3, inv1_s3 = exact_rho_s3(2)
    # Optimal decompositions over F_2
    opt2 = {}
    for r1 in product(range(2), repeat=4):
        for r2 in product(range(2), repeat=4):
            for r3 in product(range(2), repeat=4):
                bwt = sum(r1) + sum(r2) + sum(r3)
                arr = tuple((r1[j*2+k] ^ r2[i*2+k] ^ r3[i*2+j]) for i in range(2) for j in range(2) for k in range(2))
                if arr not in opt2 or bwt < opt2[arr][0]:
                    opt2[arr] = (bwt, r1, r2, r3)
    rng = random.Random(303)
    bound2_s3 = (1 + inv1_s3) ** 2 - 1
    max_s3 = Fraction(0)
    for _ in range(1000):
        r1 = [rng.randrange(4) for _ in range(4)]
        r2 = [rng.randrange(4) for _ in range(4)]
        r3 = [rng.randrange(4) for _ in range(4)]
        x = [(r1[j*2+k] + r2[i*2+k] + r3[i*2+j]) % 4 for i in range(2) for j in range(2) for k in range(2)]
        w0 = sum(1 for v in x if v)
        if not w0:
            continue
        cur = x[:]
        Y1, Y2, Y3 = [0]*4, [0]*4, [0]*4
        for t in range(2):
            cbar = tuple(v % 2 for v in cur)
            _, a1, a2, a3 = opt2[cbar]
            for idx in range(4):
                Y1[idx] = (Y1[idx] + (2**t)*a1[idx]) % 4
                Y2[idx] = (Y2[idx] + (2**t)*a2[idx]) % 4
                Y3[idx] = (Y3[idx] + (2**t)*a3[idx]) % 4
            z = [(cur[i*4+j*2+k] - a1[j*2+k] - a2[i*2+k] - a3[i*2+j]) % 4 for i in range(2) for j in range(2) for k in range(2)]
            assert all(v % 2 == 0 for v in z)
            cur = [0 if v == 0 else v // 2 for v in z]
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    assert (Y1[j*2+k] + Y2[i*2+k] + Y3[i*2+j]) % 4 == x[i*4+j*2+k]
        bwt = sum(1 for v in Y1 if v) + sum(1 for v in Y2 if v) + sum(1 for v in Y3 if v)
        ratio = Fraction(2 * bwt, w0)
        max_s3 = max(max_s3, ratio)
    assert max_s3 <= bound2_s3
    print(f"stress_rings thm:chainring: s = 3, n = 2: F_2 rho = {r1_s3}; Z/4Z peeling largest ratio {max_s3} <= bound {bound2_s3}")


def test_signs_ring():
    """lem:signs over Z/4Z, Z/8Z, Z/9Z on a single s-cube: the shift-sign identity for eta_f,
    partial_L E_f = 0 on a torsion scalar, and a contracting homotopy for the cube complex
    applied to torsion cocycles."""
    for name, mod, s in [("Z/4Z", 4, 3), ("Z/8Z", 8, 3), ("Z/9Z", 9, 3), ("Z/4Z", 4, 4), ("Z/9Z", 9, 4)]:
        def eps(I_mask, i, end_sgn):
            pos = bin(I_mask & ((1 << i) - 1)).count("1")
            return (-1 if (pos & 1) else 1) * end_sgn

        # Faces of [0,1]^s are pairs (I_mask, v_mask) with v_mask supported outside I_mask.
        # Endpoint sign at coordinate i with bit b: b = 0 gives -1, b = 1 gives +1.
        def faces_of_dim(dim):
            out = []
            for I in range(1 << s):
                if bin(I).count("1") == dim:
                    free_bits = [i for i in range(s) if not ((I >> i) & 1)]
                    for vals in product((0, 1), repeat=len(free_bits)):
                        v = 0
                        for b, val in zip(free_bits, vals):
                            v |= (val << b)
                        out.append((I, v))
            return out

        def covers(f, g):
            """(i, end_sgn) if g is obtained from f by activating direction i, else None."""
            If, vf = f
            Ig, vg = g
            diff = If ^ Ig
            if (If & Ig) != If or bin(diff).count("1") != 1:
                return None
            i = diff.bit_length() - 1
            inactive_g = ((1 << s) - 1) ^ Ig
            if (vf & inactive_g) != (vg & inactive_g):
                return None
            b = (vf >> i) & 1
            return (i, -1 if b == 0 else 1)

        # Vertex-dependent local maps: unimodular rows h_{i,b} = (1, c) with kernel vectors (-c, 1)
        h = {}
        hp = {}
        for i in range(s):
            for b in (0, 1):
                c = (i * 2 + b + 1) % mod
                if mod == 4 and c == 2:
                    c = 3
                h[(i, b)] = (1, c)
                hp[(i, b)] = ((-c) % mod, 1)
                assert (1 * ((-c) % mod) + c * 1) % mod == 0

        # eta_f(u) = (-1)^{#{(a, b) : a in I_f, b in I_u \ I_f, a < b}}
        def eta(f, u):
            If = f[0]
            Iu_minus_If = u[0] ^ If
            cnt = 0
            for a in range(s):
                if (If >> a) & 1:
                    for b in range(s):
                        if ((Iu_minus_If >> b) & 1) and a < b:
                            cnt += 1
            return -1 if (cnt & 1) else 1

        for p_dim in range(s):
            for f in faces_of_dim(p_dim):
                for j_dim in range(p_dim, s):
                    for u in faces_of_dim(j_dim):
                        if (f[0] & u[0]) != f[0]:
                            continue
                        inactive_u = ((1 << s) - 1) ^ u[0]
                        if (f[1] & inactive_u) != (u[1] & inactive_u):
                            continue
                        for w in faces_of_dim(j_dim + 1):
                            cv = covers(u, w)
                            if cv is None:
                                continue
                            i, end_sgn = cv
                            lhs = (eta(f, w) * eta(f, u) * eps(w[0], i, end_sgn)) % mod
                            # Expected: (-1)^{#{b in I_u \ I_f : b < i}} * end_sgn
                            pos_rel = bin((u[0] ^ f[0]) & ((1 << i) - 1)).count("1")
                            rhs = ((-1 if (pos_rel & 1) else 1) * end_sgn) % mod
                            assert lhs == rhs, f"eta mismatch {name} s={s}: {lhs} != {rhs}"

        # partial_L E_f = 0 on the pure torsion scalar p^{r-1}. At a vertex with endpoint bits b, E puts
        # the tensor of the kernel vectors hp[(i, b_i)] on the colours (c_0, ..., c_{s-1}) in {0,1}^s;
        # partial_L sums over i and c_i with sign (-1)^i * end_sgn(b_i) and factor h_{i,b_i}[c_i].
        p_tor = 2 if mod in (4, 8) else 3
        p_tor_val = mod // p_tor
        for b in product((0, 1), repeat=s):
            for i_rm in range(s):
                for c_other in product((0, 1), repeat=s - 1):
                    acc = 0
                    for ci in (0, 1):
                        val = p_tor_val
                        idx = 0
                        for i in range(s):
                            cc = ci if i == i_rm else c_other[idx]
                            if i != i_rm:
                                idx += 1
                            if i == i_rm:
                                val = (val * h[(i, b[i])][cc] * hp[(i, b[i])][cc]) % mod
                            else:
                                val = (val * hp[(i, b[i])][cc]) % mod
                        sgn = (-1 if (i_rm & 1) else 1) * (-1 if b[i_rm] == 0 else 1)
                        acc = (acc + sgn * val) % mod
                    assert acc == 0

        def delta_cube(vec, q):
            out = {}
            for g in faces_of_dim(q + 1):
                acc = 0
                for f in faces_of_dim(q):
                    cv = covers(f, g)
                    if cv is not None:
                        i, end_sgn = cv
                        acc = (acc + eps(g[0], i, end_sgn) * vec.get(f, 0)) % mod
                out[g] = acc
            return out

        def homotopy_cube(vec, q):
            """Contracting homotopy C^q([0,1]^s, R) -> C^{q-1}([0,1]^s, R), q >= 1, built from the
            one-dimensional data h_0(edge) = vertex 1, h_0(vertex) = 0, and the retraction
            (ir)(a, b) = (a, a), tensored along the coordinates in order:
            h(g_0 x g_rest) = h_0(g_0) x g_rest + (ir)(g_0) x h_rest(g_rest)."""
            out = {}

            def apply_h(g, val, coord):
                if coord == s or val == 0:
                    return
                I, v = g
                if (I >> coord) & 1:
                    # edge in direction coord: h_0 sends it to vertex 1, with sign (-1)^{pos_I(coord)};
                    # (ir) of an edge is 0, so the recursion stops
                    pos = bin(I & ((1 << coord) - 1)).count("1")
                    sgn = -1 if (pos & 1) else 1
                    f = (I ^ (1 << coord), v | (1 << coord))
                    out[f] = (out.get(f, 0) + sgn * val) % mod
                else:
                    # vertex in direction coord: h_0 = 0; (ir)(a, b) = (a, a) sends the value at bit 0
                    # to both bits 0 and 1
                    if ((v >> coord) & 1) == 0:
                        for bit in (0, 1):
                            g2 = (I, (v & ~(1 << coord)) | (bit << coord))
                            apply_h(g2, val, coord + 1)
            for g, val in vec.items():
                apply_h(g, val, 0)
            return out

        for q in range(1, s + 1):
            # Torsion coboundary y = delta(w) with values in p^{r-1} R; z = h(y) must satisfy delta(z) = y
            # (w is redrawn until y != 0, so the check is not vacuous)
            basis_faces = faces_of_dim(q - 1)
            rng_h = random.Random(500 + 10 * mod + 3 * s + q)
            for _attempt in range(100):
                w = {f: (p_tor_val * rng_h.randrange(p_tor)) % mod for f in basis_faces}
                y = delta_cube(w, q - 1)
                if any(v != 0 for v in y.values()):
                    break
            d2 = delta_cube(y, q)
            assert all(v == 0 for v in d2.values())
            assert any(v != 0 for v in y.values())
            z = homotopy_cube(y, q)
            dz = delta_cube(z, q - 1)
            assert all(dz.get(f, 0) == y.get(f, 0) for f in faces_of_dim(q)), f"homotopy failed {name} s={s} q={q}"
        print(f"stress_rings lem:signs: {name} s = {s}: eta_f identity, partial_L E_f = 0 on torsion, delta^2 = 0, contracting homotopy on torsion cocycles")


def test_fourier_split_ringbinom():
    """lem:fourier and lem:split over Galois rings, and lem:ringbinom on random and zero-divisor pairs."""
    configs = [
        ("GR(4,2) t=1 s=4", 2, 2, (1, 1, 1), 1, 4),
        ("GR(8,2) t=1 s=4", 2, 3, (1, 1, 1), 1, 4),
        ("GR(9,2) t=1 s=4", 3, 2, (1, 0, 1), 1, 4),
        ("GR(9,2) t=1 s=3", 3, 2, (1, 0, 1), 1, 3),
        ("GR(4,2) t=1 s=3", 2, 2, (1, 1, 1), 1, 3),
    ]
    for label, p, r, poly, t, s in configs:
        G = GR(p, r, poly)
        Q = G.M ** t
        K = Q ** (s - 1)
        K_mod = K % G.mod
        Q_mod = Q % G.mod
        print(f"stress_rings lem:fourier: {label}: M = {G.M}, Q = {Q} = {Q_mod} mod {G.mod}, |K| = {K} = {K_mod} mod {G.mod}")
        if label in ("GR(4,2) t=1 s=4", "GR(8,2) t=1 s=4", "GR(9,2) t=1 s=4"):
            # |K| is not 1 in R, so the normalisation |K|^{-1} is needed
            assert K_mod != 1

    # lem:ringbinom on GR(4,2), GR(8,2), GR(9,2), GR(27,2), including zero divisors
    for label, p, r, poly in [
        ("GR(4,2)", 2, 2, (1, 1, 1)),
        ("GR(8,2)", 2, 3, (1, 1, 1)),
        ("GR(9,2)", 3, 2, (1, 0, 1)),
        ("GR(27,2)", 3, 3, (1, 0, 1)),
    ]:
        G = GR(p, r, poly)
        e = p ** (r - 1)
        rng = random.Random(400 + p * 10 + r)
        for _ in range(300):
            y = tuple(rng.randrange(G.mod) for _ in range(G.d))
            z = tuple(rng.randrange(G.mod) for _ in range(G.d))
            x = G.add(y, G.scale(p, z))
            assert G.pow(x, e) == G.pow(y, e)
        # Zero-divisor pairs y = p a
        for _ in range(50):
            y = G.scale(p, tuple(rng.randrange(G.mod) for _ in range(G.d)))
            z = tuple(rng.randrange(G.mod) for _ in range(G.d))
            x = G.add(y, G.scale(p, z))
            assert G.pow(x, e) == G.pow(y, e) == G.zero
        # Control: the exponent p^{r-2} does not suffice when r >= 2
        y0 = G.one
        x0 = G.add(y0, G.scale(p, (0, 1)))
        assert G.pow(x0, p ** (r - 2)) != G.pow(y0, p ** (r - 2))
        print(f"stress_rings lem:ringbinom: {label}: x = y mod {p} implies x^{e} = y^{e}, including zero divisors")

    # lem:split when p divides |S|: GR(4,2) with |S| = 2 and GR(9,2) with |S| = 3
    for label, p, r, poly, k in [
        ("GR(4,2) |S|=2", 2, 2, (1, 1, 1), 2),
        ("GR(9,2) |S|=3", 3, 2, (1, 0, 1), 3),
    ]:
        G = GR(p, r, poly)
        g = None
        for c in [(0, 1), (1, 1), (2, 1)]:
            cand = G.teich(c)
            if cand != G.zero and G.pow(cand, G.M) == G.one:
                if all(G.pow(cand, G.M // q) != G.one for q in range(2, G.M) if G.M % q == 0):
                    g = cand
                    break
        assert g is not None
        MS = [[G.pow(g, a * w) for w in range(k)] for a in range(k)]
        MS_inv = G.mat_inv(MS)
        # Systematic F_z(w) = delta_{z, w} on S = {0..k-1}
        F_vals = []
        for z in range(k):
            row = []
            for w in range(G.M):
                s = G.zero
                for a in range(k):
                    s = G.add(s, G.mul(MS_inv[z][a], G.pow(g, a * w)))
                row.append(s)
            for w in range(k):
                assert row[w] == (G.one if z == w else G.zero)
            F_vals.append(row)
        # Pointwise sum_{w in S} F_x(w) F_y(w) F_z(w) = 1_{x=y=z}
        for x, y, z in product(range(k), repeat=3):
            acc = G.zero
            for w in range(k):
                acc = G.add(acc, G.mul(G.mul(F_vals[x][w], F_vals[y][w]), F_vals[z][w]))
            assert acc == (G.one if x == y == z else G.zero)
        # Control: the coefficientwise product sum_w sum_a c_{x,a} c_{y,a} c_{z,a} chi_a(w) is not 1_{x=y=z}
        wrong_fail = False
        for x, y, z in product(range(k), repeat=3):
            acc = G.zero
            for w in range(k):
                for a in range(k):
                    t = G.mul(G.mul(MS_inv[x][a], MS_inv[y][a]), MS_inv[z][a])
                    acc = G.add(acc, G.mul(t, G.pow(g, a * w)))
            if acc != (G.one if x == y == z else G.zero):
                wrong_fail = True
        assert wrong_fail
        print(f"stress_rings lem:split: {label}: pointwise T_S = 1_{{x=y=z}}; the coefficientwise product differs")


def test_rings_ccz():
    """thm:rings on a Z/4Z CSS example with torsion part K_rem = Z/2Z, M_c teleportation over
    Z/4Z, Z/8Z, Z/9Z, and exhaustive twirling over Z/4Z.

    Block h has physical space (Z/4Z)^2: qudit 0 is a free logical Z/4Z, qudit 1 carries the
    stabilizers 2 X_1 and 2 Z_1, so H^1 = Z/4Z + Z/2Z. CCZ_4 across 3 blocks with the cross term
    w^{x1 x2 x3 + 2 y1 x2 x3} commutes with the stabilizers, acts as CCZ_4 when y = 0, and changes
    the phase when y_1 = 1 (so the torsion part must be initialised).
    """
    mod = 4

    def phase_exp(x, y):
        # The cross term 2 y_0 x_1 x_2 is invariant under y_0 -> y_0 + 2 because 2 * 2 = 0 mod 4
        return (x[0] * x[1] * x[2] + 2 * y[0] * x[1] * x[2]) % mod

    for x in product(range(mod), repeat=3):
        for y in product(range(2), repeat=3):
            p0 = phase_exp(x, y)
            for h in range(3):
                y_sh = list(y)
                y_sh[h] = (y_sh[h] + 2) % mod
                assert phase_exp(x, tuple(y_sh)) == p0
            if y == (0, 0, 0):
                assert p0 == (x[0] * x[1] * x[2]) % mod
    assert phase_exp((0, 1, 1), (1, 0, 0)) == 2 != 0
    print("stress_rings thm:rings: Z/4Z CSS example with K_rem = Z/2Z: stabilizers preserved, CCZ_4 at y = 0, phase changed at y_0 = 1")

    # M_c conjugation in teleportation for all units c of Z/4Z, Z/8Z, Z/9Z, at three test points each
    for mod in (4, 8, 9):
        p = 2 if mod in (4, 8) else 3
        for c in range(1, mod):
            if c % p == 0:
                continue
            for x1, x2, x3, m1, m2, m3, z1, z2, z3 in [
                (1, 2 % mod, 3 % mod, 1, mod - 1, 2 % mod, 1, 2 % mod, mod - 1),
                (mod - 1, mod - 1, mod - 1, 1, 1, 1, 1, 1, 1),
                (2 % mod, 3 % mod, 1, 0, 1, 2 % mod, mod - 1, 0, 1),
            ]:
                # M_c on qudit 1: x1' = c x1; outcome m1 = a1 - x1', so a1 = c x1 + m1, a2 = x2 + m2, a3 = x3 + m3
                raw = ((c * x1 + m1) * (x2 + m2) * (x3 + m3) + z1 * (c * x1 + m1) + z2 * (x2 + m2) + z3 * (x3 + m3)) % mod
                # Correction CZ_{2,3}^{-m1} CZ_{1,3}^{-c m2} CZ_{1,2}^{-c m3} Z_1^{-c m2 m3} Z_2^{-m1 m3} Z_3^{-m1 m2}
                # and the global phase -m1 m2 m3 - z.m
                corr = (m1 * x2 * x3 + c * m2 * x1 * x3 + c * m3 * x1 * x2 + c * m2 * m3 * x1 + m1 * m3 * x2 + m1 * m2 * x3 + m1 * m2 * m3 + z1 * m1 + z2 * m2 + z3 * m3) % mod
                got = (raw - corr) % mod
                exp = (c * x1 * x2 * x3 + c * z1 * x1 + z2 * x2 + z3 * x3) % mod
                assert got == exp
    print("stress_rings thm:rings: M_c teleportation identity for all units of Z/4Z, Z/8Z, Z/9Z")

    # Twirling over Z/4Z: for z != z' the exponents -(a . (z - z')) over a in (Z/4Z)^3 satisfy
    # counts[0] = counts[2] and counts[1] = counts[3], so sum_a i^{e} = 0
    mod = 4
    for z in product(range(mod), repeat=3):
        for zp in product(range(mod), repeat=3):
            counts = [0] * mod
            for a in product(range(mod), repeat=3):
                e = (- (a[0]*(z[0]-zp[0]) + a[1]*(z[1]-zp[1]) + a[2]*(z[2]-zp[2]))) % mod
                counts[e] += 1
            if z == zp:
                assert counts == [64, 0, 0, 0]
            else:
                assert counts[0] == counts[2] and counts[1] == counts[3]
    print("stress_rings thm:rings: twirling orthogonality over Z/4Z for all 4096 pairs")


def test_frobenius_f2():
    """lem:frobenius with P = 4 (f = 2) in F_16 = F_2[u]/(u^4 + u + 1): for c in the subfield
    K_i of order 4^{m_i}, m_i in {1, 2}, and e = e_0 + 4 e_1,
    (c - a)^e = prod_j (c^{4^{j mod m_i}} - a^{4^j})^{e_j}."""
    assert is_irred_mod_p((1, 1, 0, 0, 1), 2)
    F16 = GR(2, 1, (1, 1, 0, 0, 1))
    g = (0, 1, 0, 0)
    assert all(F16.pow(g, 15 // q) != F16.one for q in (3, 5)) and F16.pow(g, 15) == F16.one
    P = 4
    K1 = [F16.zero] + [F16.pow(g, 5 * i) for i in range(3)]  # F_4
    K2 = [F16.zero] + [F16.pow(g, i) for i in range(15)]     # F_16
    assert all(F16.pow(c, 4) == c for c in K1) and len(set(K2)) == 16
    a = g
    assert F16.pow(a, 4) != a
    control_fails = 0
    for e in range(1, 16):
        digits = (e % P, e // P)
        for m_i, Ki in ((1, K1), (2, K2)):
            for c in Ki:
                lhs = F16.pow(F16.sub(c, a), e)
                rhs = F16.one
                wrong = F16.one
                for j, ej in enumerate(digits):
                    if ej:
                        rhs = F16.mul(rhs, F16.pow(F16.sub(F16.pow(c, P ** (j % m_i)), F16.pow(a, P ** j)), ej))
                        wrong = F16.mul(wrong, F16.pow(F16.sub(F16.pow(c, P ** (j % m_i)), F16.pow(a, P ** (j % m_i))), ej))
                assert lhs == rhs, f"Frobenius digit identity failed: e={e}, m_i={m_i}"
                if wrong != lhs:
                    control_fails += 1
    # Control: twisting a by j mod m_i instead of j (a is not in F_4) breaks the identity
    assert control_fails > 0
    print("stress_rings lem:frobenius: digit identity with P = 4 in F_16 for all e in 1..15 and c in F_4, F_16")


def main():
    test_irreducibility()
    test_chainring()
    test_signs_ring()
    test_fourier_split_ringbinom()
    test_rings_ccz()
    test_frobenius_f2()
    print("stress_rings: all assertions passed")


if __name__ == "__main__":
    main()
