#!/usr/bin/env python3
"""
Explicit Algebraic-Geometry (AG) constructions and exhaustive verification of
binary RMFEs:
  - (6, 13)_2 from maximal genus-2 curve over F_2 (N_2(2) = 6)
  - (7, 16)_2 from maximal genus-3 smooth plane quartic over F_2 (N_2(3) = 7)
  - (8, 19)_2 from maximal genus-4 (3,3)-curve in P^1 x P^1 over F_2 (N_2(4) = 8)
Plus concatenated / two-step binary RMFE comparison table for
m in {8, 16, 32, 64, 125, 128} vs 39-in-125 and icascudo/RMFE.
"""

import json
import math
import os
import sys

# Standard irreducible (primitive) polynomials over GF(2)
POLYS = {
    2:  (1 << 2) | (1 << 1) | 1,                                  # 0x7
    3:  (1 << 3) | (1 << 1) | 1,                                  # 0xB
    4:  (1 << 4) | (1 << 1) | 1,                                  # 0x13
    5:  (1 << 5) | (1 << 2) | 1,                                  # 0x25
    6:  (1 << 6) | (1 << 1) | 1,                                  # 0x43
    7:  (1 << 7) | (1 << 1) | 1,                                  # 0x83
    8:  (1 << 8) | (1 << 4) | (1 << 3) | (1 << 1) | 1,            # 0x11B
    9:  (1 << 9) | (1 << 4) | 1,                                  # 0x211
    10: (1 << 10) | (1 << 3) | 1,                                 # 0x409
    11: (1 << 11) | (1 << 2) | 1,                                 # 0x805
    12: (1 << 12) | (1 << 6) | (1 << 4) | (1 << 1) | 1,           # 0x1053
    13: (1 << 13) | (1 << 4) | (1 << 3) | (1 << 1) | 1,           # 0x201B
    14: (1 << 14) | (1 << 5) | (1 << 3) | (1 << 1) | 1,           # 0x402B
    15: (1 << 15) | (1 << 1) | 1,                                 # 0x8003
    16: (1 << 16) | (1 << 5) | (1 << 3) | (1 << 2) | 1,           # 0x1002D
    19: (1 << 19) | (1 << 5) | (1 << 2) | (1 << 1) | 1,           # 0x80027
}


def gf_mul(a, b, m, poly):
    res = 0
    hi = 1 << m
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        if a & hi:
            a ^= poly
        b >>= 1
    return res


def gf_pow(a, e, m, poly):
    r = 1
    while e:
        if e & 1:
            r = gf_mul(r, a, m, poly)
        a = gf_mul(a, a, m, poly)
        e >>= 1
    return r


def gf_inv(a, m, poly):
    assert a != 0
    return gf_pow(a, (1 << m) - 2, m, poly)


def is_irreducible_gf2(poly, m):
    """Exact irreducibility test over GF(2) via Rabin's test."""
    # Check x^(2^m) == x mod poly and gcd(x^(2^(m/p)) + x, poly) == 1
    def poly_mod(a, b):
        db = b.bit_length() - 1
        while a.bit_length() - 1 >= db:
            a ^= b << (a.bit_length() - 1 - db)
        return a

    def poly_gcd(a, b):
        while b:
            a, b = b, poly_mod(a, b)
        return a

    def x_pow_2k_mod(k):
        cur = 2  # x
        for _ in range(k):
            cur = gf_mul(cur, cur, m, poly)
        return cur

    if x_pow_2k_mod(m) != 2:
        return False
    # Prime divisors of m
    tmp = m
    d = 2
    primes = []
    while d * d <= tmp:
        if tmp % d == 0:
            primes.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        primes.append(tmp)
    for p in primes:
        g = poly_gcd(x_pow_2k_mod(m // p) ^ 2, poly)
        if g != 1:
            return False
    return True


def gf2_rref_and_inv(mat):
    """Invert an n x n matrix over GF(2) (list of list of 0/1). Returns None if singular."""
    n = len(mat)
    A = [row[:] + [1 if i == j else 0 for j in range(n)] for i, row in enumerate(mat)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] == 1:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        for r in range(n):
            if r != col and A[r][col] == 1:
                A[r] = [A[r][c] ^ A[col][c] for c in range(2 * n)]
    return [row[n:] for row in A]


def verify_and_build_psi(m, u_list, exhaustive=True):
    """
    Solve for psi: GF(2^m) -> GF(2)^k such that psi(u_i^2) = e_i and psi(u_i u_j) = 0 (i<j).
    If exhaustive=True and k <= 9, exhaustively checks all 2^(2k) pairs (x, y).
    """
    poly = POLYS[m]
    k = len(u_list)
    rows = []
    for i in range(k):
        rows.append((gf_mul(u_list[i], u_list[i], m, poly), 1 << i))
    for i in range(k):
        for j in range(i + 1, k):
            rows.append((gf_mul(u_list[i], u_list[j], m, poly), 0))

    pivots = {}
    for vec, tgt in rows:
        v, t = vec, tgt
        for col in sorted(pivots.keys(), reverse=True):
            if (v >> col) & 1:
                pv, pt = pivots[col]
                v ^= pv
                t ^= pt
        if v == 0:
            if t != 0:
                return False, None, 0
        else:
            pivots[v.bit_length() - 1] = (v, t)

    psi_basis = [0] * m
    for col in sorted(pivots.keys()):
        v, t = pivots[col]
        val = t
        for c in range(col):
            if (v >> c) & 1:
                val ^= psi_basis[c]
        psi_basis[col] = val

    # Precompute phi(x) for x in 0..2^k-1 and verify all pairs
    pairs_checked = 0
    if exhaustive and k <= 9:
        phi_table = [0] * (1 << k)
        for x in range(1, 1 << k):
            lsb = x & -x
            bit = lsb.bit_length() - 1
            phi_table[x] = phi_table[x ^ lsb] ^ u_list[bit]

        def apply_psi(z):
            out = 0
            c = 0
            while z:
                if z & 1:
                    out ^= psi_basis[c]
                z >>= 1
                c += 1
            return out

        for x in range(1 << k):
            px = phi_table[x]
            for y in range(x, 1 << k):
                py = phi_table[y]
                prod = gf_mul(px, py, m, poly)
                got = apply_psi(prod)
                want = x & y
                if got != want:
                    return False, None, pairs_checked
                pairs_checked += 1 if x == y else 2
    return True, psi_basis, pairs_checked


def gf_poly_eval_roots_in_gf2m(coeffs, m, poly):
    """Find roots in GF(2^m) of a low-degree polynomial (deg <= 3) by factoring or solving."""
    # coeffs = [c0, c1, ..., cd] for c0 + c1*t + ... + cd*t^d
    d = len(coeffs) - 1
    while d > 0 and coeffs[d] == 0:
        d -= 1
    if d == 0:
        return []
    if d == 1:
        return [gf_mul(coeffs[0], gf_inv(coeffs[1], m, poly), m, poly)]
    if d == 2:
        # c2 t^2 + c1 t + c0 = 0
        c0, c1, c2 = coeffs[0], coeffs[1], coeffs[2]
        if c1 == 0:
            # t^2 = c0/c2 -> t = (c0/c2)^(2^(m-1))
            r = gf_mul(c0, gf_inv(c2, m, poly), m, poly)
            return [gf_pow(r, 1 << (m - 1), m, poly)]
        # Set t = (c1/c2) z -> z^2 + z = c0*c2 / c1^2
        scale = gf_mul(c1, gf_inv(c2, m, poly), m, poly)
        rhs = gf_mul(gf_mul(c0, c2, m, poly), gf_inv(gf_mul(c1, c1, m, poly), m, poly), m, poly)
        # Check trace(rhs) == 0
        tr = 0
        cur = rhs
        for _ in range(m):
            tr ^= cur
            cur = gf_mul(cur, cur, m, poly)
        if tr != 0:
            return []
        # Solve z^2 + z = rhs
        if m % 2 == 1:
            z = 0
            cur = rhs
            for _ in range((m + 1) // 2):
                z ^= cur
                cur = gf_mul(cur, cur, m, poly)
                cur = gf_mul(cur, cur, m, poly)
        else:
            # General linear algebra over GF(2) for z^2 + z = rhs (m <= 20)
            # Build matrix of L(z) = z^2 + z
            piv = {}
            for bit in range(m):
                v = gf_mul(1 << bit, 1 << bit, m, poly) ^ (1 << bit)
                t = 1 << bit
                for col in sorted(piv.keys(), reverse=True):
                    if (v >> col) & 1:
                        pv, pt = piv[col]
                        v ^= pv
                        t ^= pt
                if v:
                    piv[v.bit_length() - 1] = (v, t)
            v, z = rhs, 0
            for col in sorted(piv.keys(), reverse=True):
                if (v >> col) & 1:
                    pv, pt = piv[col]
                    v ^= pv
                    z ^= pt
            assert v == 0
        r1 = gf_mul(scale, z, m, poly)
        r2 = gf_mul(scale, z ^ 1, m, poly)
        return [r1, r2]
    # For degree 3: use Cantor-Zassenhaus / gcd with t^(2^m) + t
    # Polynomial arithmetic over GF(2^m)
    def p_trim(p):
        p = p[:]
        while len(p) > 1 and p[-1] == 0:
            p.pop()
        return p

    def p_add(a, b):
        n = max(len(a), len(b))
        res = [0] * n
        for i in range(len(a)):
            res[i] ^= a[i]
        for i in range(len(b)):
            res[i] ^= b[i]
        return p_trim(res)

    def p_mul(a, b):
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai == 0:
                continue
            for j, bj in enumerate(b):
                if bj == 0:
                    continue
                res[i + j] ^= gf_mul(ai, bj, m, poly)
        return p_trim(res)

    def p_mod(a, b):
        a = p_trim(a)
        b = p_trim(b)
        db = len(b) - 1
        inv_lc = gf_inv(b[-1], m, poly)
        while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
            shift = len(a) - 1 - db
            coef = gf_mul(a[-1], inv_lc, m, poly)
            for i in range(db + 1):
                a[shift + i] ^= gf_mul(coef, b[i], m, poly)
            a = p_trim(a)
        return a

    def p_gcd(a, b):
        a, b = p_trim(a), p_trim(b)
        while not (len(b) == 1 and b[0] == 0):
            a, b = b, p_mod(a, b)
        # Make monic
        if a[-1] != 0:
            inv = gf_inv(a[-1], m, poly)
            a = [gf_mul(c, inv, m, poly) for c in a]
        return a

    # Compute t^(2^m) mod f
    f = p_trim(coeffs)
    cur = [0, 1]  # t
    for _ in range(m):
        cur = p_mod(p_mul(cur, cur), f)
    g = p_gcd(p_add(cur, [0, 1]), f)
    dg = len(g) - 1
    if dg == 0:
        return []
    if dg == 1:
        return [gf_mul(g[0], gf_inv(g[1], m, poly), m, poly)]
    if dg == 2:
        return gf_poly_eval_roots_in_gf2m(g, m, poly)
    # dg == 3: split with Tr(a*t) for small a
    for a in range(1, 30):
        # Compute Tr(a*t) = sum_{i=0}^{m-1} (a*t)^(2^i) mod g
        term = [0, a]
        tr_p = [0]
        for _ in range(m):
            tr_p = p_add(tr_p, term)
            term = p_mod(p_mul(term, term), g)
        h = p_gcd(tr_p, g)
        dh = len(h) - 1
        if 1 <= dh <= 2:
            r1 = gf_poly_eval_roots_in_gf2m(h, m, poly)
            # Divide g by h
            # Since dg=3, just test roots or divide
            q_poly = [0] * (dg - dh + 1)
            rem = g[:]
            inv_h = gf_inv(h[-1], m, poly)
            for i in range(dg - dh, -1, -1):
                c = gf_mul(rem[i + dh], inv_h, m, poly)
                q_poly[i] = c
                for j in range(dh + 1):
                    rem[i + j] ^= gf_mul(c, h[j], m, poly)
            r2 = gf_poly_eval_roots_in_gf2m(q_poly, m, poly)
            return r1 + r2
    return []


def construct_genus3_7_16():
    """
    Construct an explicit (7, 16)_2-RMFE from the maximal genus-3 smooth plane
    quartic over F_2:
        F(X, Y, Z) = X^3 Y + X^3 Z + X^2 Y^2 + X Z^3 + Y^3 Z + Y^2 Z^2 = 0
    which passes through all 7 points of P^2(F_2).
    """
    m = 16
    poly = POLYS[m]
    assert is_irreducible_gf2(poly, m)

    # Monomials of degree 3 in (X, Y, Z): 10 monomials
    monoms = [
        (3, 0, 0), (0, 3, 0), (0, 0, 3),
        (2, 1, 0), (2, 0, 1), (1, 2, 0),
        (0, 2, 1), (1, 0, 2), (0, 1, 2),
        (1, 1, 1),
    ]

    def eval_m(mon, x, y, z):
        a, b, c = mon
        return (1 if (x or a == 0) else 0) & (1 if (y or b == 0) else 0) & (1 if (z or c == 0) else 0)

    def eval_dm(mon, var, x, y, z):
        # Partial derivative over F_2: exponent must be odd
        exps = list(mon)
        if exps[var] % 2 == 0:
            return 0
        exps[var] -= 1
        return eval_m(tuple(exps), x, y, z)

    # Divisor D = 2H + P1 = div(Z^2 (Y+Z)) - (P1 + P6 + P7)
    # where P1=[1:0:0], P6=[0:1:1], P7=[1:1:1].
    # L(D) = {G / (Z^2 (Y+Z)) : G cubic vanishing at P1, P6, P7}.
    # Find a 7-element basis of cubics vanishing at P1, P6, P7:
    # P1=[1:0:0] -> coeff of X^3 is 0 (drop monoms[0]).
    # P6=[0:1:1] -> sum of Y^3, Z^3, Y^2 Z, Y Z^2 is 0.
    # P7=[1:1:1] -> sum of all 9 remaining coeffs is 0.
    # Build nullspace of the 3x10 evaluation matrix at P1, P6, P7:
    pts_vanish = [(1, 0, 0), (0, 1, 1), (1, 1, 1)]
    # Simple basis of the 7-dim space:
    # Monomials: 0:X^3, 1:Y^3, 2:Z^3, 3:X^2Y, 4:X^2Z, 5:XY^2, 6:Y^2Z, 7:XZ^2, 8:YZ^2, 9:XYZ
    # Conditions:
    #   c0 = 0
    #   c1 + c2 + c6 + c8 = 0  => c1 = c2 + c6 + c8
    #   c3 + c4 + c5 + c7 + c9 = 0 => c9 = c3 + c4 + c5 + c7
    # Free variables: c2, c6, c8, c3, c4, c5, c7 (7 basis cubics!)
    cubic_basis = [
        [0, 1, 1, 0, 0, 0, 0, 0, 0, 0],  # Y^3 + Z^3
        [0, 1, 0, 0, 0, 0, 1, 0, 0, 0],  # Y^3 + Y^2 Z
        [0, 1, 0, 0, 0, 0, 0, 0, 1, 0],  # Y^3 + Y Z^2
        [0, 0, 0, 1, 0, 0, 0, 0, 0, 1],  # X^2 Y + XYZ
        [0, 0, 0, 0, 1, 0, 0, 0, 0, 1],  # X^2 Z + XYZ
        [0, 0, 0, 0, 0, 1, 0, 0, 0, 1],  # X Y^2 + XYZ
        [0, 0, 0, 0, 0, 0, 0, 1, 0, 1],  # X Z^2 + XYZ
    ]
    for cb in cubic_basis:
        for p in pts_vanish:
            val = sum(cb[j] * eval_m(monoms[j], *p) for j in range(10)) & 1
            assert val == 0

    # Evaluation functionals at all 7 rational points of P^2(F_2):
    # - At P2=[0:1:0], P3=[0:0:1], P4=[1:1:0], P5=[1:0:1]: value G(P)
    # - At P1=[1:0:0], P6=[0:1:1], P7=[1:1:1]: directional derivative along tangent to C at P!
    # Compute tangent vector to C at P1, P6, P7:
    # dF/dX = X^2 Y + X^2 Z + Z^3
    # dF/dY = X^3 + Y^2 Z
    # dF/dZ = X^3 + X Z^2 + Y^3
    # At P1=[1:0:0] (chart X=1): dF/dy = 1, dF/dz = 1 -> tangent (dy, dz) = (1, 1) -> dG/dY + dG/dZ at (1,0,0)
    # At P6=[0:1:1] (chart Z=1): dF/dx = 1, dF/dy = 1 -> tangent (dx, dy) = (1, 1) -> dG/dX + dG/dY at (0,1,1)
    # At P7=[1:1:1] (chart Z=1): dF/dx = 1, dF/dy = 0 -> tangent (dx, dy) = (0, 1) -> dG/dY at (1,1,1)
    eval_mat = []
    # 4 value points
    for p in [(0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1)]:
        row = [sum(cb[j] * eval_m(monoms[j], *p) for j in range(10)) & 1 for cb in cubic_basis]
        eval_mat.append(row)
    # 3 tangent-derivative points
    # P1: dG/dY + dG/dZ at (1,0,0)
    eval_mat.append([
        sum(cb[j] * (eval_dm(monoms[j], 1, 1, 0, 0) ^ eval_dm(monoms[j], 2, 1, 0, 0)) for j in range(10)) & 1
        for cb in cubic_basis
    ])
    # P6: dG/dX + dG/dY at (0,1,1)
    eval_mat.append([
        sum(cb[j] * (eval_dm(monoms[j], 0, 0, 1, 1) ^ eval_dm(monoms[j], 1, 0, 1, 1)) for j in range(10)) & 1
        for cb in cubic_basis
    ])
    # P7: dG/dY at (1,1,1)
    eval_mat.append([
        sum(cb[j] * eval_dm(monoms[j], 1, 1, 1, 1) for j in range(10)) & 1
        for cb in cubic_basis
    ])

    inv_eval = gf2_rref_and_inv(eval_mat)
    assert inv_eval is not None, "7x7 evaluation matrix on genus-3 curve is singular!"

    # Lagrange cubics: columns of inv_eval combine cubic_basis
    lagrange_cubics = []
    for i in range(7):
        comb = [0] * 10
        for r in range(7):
            if inv_eval[r][i]:
                comb = [comb[j] ^ cubic_basis[r][j] for j in range(10)]
        lagrange_cubics.append(comb)

    def eval_cubic_gf(comb, x, y):
        x2 = gf_mul(x, x, m, poly)
        x3 = gf_mul(x2, x, m, poly)
        y2 = gf_mul(y, y, m, poly)
        y3 = gf_mul(y2, y, m, poly)
        vals = [
            x3, y3, 1,
            gf_mul(x2, y, m, poly), x2, gf_mul(x, y2, m, poly),
            y2, x, y,
            gf_mul(x, y, m, poly),
        ]
        res = 0
        for c, v in zip(comb, vals):
            if c:
                res ^= v
        return res

    # Find a degree-16 point Q = (x, y, 1) on C(GF(2^16)) with L(2D - Q) = 0!
    # F(x, y, 1) = y^3 + (x^2 + 1) y^2 + x^3 y + (x^3 + x) = 0 (degree 3 in y!)
    # Ensure Q does not lie in any proper subfield GF(2^8): check x^(2^8) != x.
    Q = None
    u = None
    for x in range(2, 500):
        if gf_pow(x, 1 << 8, m, poly) == x:
            continue
        x2 = gf_mul(x, x, m, poly)
        x3 = gf_mul(x2, x, m, poly)
        # c0 + c1*y + c2*y^2 + c3*y^3 = 0
        coeffs = [x3 ^ x, x3, x2 ^ 1, 1]
        roots = gf_poly_eval_roots_in_gf2m(coeffs, m, poly)
        for y in roots:
            # Verify F(x, y, 1) == 0 and y != 1 (so denominator Z^2(Y+Z) != 0)
            y2 = gf_mul(y, y, m, poly)
            y3 = gf_mul(y2, y, m, poly)
            chk = gf_mul(x3, y, m, poly) ^ x3 ^ gf_mul(x2, y2, m, poly) ^ x ^ y3 ^ y2
            assert chk == 0
            if y == 1:
                continue
            cand = [eval_cubic_gf(lc, x, y) for lc in lagrange_cubics]
            if cand[0] == 0:
                continue
            u0_inv = gf_inv(cand[0], m, poly)
            cand = [gf_mul(val, u0_inv, m, poly) for val in cand]
            ok_fast, _, _ = verify_and_build_psi(m, cand, exhaustive=False)
            if ok_fast:
                Q = (x, y)
                u = cand
                break
        if Q is not None:
            break
    assert Q is not None, "No valid degree-16 point with L(2D - Q) = 0 found on genus-3 curve!"
    xQ, yQ = Q

    ok, psi, pairs = verify_and_build_psi(m, u, exhaustive=True)
    assert ok, "(7, 16)_2 construction FAILED verification!"
    return {
        "k": 7,
        "m": 16,
        "poly_hex": hex(poly),
        "curve": "X^3*Y + X^3*Z + X^2*Y^2 + X*Z^3 + Y^3*Z + Y^2*Z^2 = 0 (genus 3, N_2(3)=7)",
        "divisor": "D = 2H + P1 (deg 9, dim L(D)=7, dim L(2D)=16)",
        "Q": [xQ, yQ, 1],
        "u": u,
        "psi_basis": psi,
        "verified": ok,
        "exhaustive_pairs": pairs,
    }


def construct_genus4_8_19():
    """
    Construct an explicit (8, 19)_2-RMFE from the maximal genus-4 smooth (3,3)-curve
    in P^1 x P^1 over F_2:
        F(x, y) = x^2 y^3 + x^3 y^2 + x y^3 + x^3 y + x^2 y^2 + x^2 + y^2 + 1 = 0
    which passes through 8 of the 9 rational points of P^1(F_2) x P^1(F_2)
    (all except (0, 0)).
    """
    m = 19
    poly = POLYS[m]
    assert is_irreducible_gf2(poly, m)

    # Bidegree (2, 2) monomials: (i, j) for i in 0..2, j in 0..2 (9 monomials)
    # Homogenized: X0^(2-i) X1^i Y0^(2-j) Y1^j
    monoms = [(i, j) for i in range(3) for j in range(3)]

    def eval_bihom(mon, x0, x1, y0, y1):
        i, j = mon
        v = 1
        if (2 - i) > 0 and x0 == 0: v = 0
        if i > 0 and x1 == 0: v = 0
        if (2 - j) > 0 and y0 == 0: v = 0
        if j > 0 and y1 == 0: v = 0
        return v

    # Divisor D = 2 H_1 + 2 H_2 - P0 where P0 = (0, 1) = ((1,0), (1,1)).
    # L(D) = {bidegree (2,2) polynomials G with G(0, 1) = 0} (dimension 8).
    # At (x=0, y=1): monomials with i=0 are (0,0), (0,1), (0,2), which all evaluate to 1.
    # So c_{0,0} + c_{0,1} + c_{0,2} = 0 => c_{0,0} = c_{0,1} + c_{0,2}.
    # 8 basis polynomials:
    basis = [
        [1, 1, 0, 0, 0, 0, 0, 0, 0],  # 1 + y
        [1, 0, 1, 0, 0, 0, 0, 0, 0],  # 1 + y^2
        [0, 0, 0, 1, 0, 0, 0, 0, 0],  # x
        [0, 0, 0, 0, 1, 0, 0, 0, 0],  # x y
        [0, 0, 0, 0, 0, 1, 0, 0, 0],  # x y^2
        [0, 0, 0, 0, 0, 0, 1, 0, 0],  # x^2
        [0, 0, 0, 0, 0, 0, 0, 1, 0],  # x^2 y
        [0, 0, 0, 0, 0, 0, 0, 0, 1],  # x^2 y^2
    ]

    # 7 other rational points in P^1(F_2) x P^1(F_2) (excluding (0,0) and P0=(0,1)):
    other_pts = [
        ((1, 0), (0, 1)),  # (0, inf)
        ((1, 1), (1, 0)),  # (1, 0)
        ((1, 1), (1, 1)),  # (1, 1)
        ((1, 1), (0, 1)),  # (1, inf)
        ((0, 1), (1, 0)),  # (inf, 0)
        ((0, 1), (1, 1)),  # (inf, 1)
        ((0, 1), (0, 1)),  # (inf, inf)
    ]
    eval_mat = []
    for (x0, x1), (y0, y1) in other_pts:
        row = [sum(b[idx] * eval_bihom(monoms[idx], x0, x1, y0, y1) for idx in range(9)) & 1 for b in basis]
        eval_mat.append(row)

    # At P0 = (0, 1): tangent to F(x, y) = 0 is (dx, dy) = (0, 1), so evaluation functional is dG/dy(0, 1).
    # For x^i y^j, d/dy at (0, 1) is 1 iff i == 0 and j == 1 (odd j!).
    eval_mat.append([b[1] for b in basis])

    inv_eval = gf2_rref_and_inv(eval_mat)
    assert inv_eval is not None, "8x8 evaluation matrix on genus-4 curve is singular!"

    lagrange_polys = []
    for i in range(8):
        comb = [0] * 9
        for r in range(8):
            if inv_eval[r][i]:
                comb = [comb[idx] ^ basis[r][idx] for idx in range(9)]
        lagrange_polys.append(comb)

    def eval_bipoly_gf(comb, x, y):
        xs = [1, x, gf_mul(x, x, m, poly)]
        ys = [1, y, gf_mul(y, y, m, poly)]
        res = 0
        for idx, (i, j) in enumerate(monoms):
            if comb[idx]:
                res ^= gf_mul(xs[i], ys[j], m, poly)
        return res

    # Find a degree-19 point Q = (x, y) on C(GF(2^19)) with L(2D - Q) = 0!
    # Since 19 is prime, ANY x in GF(2^19) \ F_2 has degree 19!
    # F(x, y) = (x^2 + x) y^3 + (x^3 + x^2 + 1) y^2 + x^3 y + (x^2 + 1) = 0 (cubic in y!)
    Q = None
    u = None
    for x in range(2, 500):
        x2 = gf_mul(x, x, m, poly)
        x3 = gf_mul(x2, x, m, poly)
        coeffs = [x2 ^ 1, x3, x3 ^ x2 ^ 1, x2 ^ x]
        roots = gf_poly_eval_roots_in_gf2m(coeffs, m, poly)
        for y in roots:
            y2 = gf_mul(y, y, m, poly)
            y3 = gf_mul(y2, y, m, poly)
            chk = (
                gf_mul(x2, y3, m, poly) ^ gf_mul(x3, y2, m, poly) ^
                gf_mul(x, y3, m, poly) ^ gf_mul(x3, y, m, poly) ^
                gf_mul(x2, y2, m, poly) ^ x2 ^ y2 ^ 1
            )
            assert chk == 0
            cand = [eval_bipoly_gf(lp, x, y) for lp in lagrange_polys]
            if cand[0] == 0:
                continue
            u0_inv = gf_inv(cand[0], m, poly)
            cand = [gf_mul(val, u0_inv, m, poly) for val in cand]
            ok_fast, _, _ = verify_and_build_psi(m, cand, exhaustive=False)
            if ok_fast:
                Q = (x, y)
                u = cand
                break
        if Q is not None:
            break
    assert Q is not None, "No valid degree-19 point with L(2D - Q) = 0 found on genus-4 curve!"
    xQ, yQ = Q

    ok, psi, pairs = verify_and_build_psi(m, u, exhaustive=True)
    assert ok, "(8, 19)_2 construction FAILED verification!"
    return {
        "k": 8,
        "m": 19,
        "poly_hex": hex(poly),
        "curve": "x^2*y^3 + x^3*y^2 + x*y^3 + x^3*y + x^2*y^2 + x^2 + y^2 + 1 = 0 in P^1 x P^1 (genus 4, N_2(4)=8)",
        "divisor": "D = 2*H1 + 2*H2 - (0,1) (deg 11, dim L(D)=8, dim L(2D)=19)",
        "Q": [xQ, yQ],
        "u": u,
        "psi_basis": psi,
        "verified": ok,
        "exhaustive_pairs": pairs,
    }


def max_elliptic_points_f2r(r):
    """Exact maximum N_{2^r}(1) rational points on an elliptic curve over F_{2^r} (Waterhouse)."""
    Q = 1 << r
    bound = int(math.isqrt(4 * Q))
    # Over F_{2^r}, allowable traces t with |t| <= bound:
    # - any odd t (gcd(t, 2) = 1)
    # - if r even: t = +/- 2*sqrt(Q), +/- sqrt(Q), 0
    # - if r odd: t = 0, +/- sqrt(2*Q)
    best_t = bound if (bound % 2 == 1) else (bound - 1)
    if r % 2 == 0:
        best_t = max(best_t, 2 * (1 << (r // 2)))
    else:
        best_t = max(best_t, 1 << ((r + 1) // 2))
    return Q + 1 + best_t


def best_single_step_k(q_exp, m2):
    """
    Best known constructive k2 for a (k2, m2)_{2^q_exp}-RMFE:
      - If q_exp == 1 (over F_2): uses exact small table + manyPoints.org AG bounds N_2(g)
      - If q_exp >= 2 (over F_Q, Q = 2^q_exp): uses genus 0 (P^1: 2k-1 <= m2, k <= Q+1),
        genus 1 (elliptic: 2k <= m2, k <= N_Q(1)), and genus 2 (2k+1 <= m2).
    """
    if m2 == 1:
        return 1, "trivial"
    if q_exp == 1:
        # Known exact/AG binary RMFE table for small m2:
        # m_min(2)=3, m_min(3)=5, m_min(4)=8, m_min(5)=10, m_min(6)=13,
        # AG: (7,16)_2, (8,19)_2, (9,22)_2 [g=5,N_2(5)=9], (10,25)_2 [g=6,N_2(6)=10],
        # (11,28)_2 [g=7,N_2(7)=10? Wait: N_2(7)=10, N_2(8)=11 -> (11,29)_2, N_2(9)=12 -> (12,32)_2]
        # Only use verified/proven AG values (N_2(g) from van der Geer & van der Vlugt / manyPoints):
        # g=0: N=3 -> (2,3),(3,5); g=1: N=5 -> (4,8),(5,10); g=2: N=6 -> (6,13);
        # g=3: N=7 -> (7,16); g=4: N=8 -> (8,19); g=5: N=9 -> (9,22); g=6: N=10 -> (10,25);
        # g=8: N=11 -> (11,29); g=9: N=12 -> (12,32); g=10: N=13 -> (13,35);
        # g=11: N=14 -> (14,38); g=12: N=15 -> (15,41); g=15: N=17 -> (17,48);
        # g=19: N=20 -> (20,58); g=21: N=21 -> (21,62); g=22: N=22 -> (22,65).
        ag_f2 = [
            (1, 1, "trivial"),
            (2, 3, "g=0 P^1"),
            (3, 5, "g=0 P^1"),
            (4, 8, "g=1 elliptic"),
            (5, 10, "g=1 elliptic"),
            (6, 13, "g=2 AG"),
            (7, 16, "g=3 AG"),
            (8, 19, "g=4 AG"),
            (9, 22, "g=5 AG (N_2(5)=9)"),
            (10, 25, "g=6 AG (N_2(6)=10)"),
            (11, 29, "g=8 AG (N_2(8)=11)"),
            (12, 32, "g=9 AG (N_2(9)=12)"),
            (13, 35, "g=10 AG (N_2(10)=13)"),
            (14, 38, "g=11 AG (N_2(11)=14)"),
            (15, 41, "g=12 AG (N_2(12)=15)"),
            (17, 48, "g=15 AG (N_2(15)=17)"),
            (20, 58, "g=19 AG (N_2(19)=20)"),
            (21, 62, "g=21 AG (N_2(21)=21)"),
            (33, 104, "g=39 AG (N_2(39)>=33, manyPoints)"),
            (39, 126, "g=49 AG (N_2(49)>=39, manyPoints)"),
        ]
        best = (1, "trivial")
        for k, m_req, tag in ag_f2:
            if m_req <= m2 and k > best[0]:
                best = (k, tag)
        return best

    Q = 1 << q_exp
    # Genus 0: 2k - 1 <= m2 and k <= Q + 1
    k_g0 = min(Q + 1, (m2 + 1) // 2)
    # Genus 1: 2k <= m2 and k <= N_Q(1)
    k_g1 = min(max_elliptic_points_f2r(q_exp), m2 // 2)
    if k_g0 >= k_g1:
        return k_g0, f"g=0 over F_{{2^{q_exp}}}"
    return k_g1, f"g=1 over F_{{2^{q_exp}}}"


def compute_concatenation_table(target_ms):
    """Compute best two-step / multi-step concatenated binary RMFE for each target m."""
    results = []
    for m in target_ms:
        # 1. Direct AG over F_2 (for comparison)
        k_direct, tag_direct = best_single_step_k(1, m)

        # 2. Best 2-step composition: m = m1 * m2 with m1 > 1, m2 > 1
        best_2step = (0, "none")
        all_2step = []
        for m1 in range(2, m):
            if m % m1 != 0:
                continue
            m2 = m // m1
            k1, t1 = best_single_step_k(1, m1)
            k2, t2 = best_single_step_k(m1, m2)
            k_tot = k1 * k2
            desc = f"({k1},{m1})_2 [{t1}] o ({k2},{m2})_{{2^{m1}}} [{t2}]"
            all_2step.append((k_tot, desc))
            if k_tot > best_2step[0]:
                best_2step = (k_tot, desc)

        # 3. Best 3-step composition: m = m1 * m2 * m3 (m_i > 1)
        best_3step = (0, "none")
        for m1 in range(2, m):
            if m % m1 != 0:
                continue
            rem = m // m1
            for m2 in range(2, rem):
                if rem % m2 != 0:
                    continue
                m3 = rem // m2
                k1, _ = best_single_step_k(1, m1)
                k2, _ = best_single_step_k(m1, m2)
                k3, _ = best_single_step_k(m1 * m2, m3)
                k_tot = k1 * k2 * k3
                desc = f"({k1},{m1})_2 o ({k2},{m2})_{{2^{m1}}} o ({k3},{m3})_{{2^{m1*m2}}}"
                if k_tot > best_3step[0]:
                    best_3step = (k_tot, desc)

        results.append({
            "m": m,
            "direct_ag_k": k_direct,
            "direct_ag_rate": round(k_direct / m, 5),
            "direct_ag_desc": tag_direct,
            "best_2step_k": best_2step[0],
            "best_2step_rate": round(best_2step[0] / m, 5),
            "best_2step_desc": best_2step[1],
            "best_3step_k": best_3step[0],
            "best_3step_rate": round(best_3step[0] / m, 5),
            "best_3step_desc": best_3step[1],
        })
    return results


def main():
    print("=== Constructing & Verifying Explicit AG Binary RMFEs ===")
    w_7_16 = construct_genus3_7_16()
    print(f"(7, 16)_2 VERIFIED = {w_7_16['verified']} | pairs = {w_7_16['exhaustive_pairs']} | u = {w_7_16['u']}")

    w_8_19 = construct_genus4_8_19()
    print(f"(8, 19)_2 VERIFIED = {w_8_19['verified']} | pairs = {w_8_19['exhaustive_pairs']} | u = {w_8_19['u']}")

    # Also verify Gate 0 witnesses so witnesses.json is complete
    gate0 = [
        (2, 3, [1, 2], "g=0 P^1"),
        (3, 5, [1, 2, 29], "g=0 P^1"),
        (4, 8, [1, 2, 19, 228], "g=1 elliptic"),
        (5, 10, [1, 2, 376, 453, 641], "g=1 elliptic"),
        (6, 13, [1, 1654, 6528, 1357, 5440, 2714], "g=2 AG"),
    ]
    all_witnesses = []
    for k, m, u, desc in gate0:
        ok, psi, pairs = verify_and_build_psi(m, u, exhaustive=True)
        assert ok
        all_witnesses.append({
            "k": k,
            "m": m,
            "poly_hex": hex(POLYS[m]),
            "source": desc,
            "u": u,
            "psi_basis": psi,
            "verified": ok,
            "exhaustive_pairs": pairs,
        })
    all_witnesses.append(w_7_16)
    all_witnesses.append(w_8_19)

    print("\n=== Concatenated / Two-Step Binary RMFE Table ===")
    target_ms = [8, 16, 32, 64, 125, 128]
    table = compute_concatenation_table(target_ms)
    print(f"{'m':>4} | {'Direct AG k':>11} | {'2-Step k':>8} | {'2-Step Rate':>11} | Best 2-Step Construction")
    print("-" * 100)
    for row in table:
        print(
            f"{row['m']:>4} | {row['direct_ag_k']:>4} ({row['direct_ag_rate']:.4f}) | "
            f"{row['best_2step_k']:>8} | {row['best_2step_rate']:>11.5f} | {row['best_2step_desc']}"
        )

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "witnesses.json")
    with open(out_path, "w") as f:
        json.dump({"witnesses": all_witnesses, "concatenation_table": table}, f, indent=2)
    print(f"\nSaved witnesses and table to {out_path}")


if __name__ == "__main__":
    main()
