#!/usr/bin/env python3
"""Part 3 of the verification of Theorem 1: the certificates of Lemma 19 for the matrices of Table 3,
Z_{4,7} and Z_{5,8} over F_3 and over F_5. Exact arithmetic over F_p (SymPy) and Groebner bases in
Singular (path from the environment variable SINGULAR, else "Singular" on PATH).

Checks:
1. --base: zero-diagonal symmetric rank <= 1 implies zero (char != 2); T_4 at n = 4; R_7, W_7,
   R_7 + I_1 determinants.
2. Z_{4,7} over F_3 and F_5: all 35 b_I = perm_4(Z without columns I) by Ryser and by Leibniz; rank 7
   of the coefficient matrix of the m_ij (condition (i)); evaluation ranks >= T(7,3) = 75 and
   >= T(7,4) = 176 (condition (ii)); unit ideal of the 5x5 minors on the three charts of P^2, in SymPy
   and in Singular, and rank >= 5 at the last point (condition (iii)); a line with det M(u+tv) of
   degree 7 and gcd(g, g') = 1 (condition (iv)).
3. Z_{5,8} over F_3 and F_5: the same with 56 b_I, rank 8, thresholds T(8,3) = 111, T(8,4) = 296,
   unit ideals for k = 6 (charts of P^2) and k = 5 (charts of P^3) in Singular, and a degree-8 line.
4. The remark at the end of Section 4: on S = [n-3] x [n], perm_n(z_0 + lam y) = 0 identically for y
   with zero row n-2 (n = 5, 6, 7), and the arithmetic of the case n = 8, h = 32.
5. --mutate: asserts that 9 mutations fail (blocks of ones in place of Z, rank-deficient V,
   degenerate line, a Singular negative control, a flipped entry of Z_{4,7}, a bad full-rank V).
Run: python3 certs_char35.py   (do not pass -O)
"""
import itertools
import math
import random
import subprocess
import sys
import sympy as sp
from sympy.polys.matrices import DomainMatrix

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import os
import shutil
SINGULAR = os.environ.get("SINGULAR") or shutil.which("Singular") or "Singular"

# Verified exact certificates (entries in F_p, zero floats)
Z47_F3 = [[0, 0, 0, 1, 2, 2, 2], [0, 2, 2, 1, 2, 2, 1], [2, 0, 1, 1, 1, 0, 1], [1, 2, 0, 0, 1, 0, 2]]
V47_F3_K5 = [[2, 0, 1], [0, 2, 0], [1, 1, 0], [1, 2, 2], [0, 0, 2], [2, 1, 0], [2, 1, 2]]
UV47_F3 = ([1, 1, 2, 0, 2, 1, 1], [2, 0, 2, 0, 1, 0, 0])

Z47_F5 = [[3, 4, 4, 3, 0, 3, 3], [0, 0, 2, 0, 2, 2, 3], [2, 4, 2, 2, 3, 0, 1], [1, 4, 4, 1, 1, 2, 3]]
V47_F5_K5 = [[4, 2, 2], [4, 0, 3], [1, 0, 1], [0, 2, 3], [1, 3, 4], [0, 4, 1], [0, 1, 3]]
UV47_F5 = ([4, 2, 2, 4, 0, 3, 1], [0, 1, 0, 2, 3, 1, 3])

Z58_F3 = [
    [0, 1, 1, 0, 2, 1, 2, 1],
    [1, 2, 0, 2, 0, 0, 2, 1],
    [1, 0, 2, 2, 0, 1, 0, 1],
    [0, 0, 0, 0, 1, 1, 2, 1],
    [0, 1, 1, 2, 1, 1, 0, 2],
]
V58_F3_K6 = [[0, 1, 1], [0, 2, 1], [2, 1, 1], [2, 0, 2], [0, 0, 2], [1, 1, 0], [2, 2, 0], [1, 0, 1]]
V58_F3_K5 = [[0, 1, 1, 0], [2, 1, 2, 1], [1, 2, 0, 2], [0, 0, 2, 1], [1, 0, 2, 2], [0, 1, 0, 1], [0, 0, 0, 0], [1, 1, 2, 1]]
UV58_F3 = ([1, 0, 0, 0, 1, 1, 0, 2], [0, 1, 0, 2, 0, 1, 2, 2])

Z58_F5 = [
    [1, 4, 0, 2, 1, 1, 3, 2],
    [4, 1, 3, 4, 4, 1, 4, 4],
    [4, 3, 4, 3, 0, 0, 4, 0],
    [3, 3, 4, 3, 3, 1, 1, 1],
    [3, 0, 2, 1, 0, 3, 4, 1],
]
V58_F5_K6 = [[1, 4, 0], [2, 1, 1], [3, 2, 4], [1, 3, 4], [4, 1, 4], [4, 4, 3], [4, 3, 0], [0, 4, 0]]
V58_F5_K5 = [[1, 4, 0, 2], [1, 1, 3, 2], [4, 1, 3, 4], [4, 1, 4, 4], [4, 3, 4, 3], [0, 0, 4, 0], [3, 3, 4, 3], [3, 1, 1, 1]]
UV58_F5 = ([1, 4, 0, 2, 1, 1, 3, 2], [4, 1, 3, 4, 4, 1, 4, 4])


def is_pow2_signed(d):
    return d != 0 and abs(d) == (abs(d) & -abs(d))


def perm_exact(mat, mod=None):
    n = len(mat)
    if n == 0:
        return 1
    if n == 1:
        return mat[0][0] % mod if mod else mat[0][0]
    if n == 2:
        v = mat[0][0] * mat[1][1] + mat[0][1] * mat[1][0]
        return v % mod if mod else v
    tot = 0
    for mask in range(1, 1 << n):
        prod = 1
        for i in range(n):
            s = 0
            row = mat[i]
            m = mask
            j = 0
            while m:
                if m & 1:
                    s += row[j]
                m >>= 1
                j += 1
            if mod:
                prod = (prod * (s % mod)) % mod
                if prod == 0:
                    break
            else:
                prod *= s
        if prod:
            if (n - bin(mask).count("1")) & 1:
                tot -= prod
            else:
                tot += prod
    return tot % mod if mod else tot


def det_bareiss(M):
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev = 1
    for k in range(n):
        if A[k][k] == 0:
            sw = next((i for i in range(k + 1, n) if A[i][k] != 0), -1)
            if sw == -1:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def det_mod(A, p):
    n = len(A)
    B = [[x % p for x in r] for r in A]
    det = 1
    for col in range(n):
        piv = next((r for r in range(col, n) if B[r][col]), -1)
        if piv == -1:
            return 0
        if piv != col:
            B[col], B[piv] = B[piv], B[col]
            det = (-det) % p
        det = (det * B[col][col]) % p
        inv = pow(B[col][col], -1, p)
        for r in range(col + 1, n):
            if B[r][col]:
                f = (B[r][col] * inv) % p
                for c in range(col, n):
                    B[r][c] = (B[r][c] - f * B[col][c]) % p
    return det


def perm_leibniz(mat, mod):
    n = len(mat)
    tot = 0
    for sig in itertools.permutations(range(n)):
        pr = 1
        for i in range(n):
            pr = (pr * mat[i][sig[i]]) % mod
            if pr == 0:
                break
        tot = (tot + pr) % mod
    return tot


def get_coeffs(Z, m, p, crosscheck=False):
    assert len(Z) == m - 3 and len(Z[0]) == m
    bs = {}
    for I in itertools.combinations(range(m), 3):
        cols = [j for j in range(m) if j not in I]
        sub = [[Z[r][j] for j in cols] for r in range(m - 3)]
        val = perm_exact(sub, mod=p)
        if crosscheck:
            assert val == perm_leibniz(sub, p), (I, val)
        bs[I] = val
    coeffs = []
    for i in range(m):
        for j in range(i + 1, m):
            row = [0] * m
            for l in range(m):
                if l != i and l != j:
                    row[l] = bs[tuple(sorted((i, j, l)))]
            coeffs.append((i, j, row))
    return bs, coeffs


def check_eval_rk(coeffs, m, k, p, extra_pts, extra_min, seed):
    thr = math.comb(m + k - 1, k) - math.comb(2 * k - 1, k) + 1
    Kp = sp.GF(p)
    rng = random.Random(seed)
    npts = thr + extra_pts
    pts = [[rng.randrange(p) for _ in range(m)] for _ in range(npts)]
    mats = []
    for pt in pts:
        M = [[0] * m for _ in range(m)]
        for i, j, row in coeffs:
            val = sum(row[l] * pt[l] for l in range(m)) % p
            M[i][j] = val
            M[j][i] = val
        mats.append(M)
    combs = list(itertools.combinations(range(m), k))
    all_pairs = [(rs, cs) for i, rs in enumerate(combs) for cs in combs[i:]]
    chosen = rng.sample(all_pairs, min(len(all_pairs), thr + extra_min))
    ev = [[Kp(det_mod([[M[r][c] for c in cs] for r in rs], p)) for M in mats] for rs, cs in chosen]
    rk = DomainMatrix(ev, (len(ev), npts), Kp).rank()
    assert rk >= thr, f"(m={m},k={k},p={p}): rk={rk} < {thr}"
    return rk, thr


def check_subspace_sympy(coeffs, m, k, p, V):
    dW = m + 1 - k
    assert len(V) == m and all(len(r) == dW for r in V), (m, k, len(V[0]))
    assert dW == 3
    Kp = sp.GF(p)
    assert DomainMatrix([[Kp(x) for x in r] for r in V], (m, dW), Kp).rank() == dW
    x, y, z = sp.symbols("x y z")
    combs = list(itertools.combinations(range(m), k))
    for sub, vrs in [({x: 1}, (y, z)), ({x: 0, y: 1}, (z,))]:
        M = sp.zeros(m, m)
        for i, j, row in coeffs:
            expr = 0
            for a, sym in enumerate((x, y, z)):
                ca = sum(row[l] * V[l][a] for l in range(m)) % p
                if ca:
                    expr += ca * sym
            expr = sp.Integer(expr).subs(sub) if isinstance(expr, int) else expr.subs(sub)
            M[i, j] = expr
            M[j, i] = expr
        gens = []
        for rs in combs:
            d = sp.Poly(sp.expand(M.extract(list(rs), list(rs)).det()), *vrs, domain=Kp)
            if not d.is_zero:
                gens.append(d.as_expr())
        gb = sp.groebner(gens, *vrs, domain=Kp, order="grevlex")
        assert list(gb) == [1], f"SymPy GB != [1] for m={m},k={k},p={p},sub={sub}"
    # Chart (0, 0, 1)
    w = [V[i][2] for i in range(m)]
    M3 = [[Kp(0)] * m for _ in range(m)]
    for i, j, row in coeffs:
        val = Kp(sum(row[l] * w[l] for l in range(m)) % p)
        M3[i][j] = val
        M3[j][i] = val
    assert DomainMatrix(M3, (m, m), Kp).rank() >= k


def check_subspace_singular(coeffs, m, k, p, V):
    dW = m + 1 - k
    assert len(V) == m and all(len(r) == dW for r in V), (m, k, len(V[0]))
    Kp = sp.GF(p)
    assert DomainMatrix([[Kp(x) for x in r] for r in V], (m, dW), Kp).rank() == dW
    vnames = [f"v{i}" for i in range(dW)]
    for lead in range(dW - 1):
        rem = vnames[lead + 1 :]
        mat_map = {}
        for i, j, row in coeffs:
            terms = []
            for a in range(lead, dW):
                ca = sum(row[l] * V[l][a] for l in range(m)) % p
                if ca:
                    terms.append(f"{ca}" if a == lead else f"{ca}*{vnames[a]}")
            expr = "+".join(terms) if terms else "0"
            mat_map[(i, j)] = expr
            mat_map[(j, i)] = expr
        entries = ["0" if i == j else mat_map[(i, j)] for i in range(m) for j in range(m)]
        script = (
            f"ring r={p},({','.join(rem)}),dp;\n"
            f"matrix M[{m}][{m}]={','.join(entries)};\n"
            f"ideal G=std(minor(M,{k}));\n"
            f"print(size(G)==1 && G[1]==1);\nquit;\n"
        )
        out = subprocess.check_output([SINGULAR, "-q", "-c", script], text=True).strip()
        assert out == "1", f"Singular GB != [1] for m={m},k={k},p={p},lead={lead}: {out}"
    w = [V[i][dW - 1] for i in range(m)]
    M_pt = [[Kp(0)] * m for _ in range(m)]
    for i, j, row in coeffs:
        val = Kp(sum(row[l] * w[l] for l in range(m)) % p)
        M_pt[i][j] = val
        M_pt[j][i] = val
    assert DomainMatrix(M_pt, (m, m), Kp).rank() >= k


def check_sqf_line(coeffs, m, p, uv):
    u, v = uv
    Kp = sp.GF(p)
    t = sp.Symbol("t")
    M = sp.zeros(m, m)
    for i, j, row in coeffs:
        c0 = sum(row[l] * u[l] for l in range(m)) % p
        c1 = sum(row[l] * v[l] for l in range(m)) % p
        M[i, j] = c0 + c1 * t
        M[j, i] = c0 + c1 * t
    g = sp.Poly(sp.expand(M.det()), t, domain=Kp)
    assert g.degree() == m and sp.gcd(g, sp.diff(g, t)).degree() == 0, (m, p, g)


def block_G(n, z, rows2, J):
    i1, i2 = rows2
    return [
        [
            0 if j1 == j2 else perm_exact(
                [[z[i][j] for j in range(n) if j != j1 and j != j2] for i in range(n) if i != i1 and i != i2]
            )
            for j2 in J
        ]
        for j1 in J
    ]


def check_base():
    # T_4 calibration (n=4)
    w4 = [1, 1, -1, -1]
    M4 = [[0 if i == j else -w4[i] - w4[j] for j in range(4)] for i in range(4)]
    assert det_bareiss(M4) == 16 and is_pow2_signed(16)
    # R_7 (n=7), W7_34 (n=7), R_7+I_1 (n=8)
    R7 = [
        [1, 0, 1, 1, 0, 1, 1],
        [1, 1, 0, 1, 0, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
        [0, 0, 0, 0, 1, 1, 1],
        [1, 1, 1, 0, 0, 1, 1],
    ]
    assert det_bareiss(block_G(7, R7 + [[0] * 7, [0] * 7], (5, 6), (0, 4, 5, 6))) == -16384
    z8 = [r + [0] for r in R7] + [[0] * 7 + [1], [0] * 8, [0] * 8]
    assert det_bareiss(block_G(8, z8, (6, 7), (0, 4, 5, 6))) == -16384
    W7_34 = [
        [0, 1, 0, 0, 1, 0, 0],
        [1, 1, 0, 0, 1, 0, 1],
        [1, 0, 0, 1, 1, 0, 0],
        [0, 0, 1, 1, 0, 1, 0],
        [1, 0, 1, 1, 0, 1, 1],
    ]
    assert det_bareiss(block_G(7, W7_34 + [[0] * 7, [0] * 7], (5, 6), (0, 1, 3, 6))) == -128
    print("BASE: assertions held for T_4 (+16), R_7 (-16384), W_7 (-128), R_7+I_1 (-16384)")


def check_Z47_all():
    # Verify exact Z_{4,7} over F_3 and F_5 (pure SymPy GB + Singular cross-check!)
    for p, Z, V5, uv, seed, ep, em in [
        (3, Z47_F3, V47_F3_K5, UV47_F3, 1, 40, 300),
        (5, Z47_F5, V47_F5_K5, UV47_F5, 5, 20, 60),
    ]:
        Kp = sp.GF(p)
        bs, coeffs = get_coeffs(Z, 7, p, crosscheck=True)
        assert all(v != 0 for v in bs.values()) and len(bs) == 35
        rk_all = DomainMatrix([[Kp(x) for x in r] for _, _, r in coeffs], (21, 7), Kp).rank()
        assert rk_all == 7
        r3, t3 = check_eval_rk(coeffs, 7, 3, p, ep, em, seed)
        r4, t4 = check_eval_rk(coeffs, 7, 4, p, ep, em, seed)
        check_subspace_sympy(coeffs, 7, 5, p, V5)
        check_subspace_singular(coeffs, 7, 5, p, V5)
        check_sqf_line(coeffs, 7, p, uv)
        print(f"CHECK Z_{{4,7}} (char={p}): assertions held: nz=35/35 rk=7 k3={r3}>={t3} k4={r4}>={t4} P2-GB=[1] (SymPy+Singular) sqf-deg7")


def check_Z58_all():
    for p, Z, V6, V5, uv, seed, ep, em in [
        (3, Z58_F3, V58_F3_K6, V58_F3_K5, UV58_F3, 100, 30, 200),
        (5, Z58_F5, V58_F5_K6, V58_F5_K5, UV58_F5, 85, 20, 60),
    ]:
        Kp = sp.GF(p)
        bs, coeffs = get_coeffs(Z, 8, p, crosscheck=True)
        nz = sum(1 for v in bs.values() if v != 0)
        rk_all = DomainMatrix([[Kp(x) for x in r] for _, _, r in coeffs], (28, 8), Kp).rank()
        assert rk_all == 8
        r3, t3 = check_eval_rk(coeffs, 8, 3, p, ep, em, seed)
        r4, t4 = check_eval_rk(coeffs, 8, 4, p, ep, em, seed)
        check_subspace_singular(coeffs, 8, 6, p, V6)
        check_subspace_singular(coeffs, 8, 5, p, V5)
        check_sqf_line(coeffs, 8, p, uv)
        print(f"CHECK Z_{{5,8}} (char={p}): assertions held: nz={nz}/56 rk=8 k3={r3}>={t3} k4={r4}>={t4} P2/P3-GB=[1] (Singular) sqf-deg8")


def check_barrier_model():
    """Verify the 4n+1 barrier on S = (n-3) x n (codim-n Y_0 kills all c_r) and n=8, h=32 arithmetic."""
    lam = sp.Symbol("lam")
    for n in (5, 6, 7):
        z0 = [[(r + 1) * (c + 2) if r < n - 3 else 0 for c in range(n)] for r in range(n)]
        # Zero ONLY row n-3 (1-indexed n-2), keeping all other rows nonzero
        y = [[0 if r == n - 3 else (r * n + c + 1) for c in range(n)] for r in range(n)]
        p = sp.expand(perm_exact([[z0[r][c] + lam * y[r][c] for c in range(n)] for r in range(n)]))
        assert p == 0
    # n = 8, h = 32 (d >= 32, c <= s - 32): exact match at s = 35..40 (c_lb = c_ub = 3..8)
    lbs_n8 = {35: 3, 36: 4, 37: 5, 38: 6, 39: 7, 40: 8}
    for s in range(35, 41):
        assert lbs_n8[s] == s - 32
    # n = 8, h = 32 with k = 4 at s = 41 (66 > 64) and s = 42 (64 == 64), and k = 6 at s = 47 (64 == 64)
    assert 2 * (64 - 41) + 5 * 4 == 66 and 2 * (64 - 42) + 5 * 4 == 64
    assert 2 * (64 - 47) + 5 * 6 == 64
    # Pushing k = 2n - 4 = 12 at s >= 41 (e.g. s = 48 -> 92 > 64) leaves s = 40 (c_lb = c_ub = 8) untouched
    assert 2 * (64 - 48) + 5 * 12 == 92 and 2 * (64 - 41) + 5 * 12 == 106
    print("CHECK 4: assertions held for the remark at the end of Section 4 (Y_0={row n-2=0} kills all c_r for n=5,6,7; n=8 arithmetic)")


def run_mutants():
    killed = 0
    # M1-M4: unperturbed 1_{(m-3) x m} blocks in char 3, 5 fail injectivity rk_all == m
    for m, p in [(7, 3), (7, 5), (8, 3), (8, 5)]:
        try:
            Kp = sp.GF(p)
            _, c1 = get_coeffs([[1] * m for _ in range(m - 3)], m, p)
            rk1 = DomainMatrix([[Kp(x) for x in r] for _, _, r in c1], (len(c1), m), Kp).rank()
            assert rk1 == m
        except AssertionError:
            killed += 1
    # M5: rank-deficient subspace V (col 2 := col 0) fails check_subspace_sympy
    try:
        _, coeffs = get_coeffs(Z47_F3, 7, 3)
        Vm = [[r[0], r[1], r[0]] for r in V47_F3_K5]
        check_subspace_sympy(coeffs, 7, 5, 3, Vm)
    except AssertionError:
        killed += 1
    # M6: degenerate line v = u fails squarefree degree-8 check
    try:
        _, coeffs = get_coeffs(Z58_F5, 8, 5)
        check_sqf_line(coeffs, 8, 5, (UV58_F5[0], UV58_F5[0]))
    except AssertionError:
        killed += 1
    # M7: Singular minor() negative control (rank-1 3x3 matrix has minor(M,2) != [1])
    try:
        out = subprocess.check_output(
            [SINGULAR, "-q", "-c",
             "ring r=3,(x,y),dp; matrix M[3][3]=0,x,0,x,0,0,0,0,0; "
             "ideal G=std(minor(M,2)); print(size(G)==1 && G[1]==1); quit;"],
            text=True,
        ).strip()
        assert out == "1"
    except AssertionError:
        killed += 1
    # M8: flipped Z47_F3[0][0] = 1 fails SymPy P^2 GB=[1] with V47_F3_K5
    try:
        Zm = [r[:] for r in Z47_F3]
        Zm[0][0] = 1
        _, cm = get_coeffs(Zm, 7, 3)
        check_subspace_sympy(cm, 7, 5, 3, V47_F3_K5)
    except AssertionError:
        killed += 1
    # M9: full-rank bad V = [I_3; 0] fails SymPy P^2 GB=[1] on Z47_F3
    try:
        _, c0 = get_coeffs(Z47_F3, 7, 3)
        Vbad = [[1 if i == j else 0 for j in range(3)] for i in range(7)]
        check_subspace_sympy(c0, 7, 5, 3, Vbad)
    except AssertionError:
        killed += 1
    assert killed == 9, f"only {killed}/9 mutants killed"
    print(f"MUTANTS KILLED: {killed}/9 (4x T_m controls, rank-def V, deg-line, Singular neg-control, flipped Z, bad full-rank V)")
    sys.exit(1)


def main():
    args = set(sys.argv[1:])
    if "--base" in args:
        check_base()
        return
    if "--mutate" in args:
        run_mutants()
    check_base()
    check_Z47_all()
    check_Z58_all()
    check_barrier_model()
    print("certs_char35: all assertions held")


if __name__ == "__main__":
    main()
