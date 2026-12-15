#!/usr/bin/env python3
"""Clean-room gate checks for the twisted seven-point convolution claims (written without reading
build_f5.py / replay_*.py).  Stdlib only, exact integer arithmetic.

Part A.  f5_twisted_rank14.json: for each twist lam in {1,2,3,4}, 14 symmetric terms [a, w] with
         sum_k (a_k.u)(a_k.v) w_k == u*v in F5[X]/(X^7 - lam), on all 49 basis pairs and on
         2000 random pairs.
Part B.  Independent construction (own choice of places, own code) of a symmetric 13-product
         algorithm for W_h = (Z/5^h)[Z]/Phi_7 (degree-6 unramified Galois ring) by elliptic
         interpolation on y^2 = x^3 + 3x, Hensel-lifted, and a symmetric 14-product algorithm for
         (Z/5^h)[X]/(X^7 - lam) for unit lam.  Each formula is turned into explicit matrices and
         checked on all basis pairs mod 5^h.
Part C.  Small arithmetic facts used by the lower-bound argument: ord_7(5)=6 (Phi_7 irreducible
         mod 5), 7 is a unit, the 7th-power map permutes (Z/5^h)^x.
"""
import json, random, sys, itertools

import os
JS = sys.argv[1] if len(sys.argv) > 1 else \
    os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'certificates', 'algebra', 'f5_twisted_rank14.json')
random.seed(20261202)

# ---------------------------------------------------------------- Part A
def conv(u, v, lam, M, n=7):
    r = [0] * n
    for i in range(n):
        if u[i] == 0: continue
        for j in range(n):
            k = i + j
            if k < n: r[k] = (r[k] + u[i] * v[j]) % M
            else: r[k - n] = (r[k - n] + lam * u[i] * v[j]) % M
    return r

def apply_sym(terms, u, v, M, n):
    r = [0] * n
    for a, w in terms:
        s = sum(x * y for x, y in zip(a, u)) * sum(x * y for x, y in zip(a, v)) % M
        for k in range(n): r[k] = (r[k] + s * w[k]) % M
    return r

D = json.load(open(JS))
assert sorted(D.keys()) == ['1', '2', '3', '4'], D.keys()
for key in sorted(D):
    lam = int(key); T = D[key]
    assert len(T) == 14 and all(len(a) == 7 and len(w) == 7 for a, w in T)
    E = [[int(i == j) for j in range(7)] for i in range(7)]
    for i in range(7):
        for j in range(7):
            assert apply_sym(T, E[i], E[j], 5, 7) == conv(E[i], E[j], lam, 5)
    for _ in range(2000):
        u = [random.randrange(5) for _ in range(7)]; v = [random.randrange(5) for _ in range(7)]
        assert apply_sym(T, u, v, 5, 7) == conv(u, v, lam, 5)
    print(f'A. lambda={lam}: 14 symmetric terms; 49 basis pairs + 2000 random pairs match F5[X]/(X^7-{lam})')

# ---------------------------------------------------------------- Part C
assert [pow(5, k, 7) for k in range(1, 7)].index(1) == 5     # order of 5 mod 7 is 6
for h in range(1, 13):
    M = 5 ** h
    units = [x for x in range(1, min(M, 5 ** 4)) if x % 5]
    assert len({pow(x, 7, M) for x in units}) == len(units) or M > 5 ** 4
print('C. ord_7(5)=6 so Phi_7 is irreducible over F5; 7th power is injective on units (checked h<=4 exhaustively)')

# ---------------------------------------------------------------- Part B helpers
def inv_mod_matrix(A, M):
    n = len(A); A = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] % 5), None)
        if p is None: return None
        A[c], A[p] = A[p], A[c]
        iv = pow(A[c][c], -1, M)
        A[c] = [x * iv % M for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] % M:
                f = A[r][c]; A[r] = [(x - f * y) % M for x, y in zip(A[r], A[c])]
    return [row[n:] for row in A]

def matvec(A, v, M):
    return [sum(a * b for a, b in zip(row, v)) % M for row in A]

# W = R[Z]/Phi7, elements as 6-lists
def wmul(a, b, M):
    p = [0] * 11
    for i in range(6):
        if a[i]:
            for j in range(6): p[i + j] += a[i] * b[j]
    for k in range(10, 5, -1):           # Z^6 = -(1+Z+...+Z^5)
        c = p[k]; p[k] = 0
        for t in range(6): p[k - 6 + t] -= c
    return [x % M for x in p[:6]]
def wadd(a, b, M): return [(x + y) % M for x, y in zip(a, b)]
def wsc(c, a, M): return [c * x % M for x in a]
W1 = [1, 0, 0, 0, 0, 0]
def winv(a, M):
    # residue-field inverse by brute force over F_{5^6} is slow; use a^(5^6-2) mod 5 then Newton
    b = wpow(a, 5 ** 6 - 2, 5)
    assert wmul(a, b, 5) == W1
    m = 5
    while m < M:
        m = min(m * m, M)
        b = wmul(b, wadd([2 % m, 0, 0, 0, 0, 0], wsc(-1, wmul(a, b, m), m), m), m)
    assert wmul(a, b, M) == W1
    return b
def wpow(a, e, M):
    r = W1[:]; a = [x % M for x in a]
    while e:
        if e & 1: r = wmul(r, a, M)
        a = wmul(a, a, M); e >>= 1
    return r

# S2 = R[s]/(s^2-2)
def smul(a, b, M): return [(a[0] * b[0] + 2 * a[1] * b[1]) % M, (a[0] * b[1] + a[1] * b[0]) % M]
def spow(a, e, M):
    r = [1, 0]
    while e:
        if e & 1: r = smul(r, a, M)
        a = smul(a, a, M); e >>= 1
    return r
def sinv(a, M):
    b = spow(a, 25 - 2, 5); m = 5
    while m < M:
        m = min(m * m, M)
        ab = smul(a, b, m); b = smul(b, [(2 - ab[0]) % m, (-ab[1]) % m], m)
    assert smul(a, b, M) == [1, 0]
    return b

# curve y^2 = x^3 + 3x; L(6O) basis and L(12O) basis as (i, j) meaning x^i y^j (j in {0,1})
B6 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0)]
B12 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (3, 0), (2, 1), (4, 0), (3, 1), (5, 0), (4, 1), (6, 0)]

# --- choose places mod 5 (own choice) ---
# rational affine points
RAT = [(x, y) for x in range(5) for y in range(5) if (y * y - x ** 3 - 3 * x) % 5 == 0]
assert len(RAT) == 9
# degree-2 point: x2 in F25 \ F5 with nonzero square rhs
F25 = [[a, b] for a in range(5) for b in range(5)]
sq25 = {}
for e in F25: sq25.setdefault(tuple(smul(e, e, 5)), []).append(e)
# degree-6 point candidates
F56 = list(itertools.product(range(5), repeat=6))
sq56 = {}
for e in F56:
    sq56.setdefault(tuple(wmul(list(e), list(e), 5)), []).append(list(e))

def rhs_s(x, M): return [(a + 3 * b) % M for a, b in zip(smul(smul(x, x, M), x, M), x)]
def rhs_w(x, M): return wadd(wmul(wmul(x, x, M), x, M), wsc(3, x, M), M)

def lift_y_s(x, y, M):
    m = 5
    while m < M:
        m = min(m * m, M)
        g = rhs_s(x, m); f = [(a - b) % m for a, b in zip(smul(y, y, m), g)]
        d = sinv([2 * y[0] % m, 2 * y[1] % m], m)
        y = [(a - b) % m for a, b in zip(y, smul(f, d, m))]
    assert smul(y, y, M) == rhs_s(x, M)
    return y
def lift_y_w(x, y, M):
    m = 5
    while m < M:
        m = min(m * m, M)
        f = wadd(wmul(y, y, m), wsc(-1, rhs_w(x, m), m), m)
        y = wadd(y, wsc(-1, wmul(f, winv(wsc(2, y, m), m), m), m), m)
    assert wmul(y, y, M) == rhs_w(x, M)
    return y
def lift_y_int(x, y, M):
    m = 5
    while m < M:
        m = min(m * m, M)
        y = (y - (y * y - x ** 3 - 3 * x) * pow(2 * y, -1, m)) % m
    assert (y * y - x ** 3 - 3 * x) % M == 0
    return y

def build_W_algorithm(h, x2, y2, x6, y6):
    """Return (alpha 13x6, gamma 6x13) over Z/5^h with uv = gamma((alpha u)*(alpha v)) in W."""
    M = 5 ** h
    pts = [(x, 0 if y == 0 else lift_y_int(x, y, M)) for x, y in RAT]
    Y2 = lift_y_s(x2, y2, M); Y6 = lift_y_w(x6, y6, M)
    def mono_w(i, j):
        r = wpow(x6, i, M)
        return wmul(r, Y6, M) if j else r
    def mono_s(i, j):
        r = spow(x2, i, M)
        return smul(r, Y2, M) if j else r
    # evaluation at P6 of L(6O): 6x6 matrix (columns: basis functions)
    E6 = [[mono_w(i, j)[r] for (i, j) in B6] for r in range(6)]
    E6i = inv_mod_matrix(E6, M)
    assert E6i is not None, 'P6 evaluation not invertible'
    # linear forms on coefficient vectors c (len 6)
    forms_c = []
    for (px, py) in pts:
        forms_c.append([pow(px, i, M) * pow(py, j, M) % M for (i, j) in B6])
    forms_c.append([0, 0, 0, 0, 0, 1])                       # infinity: coeff of x^3
    s_vals = [mono_s(i, j) for (i, j) in B6]
    r0 = [v[0] for v in s_vals]; r1 = [v[1] for v in s_vals]
    forms_c += [r0, r1, [(a + b) % M for a, b in zip(r0, r1)]]  # Karatsuba over S2
    assert len(forms_c) == 13
    # alpha = forms_c * E6^{-1}
    alpha = [[sum(f[k] * E6i[k][c] for k in range(6)) % M for c in range(6)] for f in forms_c]
    # reconstruction: values (12) from products m (13)
    V = []
    for k in range(9):
        V.append([int(t == k) for t in range(13)])
    V.append([int(t == 9) for t in range(13)])
    V.append([0] * 10 + [1, 2 % M, 0])                           # r0s0 + 2 r1s1
    V.append([0] * 10 + [M - 1, M - 1, 1])                       # (r0+r1)(s0+s1) - r0s0 - r1s1
    # E12: rows = value functionals on L(12O) coefficient vectors
    E12 = []
    for (px, py) in pts:
        E12.append([pow(px, i, M) * pow(py, j, M) % M for (i, j) in B12])
    E12.append([int(b == (6, 0)) for b in B12])
    sv = [mono_s(i, j) for (i, j) in B12]
    E12.append([v[0] for v in sv]); E12.append([v[1] for v in sv])
    E12i = inv_mod_matrix(E12, M)
    assert E12i is not None, '12x12 interpolation not invertible'
    P6 = [[mono_w(i, j)[r] for (i, j) in B12] for r in range(6)]   # 6x12: coeffs -> W
    # gamma = P6 * E12i * V   (6 x 13)
    tmp = [[sum(E12i[a][b] * V[b][t] for b in range(12)) % M for t in range(13)] for a in range(12)]
    gamma = [[sum(P6[r][a] * tmp[a][t] for a in range(12)) % M for t in range(13)] for r in range(6)]
    return alpha, gamma

def check_bilinear(alpha, gamma, mult, n, M):
    E = [[int(i == j) for j in range(n)] for i in range(n)]
    for i in range(n):
        au = [sum(a * b for a, b in zip(row, E[i])) % M for row in alpha]
        for j in range(i, n):
            av = [sum(a * b for a, b in zip(row, E[j])) % M for row in alpha]
            m = [x * y % M for x, y in zip(au, av)]
            got = matvec(gamma, m, M)
            if got != mult(E[i], E[j]): return False
    return True

# choose places mod 5
cand2 = []
for x in F25:
    if x[1] == 0: continue
    g = tuple(rhs_s(x, 5))
    if g != (0, 0) and g in sq25: cand2.append((x, sq25[g][0]))
cand6 = []
for x in random.sample(F56, 400):
    x = list(x)
    g = tuple(rhs_w(x, 5))
    if any(g) and g in sq56: cand6.append((x, sq56[g][0]))
chosen = None
for (x2, y2) in cand2:
    for (x6, y6) in cand6[:40]:
        try:
            build_W_algorithm(1, x2, y2, x6, y6); chosen = (x2, y2, x6, y6); break
        except AssertionError:
            continue
    if chosen: break
assert chosen, 'no admissible places found'
x2, y2, x6, y6 = chosen
print(f'B. chosen places: degree-2 x={x2} (a+b*s, s^2=2), degree-6 x={x6} (coeffs of Z^0..Z^5 mod Phi7)')

def conv_alg(h, lam):
    M = 5 ** h
    alpha_w, gamma_w = build_W_algorithm(h, x2, y2, x6, y6)
    e = pow(7, -1, 4 * 5 ** (h - 1)); c = pow(lam, e, M); assert pow(c, 7, M) == lam % M
    ci = pow(c, -1, M); i7 = pow(7, -1, M)
    # u (coeffs of X^i)  ->  scalar u(c)  and  W-part: sum u_i c^i Z^i mod Phi7
    to_s = [pow(c, i, M) for i in range(7)]
    to_w = [[0] * 7 for _ in range(6)]
    for i in range(7):
        ci_ = pow(c, i, M)
        if i < 6: to_w[i][i] = (to_w[i][i] + ci_) % M
        else:
            for t in range(6): to_w[t][i] = (to_w[t][i] - ci_) % M
    alpha = [to_s] + [[sum(alpha_w[k][r] * to_w[r][i] for r in range(6)) % M for i in range(7)] for k in range(13)]
    # inverse CRT: (s, w) -> s*e1 + w*(1-e1) in R[Z]/(Z^7-1), e1 = Phi7/7 ; then Z^i -> c^{-i} X^i
    def zmul7(a, b):
        r = [0] * 7
        for i in range(7):
            for j in range(7): r[(i + j) % 7] = (r[(i + j) % 7] + a[i] * b[j]) % M
        return r
    e1 = [i7] * 7; e2 = [(-i7) % M] * 7; e2[0] = (1 - i7) % M
    cols = []
    sc = e1                                  # image of scalar unit
    cols_s = [sc[i] * pow(ci, i, M) % M for i in range(7)]
    gamma = [[cols_s[r]] for r in range(7)]
    for k in range(13):
        wv = [gamma_w[r][k] for r in range(6)] + [0]
        z = zmul7(wv, e2)
        col = [z[i] * pow(ci, i, M) % M for i in range(7)]
        for r in range(7): gamma[r].append(col[r])
    return alpha, gamma, alpha_w, gamma_w

results = []
for h in (1, 2, 3, 4, 6, 12, 20):
    M = 5 ** h
    lams = [l for l in range(1, M) if l % 5] if h <= 2 else \
        [1, M - 1, 2, 3] + [random.randrange(1, M) for _ in range(6)]
    lams = [l for l in lams if l % 5]
    okW = None; n_ok = 0
    for lam in lams:
        alpha, gamma, aw, gw = conv_alg(h, lam)
        if okW is None:
            okW = check_bilinear(aw, gw, lambda u, v: wmul(u, v, M), 6, M)
            assert okW, f'W algorithm fails at h={h}'
        assert len(alpha) == 14
        assert check_bilinear(alpha, gamma, lambda u, v: conv(u, v, lam, M), 7, M), (h, lam)
        n_ok += 1
    results.append((h, n_ok))
    print(f'B. h={h}: 13-product symmetric formula for (Z/5^{h})[Z]/Phi7 OK; '
          f'14-product symmetric formula for X^7-lam OK for {n_ok} unit twists')
print('ALL F5/5-ADIC CONVOLUTION GATE CHECKS PASSED')
