#!/usr/bin/env python3
"""Build an explicit symmetric bilinear algorithm of length 13 for multiplication in F_{5^6}
over F_5, by Chudnovsky-type interpolation on an elliptic curve E/F_5 with 10 rational points.

Construction (Randriambololona, J. Complexity 28 (2012), Prop. 4.3(b), with m = 6, l = 1):
  * F_{5^6} = F_5[t]/(m(t)); P in E(F_{5^6}) a point of exact degree 6.
  * L(6O) has basis 1, x, y, x^2, xy, x^3; evaluation at P is checked to be bijective.
  * L(12O) has basis 1, x, y, x^2, xy, x^3, x^2y, x^4, x^3y, x^5, x^4y, x^6; the map
    (values at the 9 affine rational points, x^6-coefficient ("value at O"), value at a
    point R of degree 2) into F_5^10 x F_25 is checked to be injective.
  * products: 9 + 1 rational products, and 3 (Karatsuba) for the F_25 product at R: 13.
Writes rank13_f5_6.json with the polynomial m, the forms a_r (= b_r) and the vectors c_r.
Only the standard library is used; all arithmetic is exact modulo 5.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import itertools, json, sys

p = 5

def inv(a): return pow(a % p, p - 2, p)

# ---- F_5[t]/(m) ------------------------------------------------------------
def pmod(a, m):
    a = [c % p for c in a]
    while len(a) >= len(m):
        if a[-1] == 0: a.pop(); continue
        f = a[-1] * inv(m[-1]) % p; s = len(a) - len(m)
        for i, c in enumerate(m): a[s + i] = (a[s + i] - f * c) % p
        a.pop()
    return a + [0] * (len(m) - 1 - len(a))

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
    return r

def irreducible(m):
    n = len(m) - 1
    for d in range(1, n // 2 + 1):
        for tail in itertools.product(range(p), repeat=d):
            g = list(tail) + [1]
            if not any(pmod(m, g)): return False
    return True

m6 = next(list(t) + [1] for t in itertools.product(range(p), repeat=6) if t[0] and irreducible(list(t) + [1]))
N = 6
def fmul(a, b): return pmod(pmul(a, b), m6)
def fadd(a, b): return [(x + y) % p for x, y in zip(a, b)]
def fsub(a, b): return [(x - y) % p for x, y in zip(a, b)]
def fpow(a, e):
    r = [1] + [0] * (N - 1)
    while e:
        if e & 1: r = fmul(r, a)
        a = fmul(a, a); e >>= 1
    return r
def finv(a): return fpow(a, p ** N - 2)
def fconst(c): return [c % p] + [0] * (N - 1)
ZERO = fconst(0)

# ---- curve with 10 rational points -------------------------------------------
def count_points(a, b):
    return 1 + sum(1 for x in range(p) for y in range(p) if (y * y - x ** 3 - a * x - b) % p == 0)
a_, b_ = next((a, b) for a in range(p) for b in range(p)
              if (4 * a ** 3 + 27 * b ** 2) % p and count_points(a, b) == 10)
affine = [(x, y) for x in range(p) for y in range(p) if (y * y - x ** 3 - a_ * x - b_) % p == 0]
assert len(affine) == 9

# ---- F_25 = F_5[s]/(s^2 - 2) for the degree-2 point R ------------------------
NR = 2  # 2 is a non-square mod 5
def g_mul(u, v): return ((u[0] * v[0] + NR * u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)
g_els = [(u0, u1) for u0 in range(p) for u1 in range(p)]
def g_pow(u, e):
    r = (1, 0)
    for _ in range(e): r = g_mul(r, u)
    return r
R_candidates = [(X, Y) for X in g_els for Y in g_els
                if (X[1] or Y[1]) and
                tuple((c1 - c2) % p for c1, c2 in zip(g_mul(Y, Y), tuple((c + d + e) % p for c, d, e in zip(g_pow(X, 3), g_mul((a_, 0), X), (b_, 0))))) == (0, 0)]

# ---- a point P of exact degree 6 -------------------------------------------------
def frob(a): return fpow(a, p)
def on_curve(X, Y): return fsub(fmul(Y, Y), fadd(fadd(fpow(X, 3), fmul(fconst(a_), X)), fconst(b_))) == ZERO
def is_square(a): return a == ZERO or fpow(a, (p ** N - 1) // 2) == fconst(1)
def fsqrt(a):  # Tonelli-Shanks in F_{5^6}
    if a == ZERO: return ZERO
    q, s = p ** N - 1, 0
    while q % 2 == 0: q //= 2; s += 1
    z = next(fconst(0)[:0] + list(c) for c in itertools.product(range(p), repeat=N) if list(c) != ZERO and not is_square(list(c)))
    M, c, t, r = s, fpow(z, q), fpow(a, q), fpow(a, (q + 1) // 2)
    while t != fconst(1):
        i, tt = 0, t
        while tt != fconst(1): tt = fmul(tt, tt); i += 1
        b = c
        for _ in range(M - i - 1): b = fmul(b, b)
        M, c, t, r = i, fmul(b, b), fmul(t, fmul(b, b)), fmul(r, b)
    return r

B6 = ["1", "x", "y", "x2", "xy", "x3"]
B12 = ["1", "x", "y", "x2", "xy", "x3", "x2y", "x4", "x3y", "x5", "x4y", "x6"]
def mono(name, X, Y, mul, one):
    ex = {"1": (0, 0), "x": (1, 0), "y": (0, 1), "x2": (2, 0), "xy": (1, 1), "x3": (3, 0), "x2y": (2, 1),
          "x4": (4, 0), "x3y": (3, 1), "x5": (5, 0), "x4y": (4, 1), "x6": (6, 0)}[name]
    r = one
    for _ in range(ex[0]): r = mul(r, X)
    for _ in range(ex[1]): r = mul(r, Y)
    return r

def rank_mod_p(rows):
    M = [r[:] for r in rows]; rk = 0; ncol = len(M[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(M)) if M[i][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; iv = inv(M[rk][c])
        M[rk] = [v * iv % p for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] % p:
                f = M[i][c]; M[i] = [(v - f * w) % p for v, w in zip(M[i], M[rk])]
        rk += 1
    return rk

def solve_mod_p(A, B):  # A square invertible (n x n), B n x k; returns A^{-1} B
    n = len(A); M = [A[i][:] + B[i][:] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] % p)
        M[c], M[piv] = M[piv], M[c]; iv = inv(M[c][c]); M[c] = [v * iv % p for v in M[c]]
        for i in range(n):
            if i != c and M[i][c] % p:
                f = M[i][c]; M[i] = [(v - f * w) % p for v, w in zip(M[i], M[c])]
    return [row[n:] for row in M]

def eval_at_P(names, X, Y):  # matrix: column j = coordinates of basis function j at P
    vals = [mono(nm, X, Y, fmul, fconst(1)) for nm in names]
    return [[vals[j][i] for j in range(len(names))] for i in range(N)]

found = None
for xc in itertools.product(range(p), repeat=N):
    X = list(xc)
    if fpow(X, p ** 3) == X or fpow(X, p ** 2) == X: continue  # x(P) must generate F_{5^6}
    rhs = fadd(fadd(fpow(X, 3), fmul(fconst(a_), X)), fconst(b_))
    if not is_square(rhs): continue
    Y = fsqrt(rhs); assert on_curve(X, Y)
    E6 = eval_at_P(B6, X, Y)
    if rank_mod_p(E6) != 6: continue
    for R in R_candidates:
        rows = []
        for (px, py) in affine:
            rows.append([mono(nm, px, py, lambda u, v: u * v % p, 1) for nm in B12])
        rows.append([1 if nm == "x6" else 0 for nm in B12])  # x^6-coefficient
        valsR = [mono(nm, R[0], R[1], g_mul, (1, 0)) for nm in B12]
        rows.append([v[0] for v in valsR]); rows.append([v[1] for v in valsR])
        if rank_mod_p(rows) == 12:
            found = (X, Y, R, E6, rows); break
    if found: break
assert found, "no admissible (P, R) found"
X, Y, R, E6, EV12 = found

# forms a_r on F_{5^6} (coordinates in the basis 1, t, ..., t^5)
E6inv = solve_mod_p(E6, [[int(i == j) for j in range(6)] for i in range(6)])  # coefficient vector of phi(x) = E6inv x
def compose_row(row6):  # linear form on L(6O) coefficients -> form on F_{5^6} coordinates
    return [sum(row6[k] * E6inv[k][j] for k in range(6)) % p for j in range(6)]
forms = []
for (px, py) in affine:
    forms.append(compose_row([mono(nm, px, py, lambda u, v: u * v % p, 1) for nm in B6]))
forms.append(compose_row([1 if nm == "x3" else 0 for nm in B6]))
vR = [mono(nm, R[0], R[1], g_mul, (1, 0)) for nm in B6]
f0 = compose_row([v[0] for v in vR]); f1 = compose_row([v[1] for v in vR])
forms += [f0, f1, [(u + v) % p for u, v in zip(f0, f1)]]
assert len(forms) == 13
# V = Lmat * m  (12 x 13): products 0..9 map to themselves; R part: (m10 + 2 m11, m12 - m10 - m11)
L = [[0] * 13 for _ in range(12)]
for i in range(10): L[i][i] = 1
L[10][10] = 1; L[10][11] = NR % p
L[11][12] = 1; L[11][10] = p - 1; L[11][11] = p - 1
H = solve_mod_p(EV12, L)                        # coefficients of fg in B12, as a function of m
EP12 = eval_at_P(B12, X, Y)                     # evaluation of L(12O) at P
Cmat = [[sum(EP12[i][k] * H[k][r] for k in range(12)) % p for r in range(13)] for i in range(6)]
cvecs = [[Cmat[i][r] for i in range(6)] for r in range(13)]

out = {"field": "F_5[t]/(m(t)), m given by coefficients of t^0..t^6", "m": m6,
       "curve": {"a": a_, "b": b_, "equation": "y^2 = x^3 + a x + b over F_5", "rational_points": 10},
       "P_x": X, "P_y": Y, "R": {"x": list(R[0]), "y": list(R[1]), "F25": "F_5[s]/(s^2-2)"},
       "rank": 13, "symmetric": True,
       "a": forms, "b": forms, "c": cvecs}
json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else "rank13_f5_6.json", "w"), indent=1)
print("built symmetric rank-13 algorithm: m =", m6, " curve a,b =", a_, b_)
