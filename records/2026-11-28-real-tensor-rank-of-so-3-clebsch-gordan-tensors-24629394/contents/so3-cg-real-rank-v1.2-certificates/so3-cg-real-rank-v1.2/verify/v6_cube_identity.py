"""Row 32: exact check, in my own implementation of Q(zeta_7, sqrt(-2)), of
  det Cat_2(a) = (1/42) sum_{k=0}^6 ( z^{-2k} a0 + s z^{-k} a1 + a2 - s z^{k} a3 + z^{2k} a4 )^3 - (7/6) a2^3,   s = i*sqrt2,
plus: det Cat_2 is sl_2-invariant (so it is, up to a C-linear change of variables, the unique invariant cubic on V_2,
i.e. the (2,2->2) CG tensor), and a REAL-field sanity note (the cubes are not real)."""
from fractions import Fraction as F
from itertools import product
# field element: dict {(i,j): Fraction} meaning zeta^i s^j, i in 0..5, j in 0..1 ; zeta^6 = -(1+...+zeta^5), s^2 = -2
def fnorm(e):
    out = {}
    for (i, j), v in e.items():
        i %= 7; c = v
        if j >= 2: c *= (-2) ** (j // 2); j %= 2
        if i == 6:
            for t in range(6): out[(t, j)] = out.get((t, j), 0) - c
        else: out[(i, j)] = out.get((i, j), 0) + c
    return {k: v for k, v in out.items() if v != 0}
def fmul(a, b):
    out = {}
    for (i, j), v in a.items():
        for (k, l), w in b.items(): out[(i + k, j + l)] = out.get((i + k, j + l), 0) + v * w
    return fnorm(out)
def fadd(a, b):
    out = dict(a)
    for k, v in b.items(): out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}
# polynomial in a0..a4 with field coefficients: dict {exponent tuple: field elem}
def pmul(p, q):
    out = {}
    for m, c in p.items():
        for n, d in q.items():
            k = tuple(x + y for x, y in zip(m, n)); out[k] = fadd(out.get(k, {}), fmul(c, d))
    return {k: v for k, v in out.items() if v}
def padd(p, q):
    out = dict(p)
    for k, v in q.items(): out[k] = fadd(out.get(k, {}), v)
    return {k: v for k, v in out.items() if v}
def e(i): t = [0] * 5; t[i] = 1; return tuple(t)
S = {}
for k in range(7):
    coef = [{((-2 * k) % 7, 0): F(1)}, {((-k) % 7, 1): F(1)}, {(0, 0): F(1)}, {((k) % 7, 1): F(-1)}, {((2 * k) % 7, 0): F(1)}]
    L = {e(p): fnorm(coef[p]) for p in range(5)}
    S = padd(S, pmul(pmul(L, L), L))
S = {m: fmul(c, {(0, 0): F(1, 42)}) for m, c in S.items()}
S = padd(S, {(0, 0, 3, 0, 0): {(0, 0): F(-7, 6)}})
detcat = {(1, 0, 1, 0, 1): 1, (0, 1, 1, 1, 0): 2, (1, 0, 0, 2, 0): -1, (0, 2, 0, 0, 1): -1, (0, 0, 3, 0, 0): -1}
target = {m: {(0, 0): F(v)} for m, v in detcat.items()}
print("8-cube identity holds exactly in Q(zeta7, sqrt-2)[a0..a4]:", S == target)
# sl2 invariance of det Cat_2 for f = sum binom(4,i) a_i u^{4-i} v^i : E = u d/dv acts by a_i -> i a_{i-1}; F = v d/du : a_i -> (4-i) a_{i+1}
def dpoly(P, rule):
    out = {}
    for m, c in P.items():
        for i in range(5):
            if m[i] == 0: continue
            for j, w in rule(i):
                k = list(m); k[i] -= 1; k[j] += 1; k = tuple(k); out[k] = out.get(k, 0) + c * m[i] * w
    return {k: v for k, v in out.items() if v != 0}
Erule = lambda i: [(i - 1, i)] if i > 0 else []     # derivation d/dt of a_i(t)= coefficient flow
Frule = lambda i: [(i + 1, 4 - i)] if i < 4 else []
P = {m: F(v) for m, v in detcat.items()}
print("det Cat_2 killed by both sl2 raising/lowering derivations (invariant):", dpoly(P, Erule) == {} and dpoly(P, Frule) == {})
