"""Checks of the ingredients of the proof (paper, Section 3). Exact where marked; the host tests are floating point.

1. (exact, symbolic) the trace identity for J = T^2 - DT/6 + rT and S = T + D/3, in the free algebra on symmetric
   T, D with a cyclic trace (Lemma 3);
2. (exact, symbolic) Liu's branch K >= h^4 + (4q-2q^2) h^2 (C-h)^2 + q^2 (C-h)^4 lies below the row/column
   Cauchy-Schwarz bound B: B - Liu = (C-h)^2 Q(h,C) / (m^2 (m-1)^4) with Q a positive definite form for m >= 3
   (exact root counting of the discriminant and the leading coefficient on [3, oo));
3. (exact) the pair list: no pair with N <= 278 needs a certificate, no pair in range has m^10 = N^6, and
   y_int >= y_gen for every one of the 6762 certified pairs;
4. (floating point, sanity test) every inequality of the chain on 60 random Cayley sum graphs Z_N and 60 random
   m-regular bipartite graphs that are not Cayley graphs, N <= 14: S >= 0, (3a), the fold, T^2(i,i) = C^2 h,
   K <= C^2 h^2, K >= Liu's branch, K >= the new branch, hmin <= h <= C, y >= y_gen;
5. (exact) t = tr T^5 equals N^5 L / m^15 with L counted directly, on (Z_7, {0,1,3}) and (Z_8, {0,1,2});
6. (floating point, computational observation, not used in the proof) on a grid of h for every 7th N from 279 to
   788 and every m in range, the larger of the bounds (i), (ii) of the local lemma is never below the larger of
   Liu's two bounds (the order-480 bound and the order-640 three-line bound); prints the largest relative excess.
"""
import itertools, sys
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import numpy as np
import sympy as sp

# ---------- 1. trace identity ----------
T, D = sp.symbols('T D', commutative=False)
r = sp.Symbol('r')
J, JT, S = T**2 - D*T/6 + r*T, T**2 - T*D/6 + r*T, T + D/3


def cyc(expr):
    out = {}
    for term in sp.Add.make_args(sp.expand(expr)):
        c, nc = term.args_cnc()
        w = []
        for f in nc:
            b, e = f.as_base_exp()
            w += [str(b)] * int(e)
        key = min([tuple(w[i:] + w[:i]) for i in range(len(w))] or [()])
        out[key] = sp.expand(out.get(key, 0) + sp.Mul(*c))
    return {k: v for k, v in out.items() if v != 0}


lhs = cyc(JT * S * J)
rhs = cyc(T**5 + D*T*D*T**2/36 - D**2*T**3/9 + 2*r*T**4 + (r*D/3)*T**3 + r**2*T**3 + D*(D - 6*r)**2*T**2/108)
assert lhs == rhs, 'trace identity fails'
print('1. trace identity for tr(J^T S J): holds (free algebra, cyclic trace)')

# ---------- 2. Liu's branch below the row/column bound ----------
h, C, m = sp.symbols('h C m', positive=True)
q = 1/m
P = q*C**2 + (h - q*C)**2/(1 - q)
B = q**2*(2*m*C**2*P - C**4 + (m**2*P - 2*C*m*h + C**2)**2/(m - 1)**2)
Liu = h**4 + (4*q - 2*q**2)*h**2*(C - h)**2 + q**2*(C - h)**4
num, den = sp.fraction(sp.together(B - Liu))
quad = sp.Poly(sp.cancel(num / (C - h)**2 * 1), h, C)
assert sp.expand(num - (C - h)**2 * quad.as_expr()) == 0
assert sp.expand(den - m**2*(m - 1)**4) == 0 or sp.simplify(den/(m**2*(m - 1)**4)).is_constant()
a2, a1, a0 = (sp.expand(quad.coeff_monomial(x)) for x in (h**2, h*C, C**2))
disc = sp.Poly(sp.expand(a1**2 - 4*a2*a0), m)
assert disc.count_roots(3, None) == 0 and disc.eval(3) < 0, 'discriminant not negative on m >= 3'
assert sp.Poly(a2, m).count_roots(3, None) == 0 and sp.Poly(a2, m).eval(3) > 0
print('2. B - Liu = (C-h)^2 Q / (m^2 (m-1)^4), Q positive definite for every m >= 3: holds')

# ---------- 3. pair list ----------
assert not [(N, k) for N in range(1, 279) for k in range(1, N) if 19*k < 2*N and k**10 > N**6]
assert not [(N, k) for N in range(1, 789) for k in range(1, N) if 19*k < 2*N and k**10 == N**6]
npairs = 0
for N in range(279, 789):
    for k in range(1, N):
        if 19*k < 2*N and k**10 > N**6:
            npairs += 1
            Cq = Q(N, k)
            yg = Cq*Cq/N + (1 - Cq/N)**2/(1 - Q(1, N))
            s_, kk = k*k - k, N - 1
            qq, R = divmod(s_, kk)
            yi = Q(N*(k*k + (kk - R)*qq*qq + R*(qq + 1)**2), k**4)
            assert yi >= yg, (N, k)
assert npairs == 6762, npairs
print(f'3. pair list: none for N <= 278, no m^10 = N^6, {npairs} pairs for 279 <= N <= 788, y_int >= y_gen on all')

# ---------- 4. the chain on explicit hosts (floating point) ----------
rng = np.random.default_rng(11)


def regular_bip(N, k):
    while True:
        A = np.zeros((N, N), int)
        for _ in range(k):
            A[np.arange(N), rng.permutation(N)] += 1
        if A.max() == 1:
            return A


def cayley(N, k):
    Sset = rng.choice(N, k, replace=False)
    return np.array([[1 if (a + b) % N in Sset else 0 for b in range(N)] for a in range(N)])


def test(Adj):
    N = Adj.shape[0]; k = Adj[0].sum(); Cf = N/k; W = Cf*Adj
    Rg = [(a, b) for a in range(N) for b in range(N) if Adj[a, b]]; n = len(Rg); pi = np.full(n, 1/n)
    Tk = np.array([[W[a, d]*W[c, b] for (c, d) in Rg] for (a, b) in Rg])
    M = Tk*pi[None, :]
    Ts = np.sqrt(pi)[:, None]*Tk*np.sqrt(pi)[None, :]
    hh = M.sum(1); Dm = np.diag(hh); y = pi @ hh
    Pw = lambda j: np.linalg.matrix_power(Ts, j)
    T2d, K = np.diag(Pw(2))/pi, np.diag(Pw(3))/pi
    hmin = Cf*(2*k - 1)/k**2; qf = 1/k
    liu = hh**4 + (4*qf - 2*qf*qf)*hh**2*(Cf - hh)**2 + qf*qf*(Cf - hh)**4
    P2 = qf*Cf*Cf + (hh - qf*Cf)**2/(1 - qf); F = k*k*P2 - 3*Cf*k*hh + 2*Cf*Cf
    knew = qf*qf*(3*k*Cf*Cf*P2 - 2*Cf**4 + np.where(F >= 0, F, 0)**2/((k - 1)*(k - 2)))
    return dict(S=np.linalg.eigvalsh(Ts + Dm/3).min() > -1e-9,
                fold=np.trace(Pw(4)) <= np.trace(Dm @ Pw(3))*(1 + 1e-12),
                mixed=np.trace(Dm @ Ts @ Dm @ Ts @ Ts) <= np.trace(Dm @ Dm @ Pw(3))*(1 + 1e-12),
                T2=np.allclose(T2d, Cf*Cf*hh), Kup=np.all(K <= Cf*Cf*hh*hh*(1 + 1e-9)),
                Kliu=np.all(K >= liu*(1 - 1e-9)), Knew=np.all(K >= knew*(1 - 1e-9)),
                hrange=np.all(hh >= hmin*(1 - 1e-12)) and np.all(hh <= Cf*(1 + 1e-12)),
                ygen=y >= (Cf*Cf/N + (1 - Cf/N)**2/(1 - 1/N))*(1 - 1e-12), t5=np.trace(Pw(5)))


viol, hosts, noncayley = 0, 0, 0
for trial in range(60):
    N = int(rng.integers(6, 15)); k = int(rng.integers(3, max(4, N//2)))
    for kind, Adj in (('cayley', cayley(N, k)), ('regular', regular_bip(N, k))):
        res = test(Adj); hosts += 1; noncayley += kind == 'regular'
        bad = [x for x, v in res.items() if x != 't5' and not v]
        viol += bool(bad)
        if bad:
            print('violation', kind, N, k, bad)
assert viol == 0
print(f'4. chain inequalities on {hosts} hosts ({noncayley} random regular bipartite): 0 violations (floating point)')

# ---------- 5. t = tr T^5 = N^5 L / m^15 ----------
for N, Sset in ((7, [0, 1, 3]), (8, [0, 1, 2])):
    k = len(Sset)
    Adj = np.array([[1 if (a + b) % N in Sset else 0 for b in range(N)] for a in range(N)])
    L = 0
    for x in itertools.product(range(N), repeat=5):
        p = 1
        for j in range(5):
            p *= sum(1 for v in range(N) if Adj[x[j], v] and Adj[x[j - 1], v] and Adj[x[j - 2], v])
            if not p:
                break
        L += p
    t_count = Q(N**5*L, k**15)
    t_trace = test(Adj)['t5']
    assert abs(float(t_count) - t_trace) < 1e-9*float(t_count)
    print(f'5. Z_{N}, A={Sset}: L = {L}, N^5 L/m^15 = {float(t_count):.10f} = tr T^5')

# ---------- 6. comparison with Liu's local bounds (observation) ----------
worst_low, best = 1.0, 0.0
for N in range(279, 789, 7):
    for k in range(1, N):
        if 19*k >= 2*N:
            break
        if k**10 <= N**6:
            continue
        Cf = N/k; qf = 1/k; hs = np.linspace(Cf*(2*k - 1)/k**2, Cf, 4001)
        old = hs**4 + (4*qf - 2*qf*qf)*hs**2*(Cf - hs)**2 + qf*qf*(Cf - hs)**4
        l640 = hs**4 + (5*qf - 6*qf*qf)*hs**2*(Cf - hs)**2 + qf*qf*(Cf - hs)**2*(Cf - 2*hs)**2
        P2 = qf*Cf*Cf + (hs - qf*Cf)**2/(1 - qf); F = k*k*P2 - 3*Cf*k*hs + 2*Cf*Cf
        new0 = qf*qf*(3*k*Cf*Cf*P2 - 2*Cf**4); new = new0 + qf*qf*np.where(F >= 0, F, 0)**2/((k - 1)*(k - 2))
        ours, liu = np.maximum(np.maximum(old, new0), new), np.maximum(old, l640)
        rel = (ours - liu)/liu
        worst_low, best = min(worst_low, rel.min()), max(best, rel.max())
assert worst_low > -1e-12
print(f'6. local bounds vs Liu\'s (observation, floating point): never below; largest relative excess {best:.2f}')
print('ingredient checks finished: all assertions held')
