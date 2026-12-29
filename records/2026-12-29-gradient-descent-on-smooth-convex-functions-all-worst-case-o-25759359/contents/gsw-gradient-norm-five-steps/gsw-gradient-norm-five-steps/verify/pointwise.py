"""Pointwise tests written apart from both verifiers (own formulas; exact Fractions in `oned` and the box part of `replay`, floating point elsewhere).
  pointwise.py oned N SAMPLES     random schedules, also negative and huge: find a 1D test function by search and run gradient descent on it exactly
  pointwise.py replay N SAMPLES   random points of random stored boxes and cones: rebuild x*, check every interpolation inequality including those of x*, run the method
"""
import glob, json, os, random, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
import numpy as np
R2 = 2**.5; 
OPT = {2: [[(3+(9+8*R2)**.5)/4, R2]], 3: [[1.5, 1+R2, R2]], 4: [], 5: [[1.5, (7+4*R2)**.5, R2, 2., R2]]}
_a = R2-1; B4 = 1+(-(_a+1)+((_a+1)**2+4*_a)**.5)/(2*_a); _a = 1/(1+R2+B4); C4 = 1+(-_a+(_a*_a+2*_a)**.5)/_a; OPT[4] = [[1.5, C4, R2, B4], [1.5, C4, B4, R2]]      # closed forms of Section 2
OPT = {n: [np.array(h) for h in v] for n, v in OPT.items()}; DN = {n: 1/(1+2*v[0].sum()) for n, v in OPT.items()}
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data"); Q = {2: Fr(1318928, 10**7), 3: Fr(857872, 10**7), 4: Fr(623404, 10**7), 5: Fr(481422, 10**7)}
def solve_exact(A, b):
    M = [list(r)+[c] for r, c in zip(A, b)]; n = len(M)
    for k in range(n):
        p = next(i for i in range(k, n) if M[i][k] != 0); M[k], M[p] = M[p], M[k]; M[k] = [x/M[k][k] for x in M[k]]
        for i in range(n):
            if i != k and M[i][k] != 0: g = M[i][k]; M[i] = [x-g*y for x, y in zip(M[i], M[k])]
    return [r[n] for r in M]
def full_check(P, f, h, solve, tol):
    """Vectors as combinations of g_0..g_N. x_0 = 0, x* = sum c_j g_j with <g_i, x_i - x*> = f_i + |g_i|^2/2. All (N+2)(N+1) inequalities; returns |g_N|^2/2."""
    n = len(P); N = n-1; ip = lambda a, b: sum(a[i]*P[i][j]*b[j] for i in range(n) for j in range(n)); E = [[int(i == j) for j in range(n)] for i in range(n)]
    X = [[0]*n]
    for m in range(N): X.append([x-h[m]*g for x, g in zip(X[-1], E[m])])                      # the method itself
    c = solve(P, [ip(E[i], X[i])-f[i]-P[i][i]/2 for i in range(n)]); X = X+[c]; G = E+[[0]*n]; F = list(f)+[0]
    for i in range(n+1):
        for j in range(n+1):
            if i != j: d = [a-b for a, b in zip(G[i], G[j])]; s = F[i]-F[j]-ip(G[j], [a-b for a, b in zip(X[i], X[j])])-ip(d, d)/2; assert s >= -tol, (i, j, float(s))
    assert f[0] == 1; return P[N][N]/2
def sym(v, n):
    M = [[0]*n for _ in range(n)]; it = iter(v)
    for r in range(n):
        for c in range(r, n): M[r][c] = M[c][r] = next(it)
    return M
def main():
    mode, N, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); rnd = random.Random(11); rs = np.random.default_rng(2); q = Q[N]; D = DN[N]; assert 0 < float(q)-D < 2e-6
    if mode == "oned":
        from cover import AB, RS, pick
        kinds = [0]*4; none = 0; worst = 1e9
        for s in range(n):
            R = rnd.choice([3, 8, 100, 4096]); h = [Fr(rnd.randint(-R*1024 if s % 2 == 0 else 0, R*1024), 1024) for _ in range(N)]
            sg = min(h) < 0; H = np.array([[float(x) for x in h]]); k, i = pick(H, H, float(q), signed=sg); k, i = int(k[0]), int(i[0])
            if k < 0: none += 1; assert not sg, h; continue
            if k == 2: mu = Fr(1)/Fr(RS[i]); g = lambda x: mu*x; F = lambda x: mu*x*x/2; x0 = Fr(1)
            else:
                if k == 0: a = 1/(1+sum(h)); b = a; x0 = Fr(1)
                elif k == 1: a = Fr(1); b = (h[i]-1)/(1+sum(h[i+1:], Fr(0))); x0 = 1+sum(h[:i], Fr(0))
                else: a, b = Fr(AB[i][0], 256), Fr(AB[i][1], 256); x0 = Fr(1)
                g = lambda x: min(max(x, -b), a); F = lambda x: a*x-a*a/2 if x > a else (-b*x-b*b/2 if x < -b else x*x/2)
            x = x0
            for t in h: x -= t*g(x)
            v = g(x)**2/2/F(x0); assert type(v) is Fr and v >= q, (h, k, float(v)); kinds[k] += 1; worst = min(worst, float(v-q))
        print(f"oned N={N}: {n} schedules, value >= q by exact runs: Huber {kinds[0]}, overshoot {kinds[1]}, quadratic {kinds[2]}, two-threshold {kinds[3]};"
              f" {none} nonnegative ones left to boxes; smallest margin {worst:.2e}")
    else:
        fs = sorted(glob.glob(os.path.join(HERE, "certificates", f"boxes_N{N}_*.json"))); B = [b for f in fs for b in json.load(open(f))["boxes"]]; nb = 0
        for b in rnd.sample(B, min(n, len(B))):
            t = [Fr(rnd.randint(0, 64), 64) for _ in range(N)]; d = b["den"]; h = [(l+(u-l)*x)/1024 for l, u, x in zip(b["lo"], b["hi"], t)]; y = [x-Fr(l+u, 2048) for x, l, u in zip(h, b["lo"], b["hi"])]
            f = [Fr(1)]+[Fr(b["f"][i], d)+sum(Fr(b["G"][i][m], d)*y[m] for m in range(N)) for i in range(N)]
            assert full_check([[Fr(x, d) for x in r] for r in sym(b["P"], N+1)], f, h, solve_exact, 0) >= q; nb += 1
        nc = 0; lo = 1; FD = json.load(open(os.path.join(HERE, "fields.json"))); C = []
        for f in sorted(glob.glob(os.path.join(HERE, "certificates", f"cones_N{N}*.json"))): d = json.load(open(f)); C += [(d, c) for c in d["cones"]]
        num = lambda A, b: np.linalg.solve(np.array(A, float), np.array(b, float)); up = [(a, b) for a in range(N+1) for b in range(a, N+1)]
        for d, c in rnd.sample(C, min(n, len(C))):
            hs = min(OPT[N], key=lambda h: abs(h-np.array([sum(p[0]/p[1]*th**k for k, p in enumerate(e)) for th in [root(FD[d["key"]])] for e in FD[d["key"]]["h"]])).max()); nv = N+len(up)-1; den = c["den"]
            def sl(x, hom, i, j):                                                                                  # s_ij at h* as an affine function of the unknowns
                f = [0. if hom else 1.]+list(x[:N]); P = np.array(sym(list(x[N:])+[0. if hom else 2*D], N+1), float)
                if j < 0: return f[i]-P[i][i]/2
                X = np.zeros((N+1, N+1))
                for m in range(N): X[m+1] = X[m]; X[m+1][m] -= hs[m]
                return f[i]-f[j]-P[j]@(X[i]-X[j])-(P[i][i]+P[j][j]-2*P[i][j])/2
            act = [tuple(p) for p in FD[d["key"]]["active"]]; I = np.eye(nv); A = np.array([[sl(I[k], True, *p) for k in range(nv)] for p in act]); r0 = np.array([-sl(np.zeros(nv), False, *p) for p in act])
            fr = d["free"]; rest = [k for k in range(nv) if k not in fr]; x = np.zeros(nv); x[fr] = np.array(c["beta"])/den; x[rest] = np.linalg.lstsq(A[:, rest], r0-A[:, fr]@x[fr], rcond=None)[0]; assert abs(A@x-r0).max() < 1e-9
            P0 = np.array(sym(list(x[N:])+[2*D], N+1)); P1 = np.array(sym(c["P1"], N+1))/den; f0 = np.r_[1., x[:N]]; f1 = np.r_[1., np.array(c["f1"])/den]; ph = np.r_[0., np.array(c["phi"])/den]
            r = d["coord"]; o = [m for m in range(N) if m != r]; G = np.zeros((N+1, N)); G[1:, o] = np.array(c["G"])/den
            tau = 10**rs.uniform(-2, 0); eta = rs.uniform(-1, 1, N)*c["alpha"]/64; eta[r] = 0; h = hs+tau*5/64*(np.array(c["u"])/64+eta); P = (1-tau)*P0+tau*P1; f = (1-tau)*f0+tau*(f1+G@eta)+tau*(1-tau)*ph; f[0] = 1.
            assert np.linalg.eigvalsh(P)[0] > 0; v = full_check(P.tolist(), f.tolist(), list(h), num, 1e-9); assert v > D; lo = min(lo, (v-D)/tau); nc += 1
        print(f"replay N={N}: {nb} boxes exactly, {nc} cones numerically, all inequalities with x* hold; smallest (value - D)/tau {lo:.2e}")
def root(d):
    lo, hi = [a/b for a, b in d["interval"]]; p = [a/b for a, b in d["modulus"]]; ev = lambda t: sum(c*t**k for k, c in enumerate(p)); s = ev(lo) > 0
    for _ in range(80):
        m = (lo+hi)/2
        if (ev(m) > 0) == s: lo = m
        else: hi = m
    return lo
if __name__ == "__main__": main()
