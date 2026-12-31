"""Attempts to break the statements of the paper: brute force, random schedules, symbolic identities, nearby schedules, corrupted programs."""
import itertools, math, os, random, subprocess, sys
import numpy as np, sympy as sp
from flint import arb
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); sys.dont_write_bytecode = True
import first as F, second as D
E = (); rng = random.Random(3); zero = lambda x: x.contains(0) and x.rad() < arb("1e-60")
def st(n): return [E] if n == 0 else [("s", a, b) for i in range(n) for a in st(i) for b in st(n-1-i)]
def gt(n): return [E] if n == 0 else [("g", b, a) for i in range(n) for b in gt(i) for a in st(n-1-i)]
def rs(n): i = rng.randrange(n) if n else 0; return ("s", rs(i), rs(n-1-i)) if n else E
def rg(n): i = rng.randrange(n) if n else 0; return ("g", rg(i), rs(n-1-i)) if n else E
def size(t): return 1 if t == E else size(t[1])+size(t[2])
def ranges(t, o=0): return {} if t == E else {**ranges(t[1], o), **ranges(t[2], o+size(t[1])), o+size(t[1])-1: (o, o+size(t)-1)}
def brute():
    A = [None, arb(1)]
    for L in range(2, 301):
        v = {i: D.J(A[i], A[L-i]) for i in range(1, L//2+1)}; e = v[L//2]; assert all(x < e or x.overlaps(e) for x in v.values()); A.append(e)
    pre = D.best(8); num = 0
    for n in range(1, 9):
        c, k = [], n
        while k: c.append(pre[k]); k -= pre[k]
        t = E
        for L in c[::-1]: t = ("g", t, D.tree(L))
        w = 1/D.gchain(t)[1]; al = gt(n) if n <= 7 else [rg(n) for _ in range(3000)]; num += len(al); assert all(1/D.gchain(q)[1] < w or (1/D.gchain(q)[1]).overlaps(w) for q in al)
    print(f"brute force: the even split is best for all L <= 300; h_N is best among {num} basic schedules with up to 8 steps")
def rows(h): n = len(h); return [[(h[j] if j < n else arb(1)) if j >= i else arb(0) for j in range(n+1)] for i in range(n+1)]
def bil(P, u, v): return sum((u[i]*D.dot(P[i], v) for i in range(len(u)) if not u[i] == 0), arb(0))
def Sk(L, k, n):
    r = [arb(0)]*n
    for (i, j), v in L.items():
        if i <= k < j: r[j] += v
        elif j <= k < i: r[j] -= v
    return r
def bal(t, c, kind):                                     # a c-balanced matrix by Lemma 9
    if t == E: return [[arb(1)]]
    f = D.sblock if kind == "s" else D.gchain; hr, r, _ = D.sblock(t[2]); A = 1/r; Al = 1/f(t[1])[1]; X = 1/f(t)[1]; y = X-Al-A if kind == "s" else (X-Al-2*A)/2; q = 1/y if kind == "s" else 2/y
    P = bal(t[1], q, kind); R = bal(t[2], 1/y, "s"); T = D.glue(P, R, [D.dot(x, hr+[arb(1)])/A for x in R], A/y, arb(rng.randint(0, 3))/4); return D.mix((q-c)/(q+(1 if kind == "s" else 2)/X), T)
def formulas():
    cnt = 0
    for q in range(120):
        kind = "sg"[q % 2]; n = rng.randrange(1, 10); t = rs(n) if kind == "s" else rg(n); h, r, L = (D.sblock if kind == "s" else D.gchain)(t); X = rows(h); B = 1/r; c = arb(rng.randint(-40, 40))/8; R = ranges(t); assert len(R) == n
        assert all(j < 0 or i == n or R[i][0] <= j <= R[i][1] for i, j in L)                                         # J lies in the ranges and the last row
        for P, cc in ((bal(t, c, kind), c), ([[arb(1)]*(n+1)]*(n+1), -(1 if kind == "s" else 2)/B)):
            WP = [[bil(P, [X[i][l]-(i == l) for l in range(n+1)], [arb(int(l == j)) for l in range(n+1)]) for j in range(n+1)] for i in range(n+1)]
            assert zero(P[n][n]-1) and all(zero(WP[e][e]-WP[e][j]) for e, (lo, hi) in R.items() for j in range(lo, hi+1))
            for k in range(n):
                v = Sk(L, k, n+1)
                if kind == "s": v = [a+b for a, b in zip(v, X[k+1])]
                assert zero(D.dot(P[k], v)+(cc*B*B if kind == "s" else cc/2))
            assert zero(bil(P, X[0], X[0])-B*B) if kind == "s" else zero(WP[0][0]+P[0][0]/2-B/2); cnt += 1
    print(f"formulas: Lemmas 7, 8, 9 hold for {cnt} balanced matrices of random schedules, with random real c")
def forms(t):
    h, eta, L = D.gchain(t); h = [float(x) for x in h]; N = len(h); M = N+1; iu = np.triu_indices(M); I = np.eye(M); X = np.array([[(h+[1.])[j] if j >= i else 0. for j in range(M)] for i in range(M)])
    q = lambda a, b: (np.outer(a, b)+np.outer(b, a))[iu]*np.where(iu[0] == iu[1], .5, 1.); L = {k: float(v) for k, v in L.items()}; L[N, -1] = float(eta)
    s = lambda X, i, j: np.r_[-q(I[j], X[i]-X[j])-.5*q(I[i]-I[j], I[i]-I[j]), I[i]-I[j]] if j >= 0 else np.r_[-.5*q(I[i], I[i]), I[i]]
    u = [np.r_[sum(((-1 if i < j else 1)*l*q(I[j], I[k]) for (i, j), l in L.items() if j >= 0 and min(i, j) <= k < max(i, j)), 0*q(I[0], I[0])), 0*I[0]]/float(eta) for k in range(N)]
    R = ranges(t); rg_ = [(e, j) for e, (lo, hi) in R.items() for j in range(lo, hi+1) if j != e]+[(N, j) for j in range(N)]+[(N, -1)]; return h, float(eta), L, X, s, u, rg_, np.r_[0*q(I[0], I[0]), I[0]], iu
def independence():
    T = [t for n in range(1, 6) for t in gt(n)]+[rg(rng.randrange(6, 13)) for _ in range(40)]; lo = 9.
    for t in T:
        h, eta, L, X, s, u, r, f0, iu = forms(t); M = np.array([s(X, i, j) for i, j in r]+[f0]+u); M /= np.linalg.norm(M, axis=1)[:, None]; v = np.linalg.svd(M, compute_uv=False); assert len(M) <= M.shape[1] and v[-1] > 1e-9, t; lo = min(lo, v[-1])
        N = len(h); e = np.zeros(M.shape[1]); e[[k for k in range(len(iu[0])) if iu[0][k] == iu[1][k] == N]] = 1; M2 = np.vstack([M, e]); w = np.linalg.svd(M2, compute_uv=False); assert len(M2) > M2.shape[1] or w[-1] < 1e-10                # with P_NN added, identity (4) is a relation
    print(f"independence: Lemma 10(iii) holds for {len(T)} schedules (floating point, smallest singular value {lo:.1e}); adding P_NN creates the relation (4)")
def identities():
    X, w, m = sp.symbols("X w m", positive=True); Y = (1-X)/(1+X); x = X*w; y = X*(1-w)/(1+w); z = Y; t = (1-x)/(1+x); z0 = lambda e: sp.expand(sp.fraction(sp.together(e))[0]) == 0
    assert z0((t+y)*(t+z)-2*t**2-2*X*w*(1-X)*(1-w)*(1+X)*(x-z)/((1+X)*(1+w)*(1+X*w)**2)); z = Y*m; v = Y*(1-m)/(1+m); P = 2+2*y*z-(1+y+z-y*z)*(x+v); U, a, b, c, d = sp.symbols("U a b c d")
    e = sp.expand((b+c)*(1-U**2)+b*c*(1+U)**2-(1-U)**2); k = e.coeff(U, 2); Pp = e.coeff(U, 1)+k*(a+d); Qq = e.coeff(U, 0)+k*a*d; assert sp.expand(Pp-(2+2*b*c-(1+b+c-b*c)*(a+d))) == 0
    Q = Qq.subs({a: x, b: y, c: z, d: v}, simultaneous=True); assert z0(Q**2+(x+v)*P*Q-x*v*P**2+4*X*(1-X)*(1+X)*(x-z)*(1+X)*(1+w)*(1+m)*(y-v)*(m*w+m+w-1)**2/((1+X)**3*(1+m)**2*(1+w)**2))
    for _ in range(20000):
        x, y, z, v, B = (math.exp(rng.uniform(-6, 6)) for _ in range(5)); J = lambda a, b: (a+b+math.sqrt(a*a+6*a*b+b*b))/2; G = lambda B, A: B+2*A+(-B+math.sqrt(B*B+8*A*B))/2; r = J(x, J(y, z))/J(J(x, y), z)-1; assert abs(r) < 1e-13 or (r > 0) == (x > z)
        x, z = max(x, z), min(x, z); y, v = max(y, v), min(y, v); assert J(J(x, v), J(y, z)) > J(J(x, y), J(z, v))*(1-1e-13) and G(G(B, z), x) > G(G(B, x), z)*(1-1e-13)
    print("identities: the two identities in the proof of Lemma 2 hold; Lemmas 2 and 5(ii) hold at 20000 random points")
def nearby():
    pre = D.best(34); g = np.random.default_rng(5); cnt = 0; keep = []; test = D.test; D.test = lambda t, P, N: (keep.append((t, P)), {})[1]
    for N in (3, 8, 17, 26, 29, 34):
        keep.clear(); D.run(N, pre); t, P = keep[0]; P = np.array([[float(v) for v in r] for r in P]); h, eta, L, X, s, u, r, f0, iu = forms(t); m = np.einsum("ij,ij->i", X-np.eye(N+1), P); f = m+np.diag(P)/2; z = np.r_[P[iu], f]/f[0]; assert np.allclose([w@z for w in u], 0, atol=1e-9)
        for _ in range(5):
            de = g.normal(size=N); de *= 1e-7/np.linalg.norm(de); h2 = np.array(h)+de; X2 = X.copy()
            for i in range(N+1): X2[i, i:N] = h2[i:]
            tau = eps = 1e-3; M = np.array([s(X2, i, j) for i, j in r]+[f0]+u); b = np.array([0. if q in L else eps for q in r]+[1.]+list(tau*de/np.linalg.norm(de))); nn = np.linalg.norm(M, axis=1); z2 = z+np.linalg.lstsq(M/nn[:, None], (b-M@z)/nn, rcond=None)[0]
            P2 = np.zeros((N+1, N+1)); P2[iu] = z2[:len(iu[0])]; P2 = P2+P2.T-np.diag(np.diag(P2)); dg = np.sqrt(np.diag(P2)); assert np.linalg.eigvalsh(P2/np.outer(dg, dg))[0] > 0
            al = [(i, j) for i in range(N+1) for j in range(-1, N+1) if i != j]; assert all(s(X2, i, j)@z2 > (-1e-12 if (i, j) in L else 0) for i, j in al)
            gain = P2[N, N]/2/eta-1; assert gain > .5*tau*np.linalg.norm(de), (N, gain); cnt += 1
    D.test = test; print(f"nearby: at {cnt} random schedules near h_N, N = 3, ..., 34, a function with a larger worst case is found (floating point)")
def mutants():
    n = 0
    for f, a, w in (("first.py", ["tree", "--mutate", "CHI"], "FAILED"), ("first.py", ["tree", "--mutate", "ORDER"], "FAILED"), ("first.py", ["region", "--mutate", "SMALL"], "FAILED"), ("second.py", ["20", "30", "--mutate", "CHI"], "failures 8"), ("second.py", ["20", "30", "--mutate", "LAM"], "failures 11")):
        r = subprocess.run([sys.executable, "-B", os.path.join(HERE, f)]+a, capture_output=True, text=True); assert r.returncode == 1 and w in r.stdout, (f, a, r.stdout, r.stderr); n += 1
    print(f"mutants: {n} of {n} corrupted versions rejected (correlation 0.95 for 1/2, larger part first, constant 0.9 for 0.9928, weight changed by 1 percent)")
brute(); formulas(); independence(); identities(); nearby(); mutants(); print("stress: all checks passed")
