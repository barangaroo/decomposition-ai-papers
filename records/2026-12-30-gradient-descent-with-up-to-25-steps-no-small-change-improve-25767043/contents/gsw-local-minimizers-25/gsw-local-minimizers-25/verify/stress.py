"""Stress tests for Theorem 1.  Every part tries to break the claims or the verifiers."""
import json, os, random, sys
import numpy as np
from flint import arb, arb_mat
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
import first as F1, second as F2
random.seed(1); DATA = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data", "points.json")))
def all_trees(n, S={0: [()]}, G={0: [()]}):
    for k in range(1, n+1):
        if k not in S: S[k] = [("s", a, b) for i in range(k) for a in S[i] for b in S[k-1-i]]; G[k] = [("g", b, a) for i in range(k) for b in G[i] for a in S[k-1-i]]
    return G[n]
def residual_ok(t, spoil):                              # Lemma 3 with the first program's forms and multipliers
    h, eta, L = F1.gchain(t); N = len(h); F1.add(L, N, -1, eta); F = F1.Form(N); o, z = arb(1), arb(0); r = [z]*F.d; r[F.sv] = eta; r[F.p(N, N)] = -o/2
    if spoil: k = random.choice(sorted(L)); L[k] = L[k]*(1+arb(10)**-20)
    for (i, j), v in L.items(): r = [a-v*b for a, b in zip(r, F.row(i, j, h, o, z))]
    return all(v > 0 for v in L.values()) and all(x.contains(0) and x.rad() < arb(10)**-50 for x in r)
c = 0
for n in range(1, 7):
    for t in all_trees(n): assert residual_ok(t, False) and not residual_ok(t, True), t; c += 1
print(f"identity: holds for all {c} basic schedules with 1..6 steps; a relative change of 1e-20 in one multiplier is seen every time")
c = 0
for n in range(1, 26):
    T1, T2 = F1.trees(n), F2.best(n); assert {F1.word(t) for t in T1} == {F2.word(t) for t in T2} and len(T1) == len(T2)
    for t in T1: h, eta, L = F1.gchain(t); g, V, w = F2.grec(t); assert set(L) == set(w) and all(L[k].overlaps(w[k]) for k in L) and all(x.overlaps(y) for x, y in zip(h, g)) and (eta*V).overlaps(arb(1)); c += 1
print(f"agreement: both programs find the same {c} best schedules, steps and multipliers")
R = []
for n in range(1, 6): R.append((sum(F1.run(t)[0] for t in all_trees(n)), len(all_trees(n))))
print("all basic schedules (Proposition 4 checked by the first program):", ", ".join(f"N={n+1}: {a} of {b} pass" for n, (a, b) in enumerate(R)))
def best_exhaustive(n):                                 # largest sum over all trees, no dynamic program
    v = [(F2.grec(t)[1], F2.word(t)) for t in all_trees(n)]; m = max(v, key=lambda x: float(x[0].mid()))[0]; return {w for x, w in v if x.overlaps(m)}
for n in range(1, 8): assert best_exhaustive(n) == {F2.word(t) for t in F2.best(n)}, n
print("enumeration: exhaustive search over all trees gives the same best schedules for N = 1..7")
e = (); s2 = ("s", e, e); bad = [("g", ("g", e, s2), e), ("g", ("g", e, e), ("s", e, ("s", e, ("s", e, e))))]
for t in bad: ok, msg, _ = F1.run(t); assert not ok; print("control", [round(float(x), 4) for x in F1.gchain(t)[0]], "does not pass")
# corrupted data must be refused by the second program
def spoil_steps(t, x, m, rel):
    old = F2.grec
    def g(u):
        h, V, w = old(u); return (h[:m]+[h[m]*(1+arb(rel))]+h[m+1:] if u == t else h), V, w
    F2.grec = g
    try: return F2.check(t, x)[0]
    except AssertionError: return False
    finally: F2.grec = old
k = 0
for n in range(3, 26):
    for t in random.sample(F2.best(n), min(2, len(F2.best(n)))):
        x = DATA[F2.word(t)]; assert F2.check(t, x)[0]; assert not spoil_steps(t, x, random.randrange(n), 1e-12); assert not F2.check(t, [v+random.choice((-1, 1))*.5 for v in x])[0]; k += 2
print(f"corruption: {k} corrupted inputs (one step changed by 1e-12 relative; stored coordinates shifted by 0.5) refused")
# the conclusion itself at nearby schedules: certified lower bound at h+delta against eta(1+kappa|delta|), and a direct run of the method
def forms(F, h, J): o, z = arb(1), arb(0); return [F.row(i, j, h, o, z) for i, j in J]
def near(t, F, h, eta, L, pts, size):
    N, n = F.N, F.n; o, z = arb(1), arb(0); J = sorted(L); I = [(i, j) for i in range(n) for j in range(-1, n) if i != j and (i, j) not in L]
    U = np.array([[float(v) for v in r] for r in F.grad(L, z)])/float(eta); Us = [U@p for p in pts]; T = min(max(abs(u)) for u in Us)
    d = np.array([random.gauss(0, 1) for _ in range(N)]); d *= size/abs(d).sum(); q = max(range(len(pts)), key=lambda q: Us[q]@d); h2 = [a+arb(float(b)) for a, b in zip(h, d)]
    A = forms(F, h2, J)+[[z]*F.sv+[o]+[z]*N]; Af = np.array([[float(v) for v in r] for r in A]); piv = F1.sl.qr(Af, pivoting=True, mode="r")[1][:len(A)]; ps = set(piv.tolist()); x = [arb(float(v)) for v in pts[q]]
    rhs = [(o if r == len(A)-1 else z)-sum((A[r][c]*x[c] for c in range(F.d) if c not in ps), z) for r in range(len(A))]; Y = arb_mat([[A[r][c] for c in piv] for r in range(len(A))]).solve(arb_mat([[v] for v in rhs]))
    for r, c in enumerate(piv): x[c] = Y[r, 0]
    assert all(sum((a*b for a, b in zip(r, x)), z) > 0 for r in forms(F, h2, I)) and F1.psd([[x[F.p(i, j)] for j in range(n)] for i in range(n)], n)
    kap = T/N/2; val = x[F.p(N, N)]/2; assert val > eta*(1+arb(kap*size)); return x, h2, val
def direct(F, x, h2, val):                              # rebuild gradients, points and minimizer; test all interpolation inequalities, x_* included
    n = F.n; P = np.array([[float(x[F.p(i, j)]) for j in range(n)] for i in range(n)]); f = np.array([float(v) for v in x[F.sv:]]); g = np.linalg.cholesky(P); X = [np.zeros(n)]
    for m in range(F.N): X.append(X[-1]-float(h2[m])*g[m])
    X.append(X[-1]-g[-1]); g = np.vstack([g, np.zeros(n)]); f = np.append(f, 0.); m = min(f[i]-f[j]-g[j]@(X[i]-X[j])-((g[i]-g[j])**2).sum()/2 for i in range(n+1) for j in range(n+1) if i != j); assert m > -1e-12 and abs(f[0]-1) < 1e-12 and abs((g[n-1]**2).sum()/2/f[0]-float(val)) < 1e-12
c = 0
for n in (1, 2, 3, 4, 5, 6, 8, 11, 13):
    for t in F1.trees(n)[:2]:
        ok, msg, (h, eta, L, F, pts) = F1.run(t); assert ok
        for size in (1e-6, 1e-7):
            for _ in range(4): direct(F, *near(t, F, h, eta, L, pts, size)); c += 1
print(f"nearby schedules: at {c} random schedules a function with a larger worst case than at the best schedule, by the claimed linear amount, was built and checked")
print("stress: all checks passed")
