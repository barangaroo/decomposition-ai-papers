"""Independent existence proof (Krawczyk / interval-Newton) of exact REAL rank-R decompositions
for every channel whose registry certificate is KRAWCZYK_220BIT.  Written from scratch:
 * target = the project's integer tensor T_int (shown diagonally equivalent to e3nn w3j in v2);
 * start  = shipped float U,V,W (e3nn basis) mapped to the T_int basis by my own log-fit scaling;
 * my own parameterisation (GEN, or SYM2/SYM3 when the shipped factors are parallel) -- NOT the
   project's V4/Z2 orbit ansatz; refine by Newton with EXACT integer residuals (scale 2^P);
 * Krawczyk test on a square subsystem (pivoted QR picks active columns, others frozen at exact
   dyadic values).  F(x0) and J(x0) are exact integers; the preconditioner Y is a float inverse; all
   float steps are bounded with standard gamma_N error bounds and a 2x safety factor.
Real rank <= R follows if the test passes (real diagonal rescaling preserves real rank)."""
import os as _os
_DATA = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data")
import json, sys, math
import numpy as np, torch, scipy.linalg as sla
from e3nn import o3
SO = _os.path.join(_DATA, "discovery")
P = 220; S = 1 << P
u = 2.0 ** -53

def load_T(l1, l2, l3):
    import os
    for d in (f"{SO}/colab_fp64/tensors", f"{SO}/tensors"):
        p = f"{d}/cg_{l1}_{l2}_{l3}.json"
        if os.path.exists(p):
            dd = json.load(open(p)); ent = dd["entries"] if isinstance(dd["entries"], list) else json.loads(dd["entries"])
            dims = dd["dims"] if isinstance(dd["dims"], list) else json.loads(dd["dims"])
            T = np.zeros(dims, dtype=object); T[...] = 0
            for i, j, k, v in ent: T[i, j, k] = int(v)
            return T
    raise FileNotFoundError

def scalings(Tf, W):
    n0, n1, n2 = W.shape; idx = np.argwhere(np.abs(Tf) > 0)
    A = np.zeros((len(idx), n0 + n1 + n2)); b = np.zeros(len(idx))
    for r, (i, j, k) in enumerate(idx):
        A[r, [i, n0 + j, n0 + n1 + k]] = 1; b[r] = np.log(abs(Tf[i, j, k])) - np.log(abs(W[i, j, k]))
    x = np.linalg.lstsq(A, b, rcond=None)[0]
    # signs by propagation
    nv = n0 + n1 + n2; sgn = [None] * nv
    eqs = [((i, n0 + j, n0 + n1 + k), np.sign(Tf[i, j, k]) * np.sign(W[i, j, k])) for i, j, k in idx]
    changed = True
    while changed:
        changed = False
        for vs, s in eqs:
            unk = [v for v in vs if sgn[v] is None]
            if len(unk) == 3: continue
            if len(unk) == 0: continue
            if len(unk) == 1:
                pr = s
                for v in vs:
                    if v != unk[0]: pr *= sgn[v]
                sgn[unk[0]] = pr; changed = True
        if not changed and any(s is None for s in sgn):
            sgn[sgn.index(None)] = 1; changed = True
    sc = np.exp(x) * np.array(sgn, dtype=float)
    a, b_, c = sc[:n0], sc[n0:n0 + n1], sc[n0 + n1:]
    rec = np.einsum("i,j,k,ijk->ijk", a, b_, c, W)
    assert np.max(np.abs(rec - Tf)) < 1e-9 * max(1, np.max(np.abs(Tf))), "scaling fit failed"
    return a, b_, c

def par(X, Y):  # rows parallel?
    if X.shape != Y.shape: return False
    for x, y in zip(X, Y):
        nx, ny = np.linalg.norm(x), np.linalg.norm(y)
        if abs(abs(x @ y) - nx * ny) > 1e-9 * nx * ny: return False
    return True

def run(key, k):
    l1, l2, l3, R = k["l1"], k["l2"], k["l3"], k["rank"]
    T = load_T(l1, l2, l3); Tf = T.astype(float); d = T.shape
    W = o3.wigner_3j(l1, l2, l3, dtype=torch.float64).numpy()
    a, b, c = scalings(Tf, W)
    U = np.array(k["U"]) * a; V = np.array(k["V"]) * b; Wt = np.array(k["W"]) * c
    assert np.max(np.abs(np.einsum("ri,rj,rk->ijk", U, V, Wt) - Tf)) < 1e-9 * np.max(np.abs(Tf))
    # choose my own parameterisation
    mode = "GEN"
    sym = lambda p, q: d[p] == d[q] and all(T[i, j, kk] == T[tuple(np.array([i, j, kk])[perm])] for i in range(d[0]) for j in range(d[1]) for kk in range(d[2]) for perm in [{(0,1):[1,0,2],(1,2):[0,2,1],(0,2):[2,1,0]}[(p,q)]])
    F3 = [U, V, Wt]
    if d[0] == d[1] == d[2] and par(U, V) and par(V, Wt) and sym(0, 1) and sym(1, 2): mode = ("SYM3",)
    else:
        for p, q in ((0, 1), (1, 2), (0, 2)):
            if par(F3[p], F3[q]) and sym(p, q): mode = ("SYM2", p, q); break
    # build parameter vector x and monomial structure: eqs list of (index triple) ; each rank-1 term -> var index triple
    if mode == "GEN":
        nvr = d[0] + d[1] + d[2]
        x = np.concatenate([np.concatenate([U[r], V[r], Wt[r]]) for r in range(R)])
        eqs = [(i, j, kk) for i in range(d[0]) for j in range(d[1]) for kk in range(d[2])]
        vidx = lambda r, i, j, kk: (r * nvr + i, r * nvr + d[0] + j, r * nvr + d[0] + d[1] + kk)
    elif mode[0] == "SYM3":
        nvr = d[0]; xs = []
        for r in range(R):
            n = np.linalg.norm(U[r]); e = U[r] / n
            lam = (e @ U[r]) * (e @ V[r]) * (e @ Wt[r]); xs.append(np.cbrt(lam) * e)
        x = np.concatenate(xs)
        eqs = [(i, j, kk) for i in range(d[0]) for j in range(i, d[0]) for kk in range(j, d[0])]
        vidx = lambda r, i, j, kk: (r * nvr + i, r * nvr + j, r * nvr + kk)
    else:
        _, p, q = mode; f = 3 - p - q; dp, df = d[p], d[f]; nvr = dp + df; xs = []
        for r in range(R):
            e = F3[p][r] / np.linalg.norm(F3[p][r]); lam = (e @ F3[p][r]) * (e @ F3[q][r])
            s = math.sqrt(abs(lam)); xs.append(np.concatenate([s * e, np.sign(lam) * F3[f][r]]))
        x = np.concatenate(xs)
        def vidx(r, *ijk):
            out = [None] * 3
            for m in range(3): out[m] = r * nvr + (ijk[m] if m in (p, q) else dp + ijk[m])
            return tuple(out)
        eqs = []
        for ijk in np.ndindex(*d):
            if ijk[p] <= ijk[q]: eqs.append(tuple(int(t) for t in ijk))
    nv = len(x); ne = len(eqs)
    mons = [[vidx(r, *e) for r in range(R)] for e in eqs]
    tgt = [int(T[e]) for e in eqs]
    def F_exact(xi):
        return [sum(xi[p_] * xi[q_] * xi[s_] for p_, q_, s_ in ms) - t * S ** 3 for ms, t in zip(mons, tgt)]
    def J_float(xf):
        J = np.zeros((ne, nv))
        for e, ms in enumerate(mons):
            for p_, q_, s_ in ms:
                J[e, p_] += xf[q_] * xf[s_]; J[e, q_] += xf[p_] * xf[s_]; J[e, s_] += xf[p_] * xf[q_]
        return J
    xi = [int(round(v * S)) for v in x]
    for it in range(12):
        Fx = F_exact(xi); nf = max(abs(v) for v in Fx) / S ** 3
        if nf < 2.0 ** -(P - 20): break
        xf = np.array([v / S for v in xi]); J = J_float(xf)
        Ff = np.array([v / S ** 3 for v in Fx])
        dx = np.linalg.lstsq(J, -Ff, rcond=None)[0]
        xi = [v + int(round(dv * S)) for v, dv in zip(xi, dx)]
    Fx = F_exact(xi); nF0 = max(abs(v) for v in Fx) / S ** 3
    xf = np.array([v / S for v in xi]); J = J_float(xf)
    if ne > nv: return dict(key=key, mode=mode, ok=False, why=f"overdetermined {ne}>{nv}")
    _, _, piv = sla.qr(J, pivoting=True, mode="economic")
    act = sorted(piv[:ne])
    # exact J0 on active columns (ints at scale 2^(2P)) -> float
    J0 = np.zeros((ne, ne)); colpos = {c: t for t, c in enumerate(act)}
    J0i = {}
    for e, ms in enumerate(mons):
        for p_, q_, s_ in ms:
            for v, w1, w2 in ((p_, q_, s_), (q_, p_, s_), (s_, p_, q_)):
                if v in colpos: J0i[(e, colpos[v])] = J0i.get((e, colpos[v]), 0) + xi[w1] * xi[w2]
    for (e, cc), v in J0i.items(): J0[e, cc] = v / S ** 2
    Y = np.linalg.inv(J0)
    N = ne; gam = N * u / (1 - N * u)
    absY = np.abs(Y); absJ = np.abs(J0)
    E = np.abs(np.eye(N) - Y @ J0) + (gam + u) * (absY @ absJ)
    eps0 = 2 * np.max(E.sum(axis=1))
    nY = 2 * np.max(absY.sum(axis=1))
    delta = nY * nF0 * 2
    M = 2 * np.max(np.abs(xf)) + 1e-30
    r = 1e-40
    Lr = 3 * R * (2 * M * r + r * r)
    kappa = eps0 + nY * Lr
    ok = (kappa < 0.5) and (delta + kappa * r < r)
    cond = np.linalg.cond(J0)
    return dict(key=key, mode=mode, R=R, neq=ne, nvar=nv, F0=nF0, nY=nY, eps0=eps0, delta=delta, kappa=kappa, r=r, cond=cond, ok=ok)

K = json.load(open(f"{SO}/colab_fp64/certified_kernels_expanded.json"))["kernels"]
only = sys.argv[1:]
allok = True
for key, k in K.items():
    if "KRAWCZYK" not in k["cert_kind"]: continue
    if only and key not in only: continue
    res = run(key, k); allok &= res["ok"]
    print(json.dumps({kk: (f"{vv:.3e}" if isinstance(vv, float) else (str(vv) if not isinstance(vv, (int, bool, str)) else vv)) for kk, vv in res.items()}), flush=True)
print("ALL KRAWCZYK RE-PROOFS PASS" if allok else "SOME FAILED")
