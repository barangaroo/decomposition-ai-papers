"""First verifier for Theorem 1: 2N points per schedule (Proposition 4), found by a semidefinite solver at run time and checked in ball arithmetic.
   first.py            all best schedules with 1..25 steps
   first.py N0 N1      lengths N0..N1"""
import os, re, sys, numpy as np, scipy.linalg as sl
from flint import arb, arb_mat, ctx
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
ctx.dps = 80
# ---- best values and numbers of best trees; ties within 1e-11 relative are all kept
def C(A, B): return (A+B+(A*A+6*A*B+B*B)**.5)/2
def G(B, A): return 2*A+(B+(B*B+8*A*B)**.5)/2
def table(n):
    S = [(1., 1)]; H = [(1., 1)]
    def top(L): m = max(v for v, _ in L); return m, sum(c for v, c in L if v > m*(1-1e-11))
    for k in range(1, n+1):
        S.append(top([(C(S[i][0], S[k-1-i][0]), S[i][1]*S[k-1-i][1]) for i in range(k)])); H.append(top([(G(H[i][0], S[k-1-i][0]), H[i][1]*S[k-1-i][1]) for i in range(k)]))
    return S, H
# ---- schedules, with the multipliers of Lemma 3
def trees(n):
    S, H = table(n); s, g = {0: [()]}, {0: [()]}; ok = lambda v, m: v > m*(1-1e-11)
    def st(k):
        if k not in s: s[k] = [("s", a, b) for i in range(k) if ok(C(S[i][0], S[k-1-i][0]), S[k][0]) for a in st(i) for b in st(k-1-i)]
        return s[k]
    def gt(k):
        if k not in g: g[k] = [("g", b, a) for i in range(k) if ok(G(H[i][0], S[k-1-i][0]), H[k][0]) for b in gt(i) for a in st(k-1-i)]
        return g[k]
    r = gt(n); assert len(r) == H[n][1]; return r
def add(L, i, j, v): L[i, j] = L.get((i, j), arb(0))+v
def sblock(t):                                       # steps, alpha, multipliers of the s-certificate
    if t == (): return [], arb(1), {}
    a, al, La = sblock(t[1]); b, be, Lb = sblock(t[2]); r = (al*al+6*al*be+be*be).sqrt(); mu = 1+(r-al-be)/(2*al*be); eta = 2*al*be/(al+be+r)
    sg = (be+al*be*(mu-1))/(al-al*be*(mu-1)); na = len(a)+1; n = na+len(b)+1; L = dict(La)
    for (i, j), v in Lb.items(): add(L, na+i, na+j, (1+2*sg)*v)
    for i, x in enumerate(b): add(L, na-1, na+i, sg*x); add(L, n-1, na+i, sg*x)
    add(L, na-1, n-1, sg); add(L, n-1, na-1, sg*(mu-1)); return a+[mu]+b, eta, L
def gchain(t):
    if t == (): return [], arb(1), {}
    b, be, Lb = gchain(t[1]); a, al, La = sblock(t[2]); r = (al*al+8*al*be).sqrt(); mu = 1+(r-al)/(4*al*be); eta = 2*al*be/(al+4*be+r)
    nb = len(b)+1; n = nb+len(a)+1; L = {k: v*eta/be for k, v in Lb.items()}
    for (i, j), v in La.items(): add(L, nb+i, nb+j, al*al*v)
    for i, x in enumerate(a): add(L, nb-1, nb+i, al*al/2*x); add(L, n-1, nb+i, al*al/2*x)
    add(L, nb-1, n-1, al*al/2); add(L, n-1, nb-1, al/2-eta); return b+[mu]+a, eta, L
def word(t): return "[]" if t == () else f"({word(t[1])}{t[0]}{word(t[2])})"
# ---- the linear forms; unknowns: P_ij (i<=j) then f_0..f_N
class Form:
    def __init__(s, N): s.N, s.n = N, N+1; s.ix = {}; [s.ix.setdefault((i, j), len(s.ix)) for j in range(s.n) for i in range(j+1)]; s.sv = len(s.ix); s.d = s.sv+s.n
    def p(s, i, j): return s.ix[min(i, j), max(i, j)]
    def row(s, i, j, h, one, zero):                  # s_ij = f_i - f_j - <g_j, x_i - x_j> - |g_i - g_j|^2/2  (j = -1: f_i - |g_i|^2/2)
        r = [zero]*s.d; r[s.sv+i] = one; half = one/2
        if j < 0: r[s.p(i, i)] = -half; return r
        r[s.sv+j] = -one
        for k in range(min(i, j), max(i, j)): r[s.p(k, j)] = r[s.p(k, j)]+(-h[k] if i < j else h[k])    # x_i - x_j = sum h_k g_k for i < j
        r[s.p(i, i)] = r[s.p(i, i)]-half; r[s.p(j, j)] = r[s.p(j, j)]-half; r[s.p(i, j)] = r[s.p(i, j)]+one; return r
    def grad(s, L, zero):                            # u_m = sum_p lambda_p d s_p / d h_m
        U = [[zero]*s.d for _ in range(s.N)]
        for (i, j), v in L.items():
            if j < 0: continue
            for m in range(min(i, j), max(i, j)): U[m][s.p(m, j)] = U[m][s.p(m, j)]+(-v if i < j else v)
        return U
def search(F, h, L, D, div):
    import clarabel; from scipy import sparse as sp
    N, n, sv, d = F.N, F.n, F.sv, F.d; J = sorted(L); I = [(i, j) for i in range(n) for j in range(-1, n) if i != j and (i, j) not in L]
    A = np.array([F.row(i, j, h, 1., 0.) for i, j in J]+[[0.]*sv+[1.]+[0.]*N]); M = np.array([F.row(i, j, h, 1., 0.) for i, j in I]); U = np.array(F.grad({k: float(v) for k, v in L.items()}, 0.))/D
    order = [(i, j) for j in range(n) for i in range(j+1)]; K = np.zeros((sv, d))
    for k, (i, j) in enumerate(order): K[k, F.p(i, j)] = 1. if i == j else 2**.5
    I0 = np.zeros(sv); I0[[k for k, (i, j) in enumerate(order) if i == j]] = 1.
    b = np.zeros(len(A)); b[-1] = 1; Z = sl.null_space(A); z0 = np.linalg.lstsq(A, b, rcond=None)[0]; r = Z.shape[1]                   # z = z0 + Z y
    st = clarabel.DefaultSettings(); st.verbose = False; st.tol_gap_abs = st.tol_gap_rel = st.tol_feas = 1e-9; st.max_threads = 1
    def solve(q, G, g, cones):
        s = clarabel.DefaultSolver(sp.csc_matrix((len(q), len(q))), q, sp.csc_matrix(G), g, cones, st).solve(); return np.array(s.x), str(s.status)
    G0 = np.vstack([-M@Z, -K@Z]); g0 = np.concatenate([M@z0, K@z0]); w = np.concatenate([np.ones(len(M)), I0]); co = [clarabel.NonnegativeConeT(len(M)), clarabel.PSDTriangleConeT(n)]
    x, s0 = solve(np.append(np.zeros(r), -1.), np.column_stack([G0, w]), g0, co); tau = x[-1]; pts = []; ts = []
    if not tau > 1e-9: return None, tau, s0, 0, len(J)
    for m in range(N):
        for sg in (1, -1):                           # u = sg * t * e_m, t max, with margin tau/div
            E = np.column_stack([U@Z, -sg*np.eye(N)[m]]); e = -(U@z0); q = np.append(np.zeros(r), -1.)
            y, s1 = solve(q, np.vstack([E, np.column_stack([G0, np.zeros(len(G0))])]), np.concatenate([e, g0-w*tau/div]), [clarabel.ZeroConeT(N)]+co)
            pts.append(z0+Z@y[:-1]); ts.append(y[-1])
    return pts, tau, s0, min(ts), len(J)
def psd(P, n):                                        # interval LDL^T: all pivots positive
    P = [r[:] for r in P]
    for k in range(n):
        if not P[k][k] > 0: return False
        for i in range(k+1, n):
            c = P[i][k]/P[k][k]
            for j in range(k+1, n): P[i][j] = P[i][j]-c*P[k][j]
    return True
def verify(F, h, eta, L, pts):
    """True only if every condition of Proposition 4 holds in ball arithmetic."""
    N, n, sv, d = F.N, F.n, F.sv, F.d; o, z = arb(1), arb(0); J = sorted(L); I = [(i, j) for i in range(n) for j in range(-1, n) if i != j and (i, j) not in L]
    if not all(v > 0 for v in L.values()) or not all(x > 0 for x in h): return False, "multipliers"
    A = [F.row(i, j, h, o, z) for i, j in J]+[[z]*sv+[o]+[z]*N]; k = len(A)
    if k > d: return False, "too many rows"
    Af = np.array([[float(x) for x in r] for r in A]); piv = sl.qr(Af, pivoting=True, mode="r")[1][:k]; ps = set(piv.tolist()); non = [c for c in range(d) if c not in ps]
    B = arb_mat([[A[r][c] for c in piv] for r in range(k)]); X = [[arb(float(p[c])) for c in range(d)] for p in pts]
    R = arb_mat([[(o if r == k-1 else z)-sum((A[r][c]*x[c] for c in non if not (A[r][c] == 0)), z) for x in X] for r in range(k)])
    try: Y = B.solve(R)                               # succeeds only if B is proved invertible: the active rows are independent
    except ZeroDivisionError: return False, "rows dependent"
    for q, x in enumerate(X):
        for r, c in enumerate(piv): x[c] = Y[r, q]
    M = [F.row(i, j, h, o, z) for i, j in I]; U = F.grad(L, z); V = []
    for x in X:
        dot = lambda r: sum((a*b for a, b in zip(r, x) if not (a == 0)), z)
        if not all(dot(r) > 0 for r in M): return False, "inactive constraint"
        if not psd([[x[F.p(i, j)] for j in range(n)] for i in range(n)], n): return False, "P not positive definite"
        V.append([dot(r)/eta for r in U])
    # V holds 2N vectors near +-t e_m.  With t = min of the main entries and d = max of the others: max_k <v, V_k> >= (t/N - d)|v|_1 > 0
    main = [V[2*m+s][m]*(1 if s == 0 else -1) for m in range(N) for s in (0, 1)]; off = [abs(V[2*m+s][j]) for m in range(N) for s in (0, 1) for j in range(N) if j != m]
    lo = min(float(x.lower()) for x in main); hi = max([float(x.upper()) for x in off]+[0.]); return (lo*(1-1e-12) > N*hi*(1+1e-12) and lo > 0), f"t>={lo:.5f} off<={hi:.1e}"
def run(t):
    h, eta, L = gchain(t); N = len(h); add(L, N, -1, eta); F = Form(N); D = 1/(1+2*sum(h, arb(0))); assert abs(D-eta) < arb(10)**-60
    hf = [float(x) for x in h]
    for div in (200, 3000, 30000):
        pts, tau, s0, tm, na = search(F, hf, L, float(eta), div)
        if pts is None or tm > 0: break
    if pts is None: return False, f"no interior point ({s0}, tau {tau:.1e})", (h, eta, L, F, None)
    if not tm > 0: return False, f"tau {tau:.1e} active {na} t {tm:.5f} | not attempted", (h, eta, L, F, None)
    ok, msg = verify(F, h, eta, L, pts); return ok, f"tau {tau:.1e} margin 1/{div} active {na} t {tm:.5f} | {msg}", (h, eta, L, F, pts)
def job(a):
    N, q = a; t = trees(N)[q]; ok, msg, (h, eta, L, F, pts) = run(t); return N, q, word(t), ok, msg
if __name__ == "__main__":
    from multiprocessing import Pool
    a, b = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (1, 25); T = [(N, q) for N in range(a, b+1) for q in range(len(trees(N)))]; R = {}
    with Pool(int(os.environ.get("WORKERS", "4"))) as P:
        for N, q, w, ok, msg in P.imap_unordered(job, sorted(T, reverse=True)): assert ok, (N, w, msg); R[N, q] = msg
    assert set(R) == set(T)
    for N in range(a, b+1):
        m = [R[N, q] for q in range(len(trees(N)))]; ac = [int(re.search(r"active (\d+)", x)[1]) for x in m]
        print(f"N={N}: {len(m)} best schedules, all pass; active forms {min(ac)}-{max(ac)}; t >= {min(float(re.search(r't>=([0-9.]+)', x)[1]) for x in m):.5f}, d <= {max(float(re.search(r'off<=(.*)', x)[1]) for x in m):.1e}")
    print(f"FIRST VERIFIER: all {len(R)} schedules pass")
