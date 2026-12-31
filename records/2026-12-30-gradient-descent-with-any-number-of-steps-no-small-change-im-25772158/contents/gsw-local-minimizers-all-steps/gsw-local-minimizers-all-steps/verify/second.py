"""Second program: Theorem 1 checked from the definitions for single N, in ball arithmetic.  It builds the full matrix P for the best schedule h_N,
takes steps, rate and multipliers from the joins of Section 2 (function gchain, which does not know how P was built), and tests that P is admissible:
s = 0 on J, u = 0, eta f_0 = P_NN/2, s_ij > 0 outside the ranges, not negative inside, s_i* > 0, P positive definite.
  second.py            N = 1..60, 64, 65, 90, 127, 128, 200, 300
  second.py FROM TO [--mutate CHI|LAM]"""
import sys
from flint import arb, ctx
if not __debug__: sys.exit("refusing to run with -O: the checks need assertions")
ctx.prec = 400; MUT = sys.argv[sys.argv.index("--mutate")+1] if "--mutate" in sys.argv else ""
half = arb(1)/2; CHI = arb("0.95") if MUT == "CHI" else half; E = ()
# ---- schedules and multipliers from the definitions
def add(L, i, j, v): L[i, j] = L.get((i, j), arb(0))+v
def sblock(t):                                       # steps, s-rate, multipliers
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
def psd(P, n):                                        # interval LDL^T: all pivots positive
    P = [r[:] for r in P]
    for k in range(n):
        if not P[k][k] > 0: return False
        for i in range(k+1, n):
            c = P[i][k]/P[k][k]
            for j in range(k+1, n): P[i][j] = P[i][j]-c*P[k][j]
    return True
# ---- best values: even splitting (Proposition 3) and dynamic programming over the last block
def J(x, y): return (x+y+(x*x+6*x*y+y*y).sqrt())/2
def G(B, A): return B+2*A+(-B+(B*B+8*A*B).sqrt())/2
_A = {1: arb(1)}
def A(L):
    if L not in _A: _A[L] = J(A(L//2), A(L-L//2))
    return _A[L]
def z(L): return A(L//2)*A(L-L//2)/A(L)
def best(N):
    B = [arb(1)]; pre = [None]
    for n in range(1, N+1):
        v = [(G(B[n-L], A(L)), L) for L in range(1, n+1)]; m = max(v, key=lambda x: float(x[0].mid())); assert all(x < m[0] for x, L in v if L != m[1]), n; B.append(m[0]); pre.append(m[1])
    return pre
# ---- the matrices
def dot(u, v): return sum((x*y for x, y in zip(u, v)), arb(0))
def glue(P, R, xi, f, c):                             # f = B/nu
    n = len(P); ga = [P[i][n-1] for i in range(n)]; X = [[-f*(ga[i]*xi[j]+c*(1-ga[i])*(1-xi[j])) for j in range(len(R))] for i in range(n)]
    return [[f*f*P[i][j] for j in range(n)]+X[i] for i in range(n)]+[[X[i][j] for i in range(n)]+R[j] for j in range(len(R))]
def mix(l, T): return [[l+(1-l)*v for v in r] for r in T]
def tree(L): return E if L == 1 else ("s", tree(L//2), tree(L-L//2))
def steps(L):
    if L == 1: return []
    p, r = L//2, L-L//2; return steps(p)+[1+z(L)]+steps(r)
TT = {}
def T(L):
    if L not in TT:
        p, r = L//2, L-L//2; zz = z(L); P = block(p, zz); R = block(r, zz); h = steps(r)+[arb(1)]; TT[L] = glue(P, R, [dot(q, h)/A(r) for q in R], A(r)/zz, CHI)
    return TT[L]
def block(L, y):
    if L == 1: return [[arb(1)]]
    return mix((1/z(L)-1/y)/(1/z(L)+1/A(L)), T(L))
def run(N, pre):
    c = []; n = N
    while n: c.append(pre[n]); n -= pre[n]
    c = c[::-1]; t = E; B = arb(1); ys = []; Bs = [B]; P = [[arb(1)]]
    for L in c: y = (-B+(B*B+8*A(L)*B).sqrt())/4; ys.append(y); B = B+2*A(L)+2*y; Bs.append(B); t = ("g", t, tree(L))
    for j, L in enumerate(c):
        y = ys[j]; R = block(L, y); h = steps(L)+[arb(1)]; v = 2/ys[j+1] if j+1 < len(c) else arb(0); l = (2/y-v)/(2/y+2/Bs[j+1])
        if MUT == "LAM": l = l*arb("1.01")
        P = mix(l, glue(P, R, [dot(q, h)/A(L) for q in R], A(L)/y, arb(0)))
    return c, test(t, P, N)
def test(t, P, N):
    h, eta, L = gchain(t); assert len(h) == N; PX = [[arb(0)]*(N+1) for _ in range(N+1)]
    for j in range(N+1):
        for i in range(N-1, -1, -1): PX[j][i] = PX[j][i+1]+h[i]*P[j][i]
    m = [PX[i][i]+P[i][N]-P[i][i] for i in range(N+1)]; f = [m[i]+P[i][i]/2 for i in range(N+1)]
    sl = lambda i, j: f[i]-f[j]-PX[j][i]+PX[j][j]-(P[i][i]-2*P[i][j]+P[j][j])/2; rg = {}; zero = lambda v: v.contains(0) and v.rad() < arb("1e-50")
    def walk(t, o):
        if t == E: return 1
        a = walk(t[1], o); b = walk(t[2], o+a); rg[o+a-1] = (o, o+a+b-1); return a+b
    walk(t, 0); rg[N] = (0, N); act = set(L); r = dict(zero=True, outside=True, inside=True, m=all(m[i] > 0 for i in range(N)))
    for i in range(N+1):
        for j in range(N+1):
            if i == j: continue
            v = sl(i, j); ins = rg[i][0] <= j <= rg[i][1]
            if (i, j) in act: r["zero"] &= bool(zero(v)) and ins
            elif ins: r["inside"] &= bool(zero(v))
            else: r["outside"] &= bool(v > 0)
    u = [arb(0)]*N
    for (i, j), l in L.items():
        if j >= 0:
            for k in range(min(i, j), max(i, j)): u[k] += (-1 if i < j else 1)*l*P[j][k]
    r["u"] = all(zero(v) for v in u); r["f0"] = bool(zero(eta*f[0]-P[N][N]/2) and zero(P[N][N]-1)); r["pd"] = bool(psd(P, N+1)); return r
if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if x.isdigit()]; Ns = list(range(int(a[0]), int(a[1])+1)) if a else list(range(1, 61))+[64, 65, 90, 127, 128, 200, 300]
    pre = best(max(Ns)); bad = []
    for N in Ns:
        c, r = run(N, pre)
        if not all(r.values()): bad.append((N, c, [k for k in r if not r[k]]))
    if bad or MUT: print("failures", len(bad), bad[:3]); sys.exit(1)
    print("N =", *Ns); print("SECOND PROGRAM: the matrix is admissible for all", len(Ns), "values of N")
