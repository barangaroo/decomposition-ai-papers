"""Acceptance tests of the first verifier: Gram boxes (Lemma 7, integers) and cones (Lemma 8, number field)."""
import json, os, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction, Fraction as Fr
from number_field import verify_gram_bundle
HERE = os.path.dirname(os.path.abspath(__file__)); CERT = os.path.join(HERE, "..", "certificates")
def pairs_of(N): return [(i, j) for i in range(N+2) for j in range(N+2) if i != j]

QS = {4: Fraction(155851, 5000000), 5: Fraction(2407109, 10**8)}
SC = 1024                                           # box corners are integers over SC

def pd_int(M):
    """Positive definiteness of a symmetric integer matrix: all leading principal minors > 0 (Bareiss)."""
    M = [list(map(int, r)) for r in M]; n = len(M); prev = 1
    for k in range(n):
        if M[k][k] <= 0: return False
        for i in range(k+1, n):
            for j in range(k+1, n): M[i][j] = (M[i][j]*M[k][k] - M[i][k]*M[k][j])//prev
        prev = M[k][k]
    return True

def exact_check(N, lo, hi, q, piv, vden, v, den, Q, f, G):
    """lo, hi integers over SC; U = identity rows except row piv = -v/vden; Q, f, G integers over den. All integer arithmetic."""
    n = N+2
    if not (len(lo) == len(hi) == N and len(v) == len(f) == len(G) == len(Q) == n-1 and all(len(r) == N for r in G) and all(len(r) == n-1 for r in Q)): return False
    if any(type(a) is not int for r in (lo, hi, v, f, [piv, vden, den], *Q, *G) for a in r): return False                 # no floats, no missing entries
    if not (vden > 0 and den > 0 and all(0 <= a < b for a, b in zip(lo, hi)) and 1 <= piv <= N+1 and Q[0][0] == den): return False
    if any(Q[a][b] != Q[b][a] for a in range(n-1) for b in range(n-1)) or not pd_int(Q): return False
    keep = [a for a in range(n) if a != piv]
    U = [[0]*(n-1) for _ in range(n)]
    for c, a in enumerate(keep): U[a][c] = vden; U[piv][c] = -v[c]
    UQ = [[sum(U[a][k]*Q[k][c] for k in range(n-1) if U[a][k]) for c in range(n-1)] for a in range(n)]
    P = [[sum(UQ[a][k]*U[b][k] for k in range(n-1) if U[b][k]) for b in range(n)] for a in range(n)]     # over vden^2 den
    s1 = 2*SC                                       # centre c = (lo+hi)/s1, half-width w = (hi-lo)/s1
    c = [a+b for a, b in zip(lo, hi)]; w = [b-a for a, b in zip(lo, hi)]
    F = [0]+list(f); GG = [[0]*N]+[list(r) for r in G]; v2 = vden*vden
    # objective: f_{N+1} - sum |G| w >= q
    if (F[N+1]*s1 - sum(abs(GG[N+1][m])*w[m] for m in range(N)))*q.denominator < q.numerator*den*s1: return False
    X = [[0]*n]+[[s1]+[-c[m] if m < k else 0 for m in range(N)]+[0] for k in range(N+1)]                  # over s1
    PX = [[sum(P[a][b]*X[i][b] for b in range(n) if X[i][b]) for i in range(n)] for a in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j: continue
            gg = (P[i][i] if i else 0)+(P[j][j] if j else 0)-(2*P[i][j] if i and j else 0)
            sl = 2*(F[i]-F[j])*v2*s1 - gg*s1        # everything over 2 * s1 * vden^2 * den
            if j: sl -= 2*(PX[j][i]-PX[j][j])
            for m in range(N):
                dx = (-1 if i >= m+2 else 0)-(-1 if j >= m+2 else 0)
                sl -= 2*w[m]*abs((GG[i][m]-GG[j][m])*v2 - (dx*P[j][m+1] if j else 0))
            if sl < 0: return False
    return True

class Exact:
    def __init__(s, key):
        with open(os.path.join(CERT, "obsf_exact_gram_certificates.json")) as f:
            N, nf, h, C, act, lam, w, *_ = verify_gram_bundle(json.load(f))[key]
        assert w[N+1] == nf.rat(-1)
        s.N, s.nf, s.h, s.C, s.w, s.act = N, nf, h, C, w[:N+1], [tuple(p) for p in act]
        s.z, s.o = nf.zero(), nf.one(); s.PR = pairs_of(N)
        s.X = [[s.z]*(N+2)]+[[s.o]+[-h[m] if m < k else s.z for m in range(N)]+[s.z] for k in range(N+1)]
        s.qp = [(r, c) for r in range(N+1) for c in range(r, N+1) if c]      # entries of Q except (0,0)
        s.face()
    def lift(s, Q):
        """P = U Q U^T with U = identity stacked on the row w."""
        n = s.N+1; row = [sum((s.w[a]*Q[a][b] for a in range(n)), s.z) for b in range(n)]
        cor = sum((row[b]*s.w[b] for b in range(n)), s.z)
        return [list(Q[a])+[row[a]] for a in range(n)]+[row+[cor]]
    def A(s, P):
        """<M_ij(h*), P> for all pairs: <g_j, x_i - x_j> + |g_i - g_j|^2 / 2."""
        n = s.N+2; PX = [[sum((P[a][b]*s.X[i][b] for b in range(n) if not s.X[i][b].is_zero()), s.z) for i in range(n)] for a in range(n)]
        g = lambda a, b: P[a][b] if a and b else s.z
        return {(i, j): (PX[j][i]-PX[j][j] if j else s.z)+(g(i, i)+g(j, j)-g(i, j)*2)*Fr(1, 2) for i, j in s.PR}
    def D(s, P, i, j, m):
        """<dM_ij/dh_m, P>."""
        dx = (-1 if i >= m+2 else 0)-(-1 if j >= m+2 else 0)
        return P[j][m+1]*dx if j and dx else s.z
    def Q(s, vals, corner):
        n = s.N+1; Q = [[s.z]*n for _ in range(n)]; Q[0][0] = corner
        for (r, c), v in zip(s.qp, vals): Q[r][c] = Q[c][r] = v
        return Q
    def slack0(s, x, hom):
        N = s.N; f = [s.z]+list(x[:N])+[s.z if hom else s.C]
        A = s.A(s.lift(s.Q(x[N:], s.z if hom else s.o))); return {(i, j): f[i]-f[j]-A[i, j] for i, j in s.PR}
    def face(s):
        """Affine parametrisation x = part + sum beta_k basis_k of {(f, Q): c_ij = 0 on the active pairs}."""
        nv = s.N+len(s.qp); e = lambda k: [s.o if a == k else s.z for a in range(nv)]
        c0 = s.slack0([s.z]*nv, False); col = [s.slack0(e(k), True) for k in range(nv)]
        M = [[col[k][p] for k in range(nv)]+[-c0[p]] for p in s.act]; piv = []; r = 0
        for k in range(nv):
            q = next((a for a in range(r, len(M)) if not M[a][k].is_zero()), None)
            if q is None: continue
            M[r], M[q] = M[q], M[r]; iv = M[r][k].inv(); M[r] = [x*iv for x in M[r]]
            for a in range(len(M)):
                if a != r and not M[a][k].is_zero(): g = M[a][k]; M[a] = [x-g*y for x, y in zip(M[a], M[r])]
            piv.append(k); r += 1
        assert all(M[a][nv].is_zero() for a in range(r, len(M)))
        s.free = [k for k in range(nv) if k not in piv]; assert all(k >= s.N for k in s.free), s.free
        s.part = [s.z]*nv
        for a, k in enumerate(piv): s.part[k] = M[a][nv]
        s.basis = []
        for k in s.free:
            v = e(k)
            for a, q in enumerate(piv): v[q] = -M[a][k]
            s.basis.append(v)
        cp = s.slack0(s.part, False); cb = [s.slack0(v, True) for v in s.basis]
        s.tight = {p for p in s.PR if cp[p].is_zero() and all(c[p].is_zero() for c in cb)}
    def pd(s, M):
        """LDL^T over the number field: all pivots positive."""
        M = [list(r) for r in M]; n = len(M)
        for k in range(n):
            if M[k][k].sign() <= 0: return False
            iv = M[k][k].inv()
            for i in range(k+1, n):
                if M[i][k].is_zero(): continue
                g = M[i][k]*iv
                for j in range(k+1, n): M[i][j] = M[i][j]-g*M[k][j]
        return True
    def cone_check(s, r, u, al, rho, beta, Q1, f1, phi, G):
        """Hypotheses of Lemma 8 for the cone h* + tau rho (u + eta), eta_r = 0, |eta| <= al. All data rational."""
        N, nf = s.N, s.nf; R = nf.rat; o = [m for m in range(N) if m != r]
        if not (abs(u[r]) == 1 and all(abs(u[m])+al <= 1 for m in o)): return "cube"
        x = list(s.part)
        for b, v in zip(beta, s.basis): x = [a+c*b for a, c in zip(x, v)]
        Q0 = s.Q(x[N:], s.o); Q1 = s.Q([R(a) for a in Q1], s.o)
        f0 = [s.z]+x[:N]+[s.C]; f1 = [Fr(0)]+f1; phi = [Fr(0)]+phi; G = [[Fr(0)]*(N-1)]+G
        g5 = al*sum(abs(a) for a in G[N+1])
        if (R(f1[N+1]-g5)-s.C).sign() <= 0 or (R(f1[N+1]+phi[N+1]-g5)-s.C).sign() <= 0: return "value"
        if not s.pd(Q0) or not s.pd(Q1): return "psd"
        P0, P1 = s.lift(Q0), s.lift(Q1); A0, A1 = s.A(P0), s.A(P1)
        for i, j in s.PR:
            c = f0[i]-f0[j]-A0[i, j]
            if c.sign() < 0: return "c"
            d0 = [s.D(P0, i, j, m) for m in range(N)]; d1 = [s.D(P1, i, j, m) for m in range(N)]
            b1 = c+R(f1[i]-f1[j]+phi[i]-phi[j])-A1[i, j]; b2 = R(f1[i]-f1[j])-A1[i, j]
            for m in range(N): b1 = b1-d0[m]*(rho*u[m]); b2 = b2-d1[m]*(rho*u[m])
            for k, m in enumerate(o):
                g = R(G[i][k]-G[j][k]); b1 = b1-(g-d0[m]*rho).abs_val()*al; b2 = b2-(g-d1[m]*rho).abs_val()*al
            if b1.sign() < 0 or b2.sign() < 0: return "b"
        return None

def check_json(ex, r, u, al, rho, c):
    F = lambda v: [Fr(a, c["den"]) for a in v]
    return ex.cone_check(r, u, al, rho, F(c["beta"]), F(c["Q1"]), F(c["f1"]), F(c["phi"]), [F(g) for g in c["G"]])
