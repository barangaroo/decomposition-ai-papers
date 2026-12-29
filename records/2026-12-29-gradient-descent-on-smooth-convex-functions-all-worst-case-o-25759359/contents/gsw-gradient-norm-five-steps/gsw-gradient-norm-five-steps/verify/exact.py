"""Exact checks for the gradient-norm problem, first program (integers, rationals, number fields). Notation of the paper.

fields.json: per schedule the field Q(theta), h*, D, the active pairs and the multipliers of Lemma 2.
"""
import json, os, sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction as Fr
from number_field import NumberField
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data"); SC = 1024
QS = {2: Fr(1318928, 10**7), 3: Fr(857872, 10**7), 4: Fr(623404, 10**7), 5: Fr(481422, 10**7)}        # rational thresholds slightly above D
KEYS = {2: ["N2"], 3: ["N3"], 4: ["N4_A", "N4_B"], 5: ["N5"]}
def pairs_of(N): return [(i, j) for i in range(N+1) for j in range(N+1) if i != j]+[(i, -1) for i in range(N+1)]
def dcoef(i, j, m): return int(m < j)-int(m < i)                                # x_i - x_j = sum_m dcoef h_m g_m

def pd_int(M):
    """All leading principal minors > 0 (Bareiss, integers)."""
    M = [list(r) for r in M]; n = len(M); prev = 1
    for k in range(n):
        if M[k][k] <= 0: return False
        for i in range(k+1, n):
            for j in range(k+1, n): M[i][j] = (M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev = M[k][k]
    return True

def unpack(n, v, z=0):
    """Symmetric matrix from the list of entries r <= c, row by row."""
    M = [[z]*n for _ in range(n)]; k = 0
    for r in range(n):
        for c in range(r, n): M[r][c] = M[c][r] = v[k]; k += 1
    assert k == len(v); return M

def box_check(N, lo, hi, q, den, P, f, G):
    """Lemma 7 on prod [lo_m, hi_m]/SC. P (upper entries), f = (f_1..f_N), G = N x N, integers over den; f_0 = 1."""
    n = N+1
    if not (len(lo) == len(hi) == len(f) == len(G) == N and len(P) == n*(n+1)//2 and all(len(r) == N for r in G)): return False
    if any(type(a) is not int for r in (lo, hi, P, f, [den], *G) for a in r): return False
    if not (den > 0 and all(0 <= a < b for a, b in zip(lo, hi))): return False
    P = unpack(n, P)
    if not pd_int(P) or P[N][N]*q.denominator < 2*q.numerator*den: return False
    s1 = 2*SC; c = [a+b for a, b in zip(lo, hi)]; w = [b-a for a, b in zip(lo, hi)]; F = [den]+list(f); GG = [[0]*N]+G
    for i, j in pairs_of(N):
        if j < 0: s = (2*F[i]-P[i][i])*s1-2*sum(w[m]*abs(GG[i][m]) for m in range(N))
        else:
            s = (2*(F[i]-F[j])-P[i][i]-P[j][j]+2*P[i][j])*s1
            for m in range(N):
                e = dcoef(i, j, m)*P[j][m]; s -= 2*c[m]*e+2*w[m]*abs(GG[i][m]-GG[j][m]-e)
        if s < 0: return False
    return True

class Exact:
    def __init__(s, key):
        with open(os.path.join(HERE, "fields.json")) as fh: d = json.load(fh)[key]
        R = lambda p: Fr(p[0], p[1]); s.key = key; s.N = N = d["N"]
        s.nf = nf = NumberField([R(c) for c in d["modulus"]], R(d["interval"][0]), R(d["interval"][1]))
        s.h = [nf.from_json(e) for e in d["h"]]; s.D = nf.from_json(d["D"]); s.act = [tuple(p) for p in d["active"]]
        s.lam = [nf.from_json(e) for e in d["lambda"]] if "lambda" in d else None
        s.z, s.o = nf.zero(), nf.one(); s.PR = pairs_of(N); s.up = [(r, c) for r in range(N+1) for c in range(r, N+1)]
        assert len(s.h) == N and s.D*(s.o+sum(s.h, s.z)*2) == s.o and all(x.sign() > 0 for x in s.h)
        assert (nf.rat(QS[N])-s.D).sign() > 0
    def S(s, P, f, i, j):
        """s_ij at h*."""
        if j < 0: return f[i]-P[i][i]*Fr(1, 2)
        v = f[i]-f[j]-(P[i][i]+P[j][j])*Fr(1, 2)+P[i][j]
        for m in range(s.N):
            e = dcoef(i, j, m)
            if e: v = v-P[j][m]*s.h[m]*e
        return v
    def upper(s):
        """Lemma 2: lam > 0 and D f_0 - P_NN/2 = sum lam s_ij, as an identity in (f, P)."""
        nv = s.N+1; e = lambda k, n: [s.o if a == k else s.z for a in range(n)]; Z = [[s.z]*nv for _ in range(nv)]
        if s.lam is None or len(s.lam) != len(s.act) or len(set(s.act)) != len(s.act) or not set(s.act) <= set(s.PR): return False
        if any(l.sign() <= 0 for l in s.lam): return False
        for k in range(nv):
            if not (sum((l*s.S(Z, e(k, nv), *p) for l, p in zip(s.lam, s.act)), s.z)-(s.D if k == 0 else s.z)).is_zero(): return False
        for k, (r, c) in enumerate(s.up):
            P = unpack(nv, e(k, len(s.up)))
            if not (sum((l*s.S(P, [s.z]*nv, *p) for l, p in zip(s.lam, s.act)), s.z)+(s.nf.rat(Fr(1, 2)) if r == c == s.N else s.z)).is_zero(): return False
        return True
    def solve(s, M, nv):
        """Reduced row echelon form of [M | rhs] over the field."""
        M = [list(r) for r in M]; piv = []; r = 0
        for k in range(nv):
            q = next((a for a in range(r, len(M)) if not M[a][k].is_zero()), None)
            if q is None: continue
            M[r], M[q] = M[q], M[r]; iv = M[r][k].inv(); M[r] = [x*iv for x in M[r]]
            for a in range(len(M)):
                if a != r and not M[a][k].is_zero(): g = M[a][k]; M[a] = [x-g*y for x, y in zip(M[a], M[r])]
            piv.append(k); r += 1
        assert all(M[a][nv].is_zero() for a in range(r, len(M))), "inconsistent"
        return M, piv
    def face(s):
        """x = (f_1..f_N, P entries except P_NN) = part + sum beta_k basis_k solves s_ij = 0 on the active pairs, with f_0 = 1, P_NN = 2D."""
        N = s.N; nv = N+len(s.up)-1
        def ev(x, hom): f, P = s.split(x, hom); return {p: s.S(P, f, *p) for p in s.PR}
        e = lambda k: [s.o if a == k else s.z for a in range(nv)]; c0 = ev([s.z]*nv, False); col = [ev(e(k), True) for k in range(nv)]
        M, piv = s.solve([[col[k][p] for k in range(nv)]+[-c0[p]] for p in s.act], nv); s.free = [k for k in range(nv) if k not in piv]
        s.part = [s.z]*nv; s.basis = []
        for a, k in enumerate(piv): s.part[k] = M[a][nv]
        for k in s.free:
            v = e(k)
            for a, q in enumerate(piv): v[q] = -M[a][k]
            s.basis.append(v)
        cp = ev(s.part, False); cb = [ev(v, True) for v in s.basis]
        s.tight = {p for p in s.PR if cp[p].is_zero() and all(c[p].is_zero() for c in cb)}; assert set(s.act) <= s.tight
    def split(s, x, hom=False):
        return [s.z if hom else s.o]+list(x[:s.N]), unpack(s.N+1, list(x[s.N:])+[s.z if hom else s.D*2], s.z)
    def pd(s, M):
        M = [list(r) for r in M]; n = len(M)
        for k in range(n):
            if M[k][k].sign() <= 0: return False
            iv = M[k][k].inv()
            for i in range(k+1, n):
                if M[i][k].is_zero(): continue
                g = M[i][k]*iv
                for j in range(k+1, n): M[i][j] = M[i][j]-g*M[k][j]
        return True
    def cone_check(s, r, u, al, rho, c):
        """Lemma 8 for the cone h* + tau rho (u + eta), eta_r = 0, |eta| <= al. Returns None when every hypothesis holds."""
        N, R, den = s.N, s.nf.rat, c["den"]; o = [m for m in range(N) if m != r]
        if not (abs(u[r]) == 1 and al > 0 and rho > 0 and all(abs(u[m])+al <= 1 for m in o)): return "cube"
        if any(type(a) is not int for v in ([den], c["beta"], c["P1"], c["f1"], c["phi"], *c["G"]) for a in v) or den <= 0: return "type"
        if not (len(c["beta"]) == len(s.free) and len(c["P1"]) == len(s.up) and len(c["f1"]) == len(c["phi"]) == len(c["G"]) == N and all(len(g) == N-1 for g in c["G"])): return "shape"
        F = lambda v: [Fr(a, den) for a in v]; x = list(s.part)
        for b, v in zip(F(c["beta"]), s.basis): x = [a+y*b for a, y in zip(x, v)]
        f0, P0 = s.split(x); P1 = unpack(N+1, F(c["P1"])); f1 = [Fr(1)]+F(c["f1"]); ph = [Fr(0)]+F(c["phi"]); G = [[Fr(0)]*(N-1)]+[F(g) for g in c["G"]]
        if (R(P1[N][N]/2)-s.D).sign() <= 0: return "value"
        if not s.pd(P0) or not pd_int(unpack(N+1, c["P1"])): return "psd"
        P1K = [[R(a) for a in row] for row in P1]; f1K = [R(a) for a in f1]
        for i, j in s.PR:
            b0 = s.S(P0, f0, i, j)
            if b0.sign() < 0: return "b0"
            b2 = s.S(P1K, f1K, i, j); b1 = b0+b2+R(ph[i]-(ph[j] if j >= 0 else 0))
            for m in range(N):
                e = dcoef(i, j, m) if j >= 0 else 0; d0 = P0[j][m]*(rho*e) if e else s.z; d1 = P1[j][m]*rho*e if e else Fr(0)
                if u[m]: b1 = b1-d0*u[m]; b2 = b2-R(d1*u[m])
                if m != r:
                    k = o.index(m); g = G[i][k]-(G[j][k] if j >= 0 else 0); b1 = b1-(R(g)-d0).abs_val()*al; b2 = b2-R(abs(g-d1)*al)
            if b1.sign() < 0 or b2.sign() < 0: return "b"
        return None
