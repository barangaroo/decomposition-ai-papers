"""Independent exact verification of the BH(12,6) isolation claims (and HN's BH(13,6) control).
Arithmetic in Q(i, sqrt3) as 4-tuples of Fractions: a + b i + c s + d i s, s = sqrt(3).
Matrices read directly from the Lampio-Ostergard-Szollosi dataset zip (read-only)."""
import zipfile, sys, os
from fractions import Fraction as F
from math import gcd, lcm
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qf import nullspace_Q

import json as _json
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data', 'los_matrices_used.json')
ZIP = None  # matrices are read from DATA (rows copied verbatim from the LOS dataset)
Z0 = (F(0),) * 4
def add(x, y): return tuple(a + b for a, b in zip(x, y))
def sub(x, y): return tuple(a - b for a, b in zip(x, y))
def mul(x, y):
    a, b, c, d = x; e, f, g, h = y
    # (A + B i)(C + D i), A=a+cs, B=b+ds, C=e+gs, D=f+hs ; s^2=3
    AC = (a*e + 3*c*g, a*g + c*e); BD = (b*f + 3*d*h, b*h + d*f)
    AD = (a*f + 3*c*h, a*h + c*f); BC = (b*e + 3*d*g, b*g + d*e)
    re = (AC[0] - BD[0], AC[1] - BD[1]); im = (AD[0] + BC[0], AD[1] + BC[1])
    return (re[0], im[0], re[1], im[1])
def conj(x): return (x[0], -x[1], x[2], -x[3])
def scal(c, x): return tuple(c * a for a in x)
I_ = (F(0), F(1), F(0), F(0))
def mm(A, B):
    n = len(A); m = len(B); p = len(B[0])
    return [[ (lambda acc: acc)(sumv([mul(A[i][k], B[k][j]) for k in range(m)])) for j in range(p)] for i in range(n)]
def sumv(L):
    s = Z0
    for x in L: s = add(s, x)
    return s
def adj(A): return [[conj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]
def madd(A, B): return [[add(x, y) for x, y in zip(r, s)] for r, s in zip(A, B)]
def mscal(c, A): return [[mul(c, x) if isinstance(c, tuple) else scal(c, x) for x in r] for r in A]
def tr(A): return sumv([A[i][i] for i in range(len(A))])
def had(R, H): return [[scal(R[i][j], H[i][j]) if not isinstance(R[i][j], tuple) else mul(R[i][j], H[i][j]) for j in range(len(H))] for i in range(len(H))]

def omega_pow(q, k):
    k %= q
    if q == 6:
        w = (F(1, 2), F(0), F(0), F(1, 2))      # e^{i pi/3} = (1 + i sqrt3)/2
    elif q == 4:
        w = (F(0), F(1), F(0), F(0))
    else:
        raise ValueError
    x = (F(1), F(0), F(0), F(0))
    for _ in range(k): x = mul(x, w)
    return x

def load(n, q, line):
    L = _json.load(open(DATA))[f'BH-{n}-{q}:{line}'].encode()
    assert L[:2] == b'BH' and L[3] - 48 == n and L[5] - 48 == q
    s = L[6:]
    return [[s[i * n + j] - 48 for j in range(n)] for i in range(n)]

def hR(R, H):
    n = len(H)
    return mscal(F(1, n), mm(had(R, H), adj(H)))

def analyse(n, q, line):
    E = load(n, q, line)
    H = [[omega_pow(q, E[i][j]) for j in range(n)] for i in range(n)]
    G = mm(H, adj(H))
    hadamard = all(G[i][j] == ((F(n),F(0),F(0),F(0)) if i == j else Z0) for i in range(n) for j in range(n))
    dephased = all(E[0][j] == 0 for j in range(n)) and all(E[i][0] == 0 for i in range(n))
    # dephased tangent system, rational rows: real part, imaginary part / sqrt3 (q=6) or imag (q=4)
    idx = {(i, j): k for k, (i, j) in enumerate((i, j) for i in range(1, n) for j in range(1, n))}
    rows = []
    for i in range(n):
        for k in range(i + 1, n):
            re = [F(0)] * len(idx); im = [F(0)] * len(idx)
            for j in range(n):
                c = mul(H[i][j], conj(H[k][j]))
                # c = a + b i + cs + d i s ; for q=6: a + d i s (b=c=0); for q=4: a + b i
                assert c[2] == 0 and (q == 6 and c[1] == 0 or q == 4 and c[3] == 0)
                rpart, ipart = c[0], (c[3] if q == 6 else c[1])
                for (r, sg) in (((i, j), 1), ((k, j), -1)):
                    if r in idx:
                        re[idx[r]] += sg * rpart; im[idx[r]] += sg * ipart
            rows += [re, im]
    rk, basis = nullspace_Q(rows, len(idx))
    d = len(idx) - rk
    res = dict(line=line, n=n, q=q, hadamard=hadamard, dephased=dephased, defect=d)
    if d != 1:
        return res
    v = basis[0]
    Lc = 1
    for x in v: Lc = lcm(Lc, x.denominator)
    w = [int(x * Lc) for x in v]; g = 0
    for x in w: g = gcd(g, x)
    w = [x // g for x in w]
    R1 = [[F(0)] * n for _ in range(n)]
    for (i, j), t in idx.items(): R1[i][j] = F(w[t])
    h = hR(R1, H)
    assert h == adj(h)
    tau_h3 = scal(F(1, n), tr(mm(mm(h, h), h)))
    assert tau_h3[1:] == (0, 0, 0)
    O = tau_h3[0] - sum(R1[i][j] ** 3 for i in range(n) for j in range(n)) / n**2
    res['O_H(R1)'] = O
    res['R1_maxabs'] = max(abs(x) for x in w)
    if O != 0:
        return res
    # ---- third-order Lyapunov-Schmidt coefficient g3 (Theorem B2 of the project), recomputed ----
    hR2 = hR([[x * x for x in r] for r in R1], H)
    Q2 = madd(mm(h, h), mscal(F(-1, 2), madd(hR2, adj(hR2))))
    # DF(0)[W] = i (h_W - h_W^*) ; unknowns W = Wa + s*Wb (Wa, Wb rational, dephased)
    m = len(idx)
    cols = []
    for (i, j), t in idx.items():
        Ek = [[F(1) if (a, b) == (i, j) else F(0) for b in range(n)] for a in range(n)]
        hk = hR(Ek, H)
        DF = mscal(I_, madd(hk, mscal(F(-1), adj(hk))))
        cols.append(DF)
    S_ = (F(0), F(0), F(1), F(0))
    eq_rows = []
    rhs = []
    for a in range(n):
        for b in range(n):
            for comp in range(4):
                row = [cols[t][a][b][comp] for t in range(m)] + [mul(S_, cols[t][a][b])[comp] for t in range(m)]
                eq_rows.append(row); rhs.append(-Q2[a][b][comp])
    # orthogonality to R1 (both parts)
    eq_rows.append([R1[i][j] for (i, j) in idx] + [F(0)] * m); rhs.append(F(0))
    eq_rows.append([F(0)] * m + [R1[i][j] for (i, j) in idx]); rhs.append(F(0))
    aug = [r + [-c] for r, c in zip(eq_rows, rhs)]
    rk2, nb = nullspace_Q(aug, 2 * m + 1)
    sol = [v for v in nb if v[-1] != 0]
    assert len(nb) == 1 and len(sol) == 1, (len(nb), len(sol))   # unique solution
    v = [x / sol[0][-1] for x in sol[0]]
    W2 = [[(F(0),) * 4 for _ in range(n)] for _ in range(n)]
    for (i, j), t in idx.items(): W2[i][j] = (v[t], F(0), v[m + t], F(0))
    # verify DF[W2] + Q2 == 0 exactly
    hW = [[None] * n for _ in range(n)]
    WH = [[mul(W2[a][b], H[a][b]) for b in range(n)] for a in range(n)]
    hW = mscal(F(1, n), mm(WH, adj(H)))
    chk = madd(mscal(I_, madd(hW, mscal(F(-1), adj(hW)))), Q2)
    assert all(x == Z0 for r in chk for x in r)
    H1 = [[mul(I_, scal(R1[a][b], H[a][b])) for b in range(n)] for a in range(n)]
    H2 = [[mul(sub(mul(I_, W2[a][b]), (R1[a][b] ** 2 / 2, F(0), F(0), F(0))), H[a][b]) for b in range(n)] for a in range(n)]
    H3 = [[mul(sub(scal(-R1[a][b], W2[a][b]), mul(I_, (R1[a][b] ** 3 / 6, F(0), F(0), F(0)))), H[a][b]) for b in range(n)] for a in range(n)]
    R3 = mscal(F(1, n), madd(madd(mm(H3, adj(H)), mm(H, adj(H3))), madd(mm(H2, adj(H1)), mm(H1, adj(H2)))))
    g3 = scal(F(1, n), tr(mm(h, R3)))
    res['g3 (a + b i + c sqrt3 + d i sqrt3)'] = g3
    res['W2_uses_sqrt3_only'] = all(v[t] == 0 for t in range(m))
    return res

if __name__ == '__main__':
    jobs = [(13, 6, 394), (12, 6, 8583), (12, 6, 8626), (12, 6, 8160), (12, 6, 8255), (12, 6, 8569), (12, 6, 8590), (14, 4, 644)]
    for n, q, line in jobs:
        print(analyse(n, q, line), flush=True)
