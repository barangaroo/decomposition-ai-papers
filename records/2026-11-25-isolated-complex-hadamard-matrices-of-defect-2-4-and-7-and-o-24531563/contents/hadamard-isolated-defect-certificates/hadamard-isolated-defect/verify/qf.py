"""Independent exact arithmetic for the CHM audit (stdlib only, written from scratch).

Elements of an imaginary quadratic field K = Q(sqrt(D)), D<0, are pairs (a,b) = a + b*sqrt(D)
with Fraction coordinates.  Real part = a, Imag part = b*sqrt(-D).
"""
from fractions import Fraction as F


class QF:
    def __init__(self, D):
        self.D = D

    def add(self, x, y):
        return (x[0] + y[0], x[1] + y[1])

    def sub(self, x, y):
        return (x[0] - y[0], x[1] - y[1])

    def mul(self, x, y):
        return (x[0] * y[0] + self.D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def conj(self, x):
        return (x[0], -x[1])

    def scal(self, c, x):
        return (c * x[0], c * x[1])

    def zero(self):
        return (F(0), F(0))

    def one(self):
        return (F(1), F(0))

    # matrices = list of lists of elements
    def matmul(self, A, B):
        n, m, p = len(A), len(B), len(B[0])
        D = self.D
        out = []
        for i in range(n):
            Ai = A[i]
            row = []
            for j in range(p):
                a = 0
                b = 0
                for k in range(m):
                    x = Ai[k]
                    y = B[k][j]
                    a += x[0] * y[0] + D * x[1] * y[1]
                    b += x[0] * y[1] + x[1] * y[0]
                row.append((F(a), F(b)))
            out.append(row)
        return out

    def adj(self, A):
        return [[self.conj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]

    def trace(self, A):
        s = self.zero()
        for i in range(len(A)):
            s = self.add(s, A[i][i])
        return s


def nullspace_Q(rows, ncols):
    """Exact rational nullspace by Gauss-Jordan over Fraction. Returns (rank, basis list)."""
    M = [[F(x) for x in r] for r in rows]
    piv_cols = []
    r = 0
    for c in range(ncols):
        p = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                Mr = M[r]
                M[i] = [a - f * b for a, b in zip(M[i], Mr)]
        piv_cols.append(c)
        r += 1
        if r == len(M):
            break
    free = [c for c in range(ncols) if c not in set(piv_cols)]
    basis = []
    for fc in free:
        v = [F(0)] * ncols
        v[fc] = F(1)
        for i, pc in enumerate(piv_cols):
            v[pc] = -M[i][fc]
        basis.append(v)
    return r, basis


def rank_mod_p(rows, ncols, p):
    M = [[x % p for x in r] for r in rows]
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, len(M)):
            if M[i][c]:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [(x * inv) % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]
                M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r


def tangent_system(K, H):
    """Rows (rational, scaled) of the dephased linearized Hadamard equations of Tadej-Zyczkowski /
    Hall-Nicoara: for i<k, sum_j H_ij conj(H_kj) (R_ij - R_kj) = 0, unknowns R_ij with i,j>=1
    (0-based; first row & column fixed to 0).  Each complex equation gives a real-part row and an
    imaginary-part row (imag part divided by sqrt(-D), which keeps rational coefficients)."""
    n = len(H)
    idx = {}
    for i in range(1, n):
        for j in range(1, n):
            idx[(i, j)] = len(idx)
    rows = []
    for i in range(n):
        for k in range(i + 1, n):
            re = [F(0)] * len(idx)
            im = [F(0)] * len(idx)
            for j in range(n):
                c = K.mul(H[i][j], K.conj(H[k][j]))
                if (i, j) in idx:
                    re[idx[(i, j)]] += c[0]
                    im[idx[(i, j)]] += c[1]
                if (k, j) in idx:
                    re[idx[(k, j)]] -= c[0]
                    im[idx[(k, j)]] -= c[1]
            rows.append(re)
            rows.append(im)
    return rows, idx


def vec_to_R(v, idx, n):
    R = [[F(0)] * n for _ in range(n)]
    for (i, j), t in idx.items():
        R[i][j] = v[t]
    return R


def h_of(K, R, H):
    n = len(H)
    RH = [[K.scal(R[i][j], H[i][j]) for j in range(n)] for i in range(n)]
    M = K.matmul(RH, K.adj(H))
    return [[K.scal(F(1, n), x) for x in row] for row in M]


def is_hadamard(K, H):
    n = len(H)
    for i in range(n):
        for j in range(n):
            if K.mul(H[i][j], K.conj(H[i][j])) != K.one():
                return False
    G = K.matmul(H, K.adj(H))
    for i in range(n):
        for j in range(n):
            want = (F(n), F(0)) if i == j else (F(0), F(0))
            if G[i][j] != want:
                return False
    return True
