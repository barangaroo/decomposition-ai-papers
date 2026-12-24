"""Shared definitions for the verifiers.

The matrix: rows and columns are indexed by the 15 two-element subsets e of {0,...,5};
    H[e][f] = 1 if e = f,  -1 if |e & f| = 1,  w if e and f are disjoint,   w = (5 + sqrt(-11))/6.
Elements of Q(sqrt(-D)) are pairs (a, b) of Fractions meaning a + b*sqrt(-D); all arithmetic is exact.
"""
import gzip, itertools, json, os, sys
from fractions import Fraction as Fr

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (do not use python -O).")

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")
OUT = os.path.join(HERE, "out")
os.makedirs(OUT, exist_ok=True)

N = 15
PAIRS = list(itertools.combinations(range(6), 2))
PIDX = {p: i for i, p in enumerate(PAIRS)}
PERMS = list(itertools.permutations(range(6)))


class Field:
    """Q(sqrt(-D)) with elements (a, b) = a + b sqrt(-D)."""
    def __init__(self, D):
        self.D = D
        self.zero = (Fr(0), Fr(0))
        self.one = (Fr(1), Fr(0))
    def mul(self, x, y): return (x[0]*y[0] - self.D*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def add(self, x, y): return (x[0]+y[0], x[1]+y[1])
    def conj(self, x): return (x[0], -x[1])
    def scal(self, c, x): return (c*x[0], c*x[1])


F11 = Field(11)
W_ENTRY = (Fr(5, 6), Fr(1, 6))


def matrix_H(w=W_ENTRY):
    H = [[None]*N for _ in range(N)]
    for i, p in enumerate(PAIRS):
        for j, q in enumerate(PAIRS):
            k = len(set(p) & set(q))
            H[i][j] = F11.one if k == 2 else ((Fr(-1), Fr(0)) if k == 1 else w)
    return H


def is_hadamard(H, K):
    n = len(H)
    for i in range(n):
        for j in range(n):
            if K.mul(H[i][j], K.conj(H[i][j])) != K.one:
                return False
            acc = K.zero
            for k in range(n):
                acc = K.add(acc, K.mul(H[i][k], K.conj(H[j][k])))
            if acc != ((Fr(n), Fr(0)) if i == j else K.zero):
                return False
    return True


def linearised_rows(H, K):
    """Rows of the real linear system h_R = h_R^*  (R real n x n, flattened row-major):
    for i < k: sum_j (R_ij - R_kj) H_ij conj(H_kj) = 0, real part and sqrt(-D) part."""
    n = len(H)
    rows = []
    for i in range(n):
        for k in range(i+1, n):
            re = [Fr(0)]*(n*n); im = [Fr(0)]*(n*n)
            for j in range(n):
                c = K.mul(H[i][j], K.conj(H[k][j]))
                re[i*n+j] += c[0]; re[k*n+j] -= c[0]
                im[i*n+j] += c[1]; im[k*n+j] -= c[1]
            rows += [re, im]
    return rows


def slice_rows(n):
    rows = []
    for i in range(n):
        r = [Fr(0)]*(n*n)
        for j in range(n): r[i*n+j] = Fr(1)
        rows.append(r)
    for j in range(n):
        r = [Fr(0)]*(n*n)
        for i in range(n): r[i*n+j] = Fr(1)
        rows.append(r)
    return rows


def rank(rows):
    """Exact rank over Q (Gauss-Jordan on Fractions)."""
    M = [list(r) for r in rows]
    if not M:
        return 0
    rk, ncol = 0, len(M[0])
    for col in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][col]
        M[rk] = [x/pv for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f*b for a, b in zip(M[r], M[rk])]
        rk += 1
        if rk == len(M):
            break
    return rk


def nullspace(rows, ncol):
    """Basis of the rational nullspace."""
    M = [list(r) for r in rows]
    pivcols, rk = [], 0
    for col in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        pv = M[rk][col]
        M[rk] = [x/pv for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f*b for a, b in zip(M[r], M[rk])]
        pivcols.append(col); rk += 1
    free = [c for c in range(ncol) if c not in pivcols]
    basis = []
    for fc in free:
        v = [Fr(0)]*ncol; v[fc] = Fr(1)
        for r, pc in enumerate(pivcols):
            v[pc] = -M[r][fc]
        basis.append(v)
    return basis


def ldl_positive(M):
    """True iff the symmetric rational matrix M is positive definite (exact LDL^T, all pivots > 0)."""
    A = [[Fr(x) for x in r] for r in M]
    m = len(A)
    for k in range(m):
        if A[k][k] <= 0:
            return False
        for i in range(k+1, m):
            f = A[i][k]/A[k][k]
            if f:
                for j in range(k+1, m):
                    A[i][j] -= f*A[k][j]
    return True


def load_certificate():
    return json.load(gzip.open(os.path.join(DATA, "certificate.json.gz"), "rt"))


def load_U():
    lines = gzip.open(os.path.join(DATA, "U.txt.gz"), "rt").read().strip().split("\n")
    nf, nm = map(int, lines[0].split())
    U = [list(map(int, l.split())) for l in lines[1:]]
    assert len(U) == nf and all(len(r) == nm for r in U)
    return U


def h_matrix(R, H, K):
    """h_R = (1/n)(R o H) H^*  as an n x n matrix over K."""
    n = len(H)
    h = [[K.zero]*n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            acc = K.zero
            for j in range(n):
                if R[i][j]:
                    acc = K.add(acc, K.scal(Fr(R[i][j]), K.mul(H[i][j], K.conj(H[k][j]))))
            h[i][k] = (acc[0]/n, acc[1]/n)
    return h


def cmatmul(X, Y, K):
    n = len(X)
    return [[(sum(X[i][l][0]*Y[l][k][0] - K.D*X[i][l][1]*Y[l][k][1] for l in range(n)),
              sum(X[i][l][0]*Y[l][k][1] + X[i][l][1]*Y[l][k][0] for l in range(n))) for k in range(n)] for i in range(n)]


def retrace(X, Y, K):
    """Real part of Tr(X Y)."""
    n = len(X)
    return sum(X[i][k][0]*Y[k][i][0] - K.D*X[i][k][1]*Y[k][i][1] for i in range(n) for k in range(n))
