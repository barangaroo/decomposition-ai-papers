"""Small exact-arithmetic helpers shared by the checks (Fractions only, no floating point)."""
from fractions import Fraction
from itertools import product
import random

if not __debug__:
    raise SystemExit("Assertions are disabled (python -O); refusing to run.")


def F(x):
    return Fraction(x)


def zeros(n, m):
    return [[Fraction(0)] * m for _ in range(n)]


def matmul(X, Y):
    m = len(Y[0])
    return [[sum((a * Y[t][j] for t, a in enumerate(row) if a), Fraction(0)) for j in range(m)] for row in X]


def transpose(X):
    return [list(c) for c in zip(*X)]


def hadamard(X, Y):
    return [[a * b for a, b in zip(r1, r2)] for r1, r2 in zip(X, Y)]


def rank(M):
    """Exact rank by Gaussian elimination."""
    A = [list(map(Fraction, r)) for r in M]
    if not A:
        return 0
    rows, cols = len(A), len(A[0])
    rk = 0
    for c in range(cols):
        piv = next((i for i in range(rk, rows) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        p = A[rk][c]
        for i in range(rk + 1, rows):
            if A[i][c] != 0:
                f = A[i][c] / p
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        rk += 1
        if rk == rows:
            break
    return rk


def nullspace(M, ncols=None):
    """Basis of the right nullspace {x : M x = 0} (list of vectors)."""
    A = [list(map(Fraction, r)) for r in M]
    n = ncols if ncols is not None else (len(A[0]) if A else 0)
    pivcols = []
    rk = 0
    for c in range(n):
        piv = next((i for i in range(rk, len(A)) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        p = A[rk][c]
        A[rk] = [x / p for x in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[rk])]
        pivcols.append(c)
        rk += 1
    free = [c for c in range(n) if c not in pivcols]
    basis = []
    for fc in free:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -A[i][fc]
        basis.append(v)
    return basis


def solve_right(H, R):
    """Solve X H = R exactly for square invertible H; return None if H is singular."""
    k = len(H)
    # X H = R  <=>  H^T X^T = R^T
    A = [list(map(Fraction, r)) for r in transpose(H)]
    B = [list(map(Fraction, r)) for r in transpose(R)]
    for c in range(k):
        piv = next((i for i in range(c, k) if A[i][c] != 0), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        B[c], B[piv] = B[piv], B[c]
        p = A[c][c]
        A[c] = [x / p for x in A[c]]
        B[c] = [x / p for x in B[c]]
        for i in range(k):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
                B[i] = [x - f * y for x, y in zip(B[i], B[c])]
    return transpose(B)


def det(M):
    A = [list(map(Fraction, r)) for r in M]
    n = len(A)
    d = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        p = A[c][c]
        d *= p
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] / p
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    return d


def randmat(rng, n, m, lo=-9, hi=9):
    return [[Fraction(rng.randint(lo, hi)) for _ in range(m)] for _ in range(n)]


def tensor_from_factors(factors):
    """Order-d tensor sum_s prod_j factors[j][:, s] as a dict index-tuple -> Fraction."""
    dims = [len(Fm) for Fm in factors]
    k = len(factors[0][0])
    T = {}
    for idx in product(*[range(n) for n in dims]):
        v = Fraction(0)
        for s in range(k):
            p = Fraction(1)
            for j, i in enumerate(idx):
                p *= factors[j][i][s]
                if p == 0:
                    break
            v += p
        T[idx] = v
    return T, dims
