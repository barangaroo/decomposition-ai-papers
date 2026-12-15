"""Exact check of the extremal configurations of Proposition 13 (third-largest deletion radius).

For n = 4..8 and several rational r in each of the three ranges, build the configuration of
the proof from its squared-distance matrix, check that it is realisable in R^(n-1)
(positive semidefinite Gram matrix), compute every minimum enclosing squared radius exactly
as max over probability vectors a of sum_{i<j} a_i a_j d_ij^2 (Section 8: this equals the
squared radius of the smallest enclosing ball), and assert that the whole set has squared
radius r and that the third-largest of the n deletion radii equals T_n(r).
This checks attainment only; the upper bound T_n(r) is proved in the text.
Standard-library Python, exact rationals."""
from fractions import Fraction as F
from itertools import combinations

def J(a):
    return (1 - 1 / F(a)) / 2

def T(n, r):
    s = n - 3
    if r <= J(n - 2):
        return r
    if r >= J(n):
        return J(n - 1)
    Z = 1 / (1 - 2 * r)
    return J(s + 4 * (Z - s) / (Z - s + 3))

def solve(M, b):
    n = len(M)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for i in range(n):
        p = next((k for k in range(i, n) if A[k][i] != 0), None)
        if p is None:
            return None
        A[i], A[p] = A[p], A[i]
        for k in range(n):
            if k != i and A[k][i] != 0:
                f = A[k][i] / A[i][i]
                A[k] = [x - f * y for x, y in zip(A[k], A[i])]
    return [A[i][n] / A[i][i] for i in range(n)]

def sq_radius(D, idx):
    """max over the simplex of sum_{i<j} a_i a_j D_ij, by enumerating all faces (exact)."""
    best = F(0)
    for k in range(1, len(idx) + 1):
        for S in combinations(idx, k):
            # stationary point of the concave form on the face: (1/2) D_S a = lambda 1
            M = [[D[i][j] for j in S] for i in S]
            x = solve(M, [F(1)] * k)
            if x is None or sum(x) == 0:
                continue
            a = [v / sum(x) for v in x]
            if any(v <= 0 for v in a):
                continue
            val = sum(a[p] * a[q] * D[S[p]][S[q]] for p in range(k) for q in range(p + 1, k))
            best = max(best, val)
    return best

def psd(G):
    """Exact PSD test via LDL^T with pivoting on the diagonal (Gram matrices)."""
    G = [row[:] for row in G]
    n = len(G)
    for i in range(n):
        if G[i][i] < 0:
            return False
        if G[i][i] == 0:
            if any(G[i][j] != 0 for j in range(i, n)):
                return False
            continue
        for k in range(i + 1, n):
            f = G[k][i] / G[i][i]
            for j in range(i, n):
                G[k][j] -= f * G[i][j]
    return True

def realisable(D):
    n = len(D)
    G = [[(D[0][i] + D[0][j] - D[i][j]) / 2 for j in range(1, n)] for i in range(1, n)]
    return psd(G)

def middle_config(n, r):
    s = n - 3
    Z = 1 / (1 - 2 * r)
    B = (3 / (Z - s) - 1) / 2
    assert 0 < B < 1
    D = [[F(0) if i == j else F(1) for j in range(n)] for i in range(n)]
    for i, j in combinations(range(3), 2):      # the three apices are labels 0,1,2
        D[i][j] = D[j][i] = 1 - B
    return D

def check():
    assert __debug__
    count = 0
    for n in range(4, 9):
        lo, hi = J(n - 2), J(n)
        for t in (F(1, 7), F(1, 3), F(1, 2), F(5, 6)):
            r = lo + t * (hi - lo)
            D = middle_config(n, r)
            assert realisable(D)
            assert sq_radius(D, list(range(n))) == r
            dels = sorted((sq_radius(D, [k for k in range(n) if k != d]) for d in range(n)), reverse=True)
            assert dels[2] == T(n, r), (n, r, dels, T(n, r))
            count += 1
        # r >= J(n): regular simplex of edge one; every deletion gives J(n-1)
        D = [[F(0) if i == j else F(1) for j in range(n)] for i in range(n)]
        assert sq_radius(D, list(range(n))) == J(n)
        assert all(sq_radius(D, [k for k in range(n) if k != d]) == J(n - 1) for d in range(n))
        count += 1
    # five points: middle formula equals (7 - 1/r)/12 on [1/3, 2/5]
    for r in (F(1, 3), F(3, 8), F(2, 5), F(7, 20)):
        assert T(5, r) == (7 - 1 / r) / 12
    assert T(5, F(3, 8)) == F(13, 36)
    print(f"Proposition 13 attainment: {count} configurations checked exactly (n = 4..8)")

if __name__ == "__main__":
    check()
