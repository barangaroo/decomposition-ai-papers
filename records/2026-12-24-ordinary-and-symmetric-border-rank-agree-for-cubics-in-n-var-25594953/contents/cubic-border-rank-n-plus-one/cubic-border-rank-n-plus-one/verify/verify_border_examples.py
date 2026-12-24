#!/usr/bin/env python3
"""Exact checks of the border-rank constructions on explicit examples (paper, Sections 4 and 6).

These checks illustrate the objects in the proofs on explicit cubics; they are not a
proof of the theorems, which are proved in the paper for all cubics.

Example A (Section 4, Theorem 4.4 mechanism). The split algebra C^{n+1} with the dot product,
compressed to the hyperplane V orthogonal to z = (1,...,1,-n); F is the restriction of
t_0^3 + ... + t_n^3, with the length-(n+1) decomposition by the coordinate functionals.
For n = 4 and n = 6 the script builds the normalized slices P D_x Q, the vectors k, g, the
leading column map pi, the rows q(x) and corners g(x), and checks in exact arithmetic:
  PQ = I; I - QP = k g has rank one; rank pi >= 3; the commutator two-forms R(x, y) have no
  common linear factor; q(x)(e) = 0 and B(e, pi(x)) = 0 for all basis x; the bordered
  matrices D_x commute; and lambda(D_v^3 (e, 0)) = F(v) as a polynomial identity in v.

Example B (Section 6, the common-factor branch). F = x1^3 + x2^3 + x3^3 + z^2 (x1 + x2 + x3),
e = (1, 1, 1, 0). Checks: the polar at e is nonsingular; some commutator is nonzero (so
ordinary border rank >= 5); all two-forms R(x, y) lie in dz ^ V*; H = {z = 0} is closed under
the product; and the five-term expression x1^3 + x2^3 + x3^3 + ((z + s sigma)^3 - z^3)/(3s)
equals F + O(s) exactly.

Run with --mutate to change one bordered corner g(x) in Example A; the script must fail.
"""
if not __debug__:
    raise SystemExit("Run without -O: verification requires assertions")
import sys
from fractions import Fraction as F
from exact import Poly, rank, nullspace, matmul, inverse, check

MUTATE = "--mutate" in sys.argv


def trilinear_from_cubic(Fp, nv):
    """T[i][j][k] = (1/6) d_i d_j d_k F, a constant."""
    T = [[[F(0)] * nv for _ in range(nv)] for _ in range(nv)]
    for i in range(nv):
        for j in range(nv):
            for k in range(nv):
                d = Fp.diff(i).diff(j).diff(k)
                T[i][j][k] = d.c.get(tuple([0] * Fp.n), F(0)) / 6
    return T


def slice_(T, x):
    n = len(T)
    return [[sum(T[a][i][j] * x[a] for a in range(n)) for j in range(n)] for i in range(n)]


def commutator(A, B):
    AB, BA = matmul(A, B), matmul(B, A)
    return [[AB[i][j] - BA[i][j] for j in range(len(A))] for i in range(len(A))]


def common_factor_space(forms, n):
    """All covectors l with l ^ omega = 0 for every 2-form omega (given as skew matrices)."""
    rows = []
    for w in forms:
        for a in range(n):
            for b in range(a + 1, n):
                for c in range(b + 1, n):
                    row = [F(0)] * n
                    row[a] += w[b][c]
                    row[b] -= w[a][c]
                    row[c] += w[a][b]
                    rows.append(row)
    if not rows:
        return [[F(int(i == j)) for j in range(n)] for i in range(n)]
    return nullspace(rows)


def two_forms(Ls, Bm, n):
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            C = commutator(Ls[i], Ls[j])
            out.append(matmul([list(r) for r in zip(*C)], Bm))  # (C u)^T B v as matrix in (u, v)
    return out


def example_A(n):
    print("Example A, n = %d" % n)
    N = n + 1
    # basis b_j = e_j + e_n / n (j < n) of V = z-perp; coordinate functionals t_i on V
    t = []
    for i in range(n):
        t.append([F(int(i == j)) for j in range(n)])
    t.append([F(1, n)] * n)
    e = [F(1)] * n
    check(all(sum(ti[j] * e[j] for j in range(n)) == 1 for ti in t), "t_i(e) = 1 for every i")
    Pb = [[t[i][r] for i in range(N)] for r in range(n)]   # n x N, columns t_i
    Me = matmul(Pb, [list(c) for c in zip(*Pb)])
    Mei = inverse(Me)
    P = matmul(Mei, Pb)
    Q = [list(c) for c in zip(*Pb)]                          # N x n
    PQ = matmul(P, Q)
    check(PQ == [[F(int(i == j)) for j in range(n)] for i in range(n)], "PQ = I")
    QP = matmul(Q, P)
    Kmat = [[F(int(i == j)) - QP[i][j] for j in range(N)] for i in range(N)]
    check(rank(Kmat) == 1, "I - QP has rank one")
    col = next(j for j in range(N) if any(Kmat[i][j] != 0 for i in range(N)))
    k = [Kmat[i][col] for i in range(N)]
    row_i = next(i for i in range(N) if k[i] != 0)
    g = [Kmat[row_i][j] / k[row_i] for j in range(N)]
    check(all(Kmat[i][j] == k[i] * g[j] for i in range(N) for j in range(N)), "I - QP = k g")
    check(all(sum(P[r][i] * k[i] for i in range(N)) == 0 for r in range(n)), "P k = 0")

    def Dx(x):
        return [sum(t[i][j] * x[j] for j in range(n)) for i in range(N)]  # t_i(x)/t_i(e), t_i(e) = 1

    basis = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    Ls = [matmul(Mei, slice_mat(t, x, n)) for x in basis]
    pis = [[sum(P[r][i] * Dx(x)[i] * k[i] for i in range(N)) for r in range(n)] for x in basis]
    rk_pi = rank([list(c) for c in zip(*pis)])
    check(rk_pi >= 3, "leading column map pi has rank %d >= 3" % rk_pi)
    forms = two_forms(Ls, Me, n)
    check(any(any(v != 0 for row in w for v in row) for w in forms), "some commutator is nonzero")
    cf = common_factor_space(forms, n)
    check(len(cf) == 0, "the two-forms R(x, y) have no common linear factor")
    qs = [[sum(g[i] * Dx(x)[i] * Q[i][c] for i in range(N)) for c in range(n)] for x in basis]
    gs = [sum(g[i] * Dx(x)[i] * k[i] for i in range(N)) for x in basis]
    if MUTATE:
        gs[0] += 1
        print("  MUTATION: changed the corner g(b_0)")
    check(all(sum(q[c] * e[c] for c in range(n)) == 0 for q in qs), "q(x)(e) = 0 for every basis x")
    Be = [sum(e[a] * Me[a][b] for a in range(n)) for b in range(n)]
    check(all(sum(Be[b] * p[b] for b in range(n)) == 0 for p in pis), "B(e, pi(x)) = 0 for every basis x")
    Ds = []
    for idx in range(n):
        D = [Ls[idx][r] + [pis[idx][r]] for r in range(n)] + [qs[idx] + [gs[idx]]]
        Ds.append(D)
    check(all(commutator(Ds[i], Ds[j]) == [[F(0)] * N for _ in range(N)] for i in range(n) for j in range(n)),
          "the bordered matrices D_x commute")
    # polynomial identity lambda(D_v^3 (e,0)) = F(v)
    vv = [Poly.var(n, j) for j in range(n)]
    Dv = [[sum((vv[a] * Ds[a][r][c] for a in range(n)), Poly(n)) for c in range(N)] for r in range(N)]
    vec = [Poly.const(n, ei) for ei in e] + [Poly(n)]
    for _ in range(3):
        vec = [sum((Dv[r][c] * vec[c] for c in range(N)), Poly(n)) for r in range(N)]
    lam = sum((vec[b] * Be[b] for b in range(n)), Poly(n))
    Fv = Poly(n)
    for ti in t:
        Fv = Fv + sum((vv[j] * ti[j] for j in range(n)), Poly(n)) ** 3
    check(lam == Fv, "lambda(D_v^3 (e, 0)) = F(v) identically")


def slice_mat(t, x, n):
    """M_x = sum_i t_i(x) t_i t_i^T (all weights 1)."""
    M = [[F(0)] * n for _ in range(n)]
    for ti in t:
        s = sum(ti[j] * x[j] for j in range(n))
        for a in range(n):
            for b in range(n):
                M[a][b] += s * ti[a] * ti[b]
    return M


def example_B():
    print("Example B: x1^3 + x2^3 + x3^3 + z^2 (x1 + x2 + x3)")
    nv = 5  # x1 x2 x3 z s
    x1, x2, x3, z, s = [Poly.var(nv, i) for i in range(nv)]
    sig = x1 + x2 + x3
    Fp = x1 ** 3 + x2 ** 3 + x3 ** 3 + z * z * sig
    n = 4
    Fp4 = Poly(n, {k[:4]: v for k, v in Fp.c.items()})
    T = trilinear_from_cubic(Fp4, n)
    e = [F(1), F(1), F(1), F(0)]
    Bm = slice_(T, e)
    from exact import det
    check(det(Bm) != 0, "the polar at e is nonsingular (det = %s)" % det(Bm))
    Bi = inverse(Bm)
    basis = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    Ls = [matmul(Bi, slice_(T, x)) for x in basis]
    forms = two_forms(Ls, Bm, n)
    check(any(any(v != 0 for row in w for v in row) for w in forms), "some commutator is nonzero, so ordinary border rank >= 5")
    cf = common_factor_space(forms, n)
    check(len(cf) == 1 and cf[0][:3] == [0, 0, 0], "the two-forms R(x, y) have the common factor dz, and only it")
    # product: B(xy, w) = T(x, y, w) -> xy = B^{-1} T(x, y, .)
    def prod(xv, yv):
        tv = [sum(T[a][b][c] * xv[a] * yv[b] for a in range(n) for b in range(n)) for c in range(n)]
        return [sum(Bi[r][c] * tv[c] for c in range(n)) for r in range(n)]
    check(all(prod(basis[i], basis[j])[3] == 0 for i in range(3) for j in range(3)), "H = {z = 0} is closed under the product")
    expr_s = (x1 ** 3 + x2 ** 3 + x3 ** 3) * s + ((z + s * sig) ** 3 - z ** 3) * F(1, 3)
    c0 = expr_s.coeff_in(4, 0)
    c1 = expr_s.coeff_in(4, 1)
    check(c0.is_zero() and c1 == Fp, "x1^3 + x2^3 + x3^3 + ((z + s sigma)^3 - z^3)/(3s) = F + O(s): symmetric border rank <= 5")


def main():
    example_A(4)
    example_A(6)
    example_B()
    print("DONE: every assertion held")


if __name__ == "__main__":
    main()
