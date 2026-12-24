#!/usr/bin/env python3
"""Exact illustration of the construction in Section 3 (Theorem 3.1) on explicit cubics.

The paper proves Theorem 3.1 for every cubic; this script does not check the proof.
It runs the construction of Section 3 on explicit approximating families, in exact
rational arithmetic, and checks the finite-stage identities and the limit numerically
in exact arithmetic along a sequence of parameters.

Example B of Section 6: F = x1^3 + x2^3 + x3^3 + z^2 (x1 + x2 + x3) in four variables. Its
commutator two-forms have a common linear factor, so part (i) of version 1 did not apply.
The five-term family
    F_s = x1^3 + x2^3 + x3^3 + ((z + s*sigma)^3 - z^3) / (3s),   sigma = x1 + x2 + x3,
tends to F. For s = 10^-1, ..., 10^-6 the script builds, exactly over Q:
  the normalized forms delta_i = l_i / l_i(e), the matrices P, Q with PQ = I, the column k
  spanning ker P and the row g with gQ = 0, gk = 1; the blocks M_x, p_x, q_x, g_x;
and checks
  (a) PQ = I, Pk = 0, gQ = 0, gk = 1;
  (b) the bordered matrices D_x = [[M_x, p_x], [q_x, g_x]] commute (basis x);
  (c) [M_x, M_y] = p_y q_x - p_x q_y (basis x, y);
  (d) b' p_z = 0 and q_z a' = 0 for the corrected row b' and column a';
  (e) the contraction (b', 0) D_v^3 (a', 0)^T equals sum_i c_i delta_i(v)^3 with
      c_i = (b'P)_i (Q a')_i, as polynomials in v (five weighted cubes);
  (f) the largest coefficient of (that cubic) - F decreases strictly along the sequence
      and is below 10^-4 at s = 10^-6 (an exact rational number, printed);
  b p_z is nonzero at every stage of this family (it tends to zero), so the corrections
  b' != b are active; the product of the squared norms of the maps x -> p_x and x -> q_x
  is printed (it does not depend on the scaling of k).
Example A of Section 6 (n = 4, exact five-term decomposition, no parameter): the same
construction returns F exactly, with b' = b and a' = e.

Run with --mutate to replace the corrected row b' by b and the column a' by e in Example B;
check (d) must then fail. Standard library only; refuses python -O.
"""
import sys
if not __debug__:
    raise SystemExit("Run without -O: verification requires assertions")
from fractions import Fraction as Fr
from exact import Poly, rank, nullspace, matmul, inverse, det, check

MUTATE = "--mutate" in sys.argv


def T_from_terms(terms, n):
    """Symmetric trilinear tensor sum_i w_i l_i (x) l_i (x) l_i."""
    T = [[[Fr(0)] * n for _ in range(n)] for _ in range(n)]
    for w, l in terms:
        for a in range(n):
            if l[a] == 0:
                continue
            for b in range(n):
                if l[b] == 0:
                    continue
                for c in range(n):
                    T[a][b][c] += w * l[a] * l[b] * l[c]
    return T


def polar(T, x):
    n = len(T)
    return [[sum(T[a][i][j] * x[a] for a in range(n)) for j in range(n)] for i in range(n)]


def comm(A, B):
    AB, BA = matmul(A, B), matmul(B, A)
    return [[AB[i][j] - BA[i][j] for j in range(len(A))] for i in range(len(A))]


def ev(l, x):
    return sum(a * b for a, b in zip(l, x))


def cubic_of_terms(terms, n):
    v = [Poly.var(n, j) for j in range(n)]
    out = Poly(n)
    for w, l in terms:
        out = out + (sum((v[j] * l[j] for j in range(n)), Poly(n)) ** 3) * w
    return out


def max_coeff(p):
    return max([abs(c) for c in p.c.values()] + [Fr(0)])


def construction(terms, n, e, Tlim, z, y, mutate=False, verbose=True):
    """Run Section 3 on one finite-stage decomposition. Returns (contraction cubic, |p||q| proxy)."""
    N = len(terms)
    lev = [ev(l, e) for _, l in terms]
    check(all(c != 0 for c in lev), "every linear form is nonzero at e") if verbose else None
    delta = [[li / c for li in l] for (_, l), c in zip(terms, lev)]          # delta_i(e) = 1
    betap = [[w * c * li for li in l] for (w, l), c in zip(terms, lev)]      # beta'_i = w_i l_i(e) l_i
    gam = [list(l) for _, l in terms]
    Bcal = [[betap[i][r] for i in range(N)] for r in range(n)]               # n x N
    Q = gam                                                                   # N x n
    Nmat = matmul(Bcal, Q)
    Ni = inverse(Nmat)
    P = matmul(Ni, Bcal)
    I_n = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    ker = nullspace(P)
    assert len(ker) == 1
    k = ker[0]
    S = [Q[i] + [k[i]] for i in range(N)]
    Si = inverse(S)
    g = Si[n]
    ok_a = (matmul(P, Q) == I_n and all(sum(P[r][i] * k[i] for i in range(N)) == 0 for r in range(n))
            and all(sum(g[i] * Q[i][c] for i in range(N)) == 0 for c in range(n))
            and sum(g[i] * k[i] for i in range(N)) == 1)
    D = lambda x: [ev(d, x) for d in delta]

    def blocks(x):
        dx = D(x)
        M = [[sum(P[r][i] * dx[i] * Q[i][c] for i in range(N)) for c in range(n)] for r in range(n)]
        p = [sum(P[r][i] * dx[i] * k[i] for i in range(N)) for r in range(n)]
        q = [sum(g[i] * dx[i] * Q[i][c] for i in range(N)) for c in range(n)]
        gg = sum(g[i] * dx[i] * k[i] for i in range(N))
        return M, p, q, gg

    basis = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    bl = [blocks(x) for x in basis]
    Dm = [[M[r] + [p[r]] for r in range(n)] + [q + [gg]] for (M, p, q, gg) in bl]
    zeroN = [[Fr(0)] * N for _ in range(N)]
    ok_b = all(comm(Dm[i], Dm[j]) == zeroN for i in range(n) for j in range(i + 1, n))
    ok_c = True
    for i in range(n):
        for j in range(i + 1, n):
            Mi, pi, qi, _ = bl[i]
            Mj, pj, qj, _ = bl[j]
            C = comm(Mi, Mj)
            R = [[pj[r] * qi[c] - pi[r] * qj[c] for c in range(n)] for r in range(n)]
            ok_c = ok_c and C == R
    # corrections at the chosen z (Section 3, step 4)
    Mz, pz, qz, _ = blocks(z)
    Blim = polar(Tlim, e)
    b = [sum(e[a] * Blim[a][c] for a in range(n)) for c in range(n)]
    bpz = sum(b[r] * pz[r] for r in range(n))
    pp = sum(t * t for t in pz)
    bprime = [b[r] - bpz / pp * pz[r] for r in range(n)]
    qze = sum(qz[c] * e[c] for c in range(n))
    qq = sum(t * t for t in qz)
    aprime = [e[c] - qze / qq * qz[c] for c in range(n)]
    if mutate:
        bprime, aprime = list(b), list(e)
    ok_d = (sum(bprime[r] * pz[r] for r in range(n)) == 0 and sum(qz[c] * aprime[c] for c in range(n)) == 0)
    # contraction as a polynomial in v, two ways
    v = [Poly.var(n, j) for j in range(n)]
    Dv = [[sum((v[a] * Dm[a][r][c] for a in range(n)), Poly(n)) for c in range(N)] for r in range(N)]
    vec = [Poly.const(n, t) for t in aprime] + [Poly(n)]
    for _ in range(3):
        vec = [sum((Dv[r][c] * vec[c] for c in range(N)), Poly(n)) for r in range(N)]
    G_block = sum((vec[r] * bprime[r] for r in range(n)), Poly(n))
    u = [sum(bprime[r] * P[r][i] for r in range(n)) for i in range(N)]
    wv = [sum(Q[i][c] * aprime[c] for c in range(n)) for i in range(N)]
    G_sum = cubic_of_terms([(u[i] * wv[i], delta[i]) for i in range(N)], n)
    ok_e = (G_block == G_sum)
    # size of the off-diagonal blocks (squared Frobenius norms of the maps x -> p_x, x -> q_x)
    np2 = sum(t * t for (_, p, _, _) in bl for t in p)
    nq2 = sum(t * t for (_, _, q, _) in bl for t in q)
    return dict(ok=(ok_a, ok_b, ok_c, ok_d, ok_e), G=G_sum, np2=np2, nq2=nq2, bpz=bpz, qze=qze)


def example_B():
    print("Example B: F = x1^3 + x2^3 + x3^3 + z^2 (x1 + x2 + x3), five-term family F_s")
    n = 4
    x1, x2, x3, zz = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    sig = [Fr(1), Fr(1), Fr(1), Fr(0)]
    Tlim = T_from_terms([(Fr(1), x1), (Fr(1), x2), (Fr(1), x3)], n)
    # z^2 sigma = (1/3) * sum of the polarization: add exactly via T of (z + t sigma)^3 expansion
    for a in range(n):
        for b2 in range(n):
            for c in range(n):
                # symmetric tensor of z^2*sigma: (1/3)(z z s + z s z + s z z)
                Tlim[a][b2][c] += Fr(1, 3) * (zz[a] * zz[b2] * sig[c] + zz[a] * sig[b2] * zz[c] + sig[a] * zz[b2] * zz[c])
    Fpoly = Poly(n)
    v = [Poly.var(n, j) for j in range(n)]
    Fpoly = v[0] ** 3 + v[1] ** 3 + v[2] ** 3 + v[3] * v[3] * (v[0] + v[1] + v[2])
    # check Tlim is the polarization of F: T(v,v,v) = F(v)
    Tvvv = Poly(n)
    for a in range(n):
        for b2 in range(n):
            for c in range(n):
                if Tlim[a][b2][c] != 0:
                    Tvvv = Tvvv + v[a] * v[b2] * v[c] * Tlim[a][b2][c]
    check(Tvvv == Fpoly, "T is the polarization of F")
    e = [Fr(1), Fr(1), Fr(1), Fr(1)]
    B = polar(Tlim, e)
    check(det(B) != 0, "the polar at e = (1,1,1,1) is nonsingular (det = %s)" % det(B))
    Bi = inverse(B)
    basis = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    Ls = [matmul(Bi, polar(Tlim, x)) for x in basis]
    z = [Fr(1), Fr(2), Fr(3), Fr(5)]
    Lz = matmul(Bi, polar(Tlim, z))
    ys = [i for i in range(n) if comm(Ls[i], Lz) != [[Fr(0)] * n for _ in range(n)]]
    check(len(ys) > 0, "for z = (1,2,3,5) some commutator [L_y, L_z] is nonzero, y = basis vector %d" % ys[0])
    y = basis[ys[0]]
    C = comm(Ls[ys[0]], Lz)
    check(rank(C) == 2, "that limiting commutator has rank two")
    errs, sizes = [], []
    for m in range(1, 7):
        s = Fr(1, 10 ** m)
        terms = [(Fr(1), x1), (Fr(1), x2), (Fr(1), x3),
                 (1 / (3 * s), [zz[j] + s * sig[j] for j in range(n)]), (-1 / (3 * s), zz)]
        res = construction(terms, n, e, Tlim, z, y, mutate=MUTATE, verbose=(m == 1))
        oka, okb, okc, okd, oke = res["ok"]
        check(oka, "s = 10^-%d: PQ = I, Pk = 0, gQ = 0, gk = 1" % m)
        check(okb, "s = 10^-%d: the bordered matrices D_x commute" % m)
        check(okc, "s = 10^-%d: [M_x, M_y] = p_y q_x - p_x q_y" % m)
        check(okd, "s = 10^-%d: b' p_z = 0 and q_z a' = 0 (b p_z = %s, q_z e = %s)" % (m, res["bpz"], res["qze"]))
        check(oke, "s = 10^-%d: block contraction = sum of five weighted cubes of the normalized forms" % m)
        err = max_coeff(res["G"] - Fpoly)
        errs.append(err)
        sizes.append(res["np2"] * res["nq2"])
        print("    s = 10^-%d: max |coefficient of G_s - F| = %s (about %.3e); |p|^2 |q|^2 = %.3e"
              % (m, err, float(err), float(res["np2"] * res["nq2"])))
    check(all(errs[i + 1] < errs[i] for i in range(len(errs) - 1)), "the coefficient error decreases strictly along s = 10^-1, ..., 10^-6")
    check(errs[-1] < Fr(1, 10 ** 4), "the coefficient error at s = 10^-6 is below 10^-4")
    check(all(errs[i] < 3 * Fr(1, 10 ** (i + 1)) for i in range(len(errs))), "the coefficient error is below 3s at each s = 10^-m")


def example_A():
    print("Example A, n = 4: exact five-term decomposition, no parameter")
    n = 4
    t = [[Fr(int(i == j)) for j in range(n)] for i in range(n)] + [[Fr(1, n)] * n]
    terms = [(Fr(1), ti) for ti in t]
    Tlim = T_from_terms(terms, n)
    e = [Fr(1)] * n
    z = [Fr(1), Fr(2), Fr(3), Fr(5)]
    y = [Fr(1), Fr(0), Fr(0), Fr(0)]
    res = construction(terms, n, e, Tlim, z, y)
    oka, okb, okc, okd, oke = res["ok"]
    check(oka and okb and okc and okd and oke, "identities (a)-(e) hold")
    check(res["bpz"] == 0 and res["qze"] == 0, "b p_z = 0 and q_z e = 0, so b' = b and a' = e")
    check(res["G"] == cubic_of_terms(terms, n), "the contraction returns F exactly")


def main():
    example_A()
    example_B()
    print("DONE: every assertion held")


if __name__ == "__main__":
    main()
