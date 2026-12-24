#!/usr/bin/env python3
"""Exact checks for the singular-Hessian constructions (paper, Section 5).

Checks, all in exact rational arithmetic:
 1. Terracini: the differential of (l_1..l_4) -> sum l_i^3 on ternary forms has rank 10,
    and of (l_1..l_5) -> sum l_i^3 on quaternary forms has rank 20, at explicit rational
    points. Hence every ternary cubic has symmetric border rank <= 4 and every quaternary
    cubic has symmetric border rank <= 5.
 2. The five-term Perazzo degeneration with L_1 = u, L_2 = v: the unique dependence among
    the cubes of u, v, u+v, u+2v, u-v has no zero coefficient, the H_i solve
    3 sum c_i L_i^2 H_i = P, and the eps-expansion of the displayed 8-term expression
    (7 variables) and 7-term expression (6 variables) equals F + O(eps), exactly.
 3. The absorption step: for an explicit D(a,b,u,v) the shifted Perazzo part plus
    g + u q1 + v q2 reproduces P + D exactly.
 4. The four-square construction for sum x_i C_i(y) + D(y): four squares at the base points of
    the pencil <y1^2-y3^2, y2^2-y3^2> are independent and apolar to the pencil, and the
    5-block degeneration expands to F + O(eps).
Run with --mutate to corrupt one dependence coefficient; the script must then fail.
"""
if not __debug__:
    raise SystemExit("Run without -O: verification requires assertions")
import sys
from fractions import Fraction as F
from exact import Poly, linear_form, monomials, coeff_vector, rank, nullspace, solve, check

MUTATE = "--mutate" in sys.argv


def terracini(nvars, points):
    rows = []
    mons = monomials(nvars, 3)
    for p in points:
        l = linear_form(nvars, p)
        for j in range(nvars):
            rows.append(coeff_vector(l * l * Poly.var(nvars, j), mons))
    return rank(rows), len(mons)


def eps_expansion_ok(Gtimes_eps, Ftarget, eps_index):
    """Gtimes_eps = eps * G. Require: no eps^0 term, eps^1 coefficient == F."""
    c0 = Gtimes_eps.coeff_in(eps_index, 0)
    c1 = Gtimes_eps.coeff_in(eps_index, 1)
    return c0.is_zero() and (c1 - Ftarget).is_zero()


def main():
    print("1. Terracini ranks")
    r3, d3 = terracini(3, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)])
    check(r3 == d3 == 10, "four ternary cubes: differential rank %d of %d" % (r3, d3))
    r4, d4 = terracini(4, [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1), (1, 2, 3, 5)])
    check(r4 == d4 == 20, "five quaternary cubes: differential rank %d of %d" % (r4, d4))

    # variables: x y z u v a b eps
    n = 8
    x, y, z, u, v, a, b, eps = [Poly.var(n, i) for i in range(n)]
    P = x * u * u + y * u * v + z * v * v

    print("2. Five-term Perazzo degeneration")
    Ls = [(1, 0), (0, 1), (1, 1), (1, 2), (1, -1)]  # coefficients of (u, v)
    L = [u * s + v * t for (s, t) in Ls]
    binmons = [m for m in monomials(n, 3) if all(m[i] == 0 for i in (0, 1, 2, 5, 6, 7))]
    M = [[row[j] for row in [coeff_vector(Li ** 3, binmons) for Li in L]] for j in range(len(binmons))]
    ker = nullspace(M)
    check(len(ker) == 1, "the five binary cubes have a one-dimensional space of dependences")
    c = ker[0]
    check(all(ci != 0 for ci in c), "every dependence coefficient is nonzero: %s" % [str(ci) for ci in c])
    if MUTATE:
        c = list(c)
        c[4] = c[4] + 1
        print("  MUTATION: changed c_5")
    # unknown H_i = h_i0 x + h_i1 y + h_i2 z ; solve 3 sum c_i L_i^2 H_i = P
    mons3 = monomials(n, 3)
    cols = []
    for i in range(5):
        for j, w in enumerate((x, y, z)):
            cols.append(coeff_vector(L[i] * L[i] * w * (3 * c[i]), mons3))
    A = [[col[k] for col in cols] for k in range(len(mons3))]
    sol = solve(A, coeff_vector(P, mons3))
    H = [x * sol[3 * i] + y * sol[3 * i + 1] + z * sol[3 * i + 2] for i in range(5)]
    S = Poly(n)
    for i in range(5):
        S = S + L[i] * L[i] * H[i] * (3 * c[i])
    check(S == P, "3 sum c_i L_i^2 H_i = P")
    Lsum = Poly(n)
    for i in range(5):
        Lsum = Lsum + (L[i] ** 3) * c[i]
    check(Lsum.is_zero(), "sum c_i L_i^3 = 0")

    # seven variables: F = P + g(a,b) + u q1(a,b) + v q2(a,b)
    g = a ** 3 * F(2) - a * a * b * F(3, 2) + b ** 3 * F(5)
    q1 = a * a * F(7) + a * b * F(-1, 3) + b * b * F(4)
    q2 = a * a * F(-2) + a * b * F(9) + b * b * F(1, 5)
    F7 = P + g + u * q1 + v * q2
    w1 = u + eps * H[0]
    w2 = v + eps * H[1]
    # eps * (quaternary block) where block = c1/eps w1^3 + c2/eps w2^3 + g + w1 q1 + w2 q2
    block_eps = (w1 ** 3) * c[0] + (w2 ** 3) * c[1] + eps * (g + w1 * q1 + w2 * q2)
    rest_eps = Poly(n)
    for i in range(2, 5):
        rest_eps = rest_eps + ((L[i] + eps * H[i]) ** 3) * c[i]
    check(eps_expansion_ok(block_eps + rest_eps, F7, 7),
          "7 variables: 3 cubes + one cubic in span(a,b,w1,w2) = P + g + u q1 + v q2 + O(eps)")

    # six variables: F = P + alpha a^3 + u beta a^2 + v gamma a^2 (b unused)
    F6 = P + a ** 3 * F(3) + u * a * a * F(-4) + v * a * a * F(11, 7)
    block6 = (w1 ** 3) * c[0] + (w2 ** 3) * c[1] + eps * (a ** 3 * F(3) + w1 * a * a * F(-4) + w2 * a * a * F(11, 7))
    check(eps_expansion_ok(block6 + rest_eps, F6, 7),
          "6 variables: 3 cubes + one cubic in span(a,w1,w2) = P + alpha a^3 + u beta a^2 + v gamma a^2 + O(eps)")

    print("3. Absorption of terms of degree >= 2 in (u, v)")
    D = (a ** 3 * F(1) + a * a * b * F(2) + b ** 3 * F(-1) + u * a * b * F(3) + v * a * a * F(-5)
         + u * u * a * F(2) + u * v * b * F(7) + v * v * u * F(-3) + u ** 3 * F(4) + v ** 3 * F(1, 2))
    # split D: terms with (deg_u + deg_v) >= 2 go into shifts of x, y, z
    alpha, beta, gamma, low = Poly(n), Poly(n), Poly(n), Poly(n)
    for k, val in D.c.items():
        mono = Poly(n, {k: val})
        du, dv = k[3], k[4]
        if du + dv >= 2:
            if du >= 2:
                kk = list(k); kk[3] -= 2; alpha = alpha + Poly(n, {tuple(kk): val})
            elif du == 1 and dv == 1:
                kk = list(k); kk[3] -= 1; kk[4] -= 1; beta = beta + Poly(n, {tuple(kk): val})
            else:
                kk = list(k); kk[4] -= 2; gamma = gamma + Poly(n, {tuple(kk): val})
        else:
            low = low + mono
    for p_ in (alpha, beta, gamma):
        check(all(k[0] == k[1] == k[2] == 0 for k in p_.c), "shift involves only a, b, u, v (invertible change of x, y, z)")
    shifted = (x + alpha) * u * u + (y + beta) * u * v + (z + gamma) * v * v
    check(shifted + low == P + D, "P + D = P(x+alpha, y+beta, z+gamma) + [part of D of degree <= 1 in u, v]")
    check(all(k[3] + k[4] <= 1 for k in low.c), "remaining part has the shape g(a,b) + u q1 + v q2")

    print("4. Four squares for sum x_i C_i(y) + D(y)")
    # variables x0..x3, y1 y2 y3, eps
    m = 8
    X = [Poly.var(m, i) for i in range(4)]
    Y = [Poly.var(m, 4 + i) for i in range(3)]
    e2 = Poly.var(m, 7)
    pts = [(1, 1, 1), (1, -1, 1), (-1, 1, 1), (-1, -1, 1)]
    lp = [Y[0] * p[0] + Y[1] * p[1] + Y[2] * p[2] for p in pts]
    qmons = [mm for mm in monomials(m, 2) if all(mm[i] == 0 for i in (0, 1, 2, 3, 7))]
    sq = [coeff_vector(l * l, qmons) for l in lp]
    check(rank(sq) == 4, "the four squares are linearly independent")
    # apolarity: a conic C (as a polynomial in the dual variables) pairs with l^2 as C(p)
    pencil = [lambda p: p[0] ** 2 - p[2] ** 2, lambda p: p[1] ** 2 - p[2] ** 2]
    check(all(Cq(p) == 0 for Cq in pencil for p in pts), "the four squares are apolar to the pencil <y1^2-y3^2, y2^2-y3^2>")
    Dy = Y[0] ** 3 * F(2) + Y[0] * Y[1] * Y[2] * F(-3) + Y[2] ** 3 * F(1, 4) + Y[1] * Y[1] * Y[0]
    Mj = [X[0], X[1] + X[2], X[2] - X[3] * F(2), X[3] + X[0]]
    Fb = Dy
    for j in range(4):
        Fb = Fb + Mj[j] * lp[j] * lp[j]
    G_eps = Poly(m)
    for j in range(4):
        G_eps = G_eps + ((lp[j] + e2 * Mj[j]) ** 3) * F(1, 3)
    # ternary block times eps: eps*D - sum l_j^3/3
    tern = e2 * Dy
    for j in range(4):
        tern = tern - (lp[j] ** 3) * F(1, 3)
    check(eps_expansion_ok(G_eps + tern, Fb, 7),
          "4 cubes + one ternary cubic in y = sum M_j l_j^2 + D(y) + O(eps)")
    print("DONE: every assertion held")


if __name__ == "__main__":
    main()
