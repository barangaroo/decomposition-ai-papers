"""Exact checks for the explicit families used in Theorem B (five-variable cubics).

All arithmetic is rational; every verdict comes from an assert.

  B1  Perazzo cubic P = x u^2 + y u v + z v^2: concise, Hessian determinant identically 0,
      center dimension 5; the five-cube family is polynomial in e, specializes to P,
      and its five linear forms are independent.
  B2  trace cubics of the two non-monogenic local Gorenstein algebras of length 5
      (Hilbert functions (1,3,1) and (1,2,1,1)) computed from multiplication tables;
      both concise with center dimension 5.
  B3  explicit five-cube families specializing to the two trace cubics of B2
      (up to the linear change of variables stated in the paper for (1,3,1)).
  B4  the two three-block families of the square-zero case (secant and tangent pencil),
      checked on one instance each; the general identity is proved in the text.
  B5  illustrative: the two reducible normal forms t*q(Y)+c t^3 and t*q(Y')+t^2 h have
      nonzero Hessian determinant (n = 5 instances; the general argument is in the text).
"""

import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # allow `python3 -I` and runs from any directory
import time
from fractions import Fraction

from exact import (Ring, add, mul, power, scale, lin, gradient_rank, center_dimension,
                   det_poly, diff, subs_zero, drop_var, rank, nullspace)


def shift_out(p, ti, N):
    """Divide by t^N after checking divisibility (i.e. the family has no pole)."""
    assert all(e[ti] >= N for e in p), "pole at parameter = 0"
    return {e[:ti] + (e[ti] - N,) + e[ti + 1:]: c for e, c in p.items()}


def at_zero(p, ti):
    return drop_var(subs_zero(p, ti), ti)


def forms_independent(forms, nvars, ti, tvals=(Fraction(1), Fraction(2, 9))):
    """Rank of the coefficient matrix of linear forms (coefficients polynomial in the parameter)."""
    for tv in tvals:
        mat = []
        for f in forms:
            row = [Fraction(0)] * nvars
            for e, c in f.items():
                assert sum(e[:nvars]) == 1 and all(x == 0 for x in e[nvars:ti])
                k = next(i for i in range(nvars) if e[i])
                row[k] += c * tv ** e[ti]
            mat.append(row)
        assert rank(mat) == len(forms) == nvars
    return True


def B1():
    R = Ring(("x", "y", "z", "u", "v", "e"))
    x, y, z, u, v, eps = R.vars()
    P = add(mul(x, mul(u, u)), mul(y, mul(u, v)), mul(z, mul(v, v)))
    P5 = drop_var(P, 5)
    assert gradient_rank(P5, 5) == 5
    assert center_dimension(P5, 5) == 5
    hess = [[diff(diff(P5, i), j) for j in range(5)] for i in range(5)]
    assert det_poly(hess) == {}, "Hessian determinant of P is not identically zero"
    # five binary forms u + s v with slopes 0..4, their cube dependence, and H_i solving 3 sum c_i L_i^2 H_i = P
    slopes = [0, 1, 2, 3, 4]
    Ls = [add(u, scale(v, s)) for s in slopes]
    cub = [[Fraction(s) ** k for s in slopes] for k in range(4)]  # coefficient rows of (u + s v)^3 up to binomials
    ns = nullspace(cub, 5)
    assert len(ns) == 1
    c = ns[0]
    assert all(ci != 0 for ci in c)
    # unknown H_i = a_i x + b_i y + g_i z: solve the linear system for 15 unknowns; take one solution
    # equations: for each target monomial (u^2,uv,v^2) x (x,y,z): 3 sum_i c_i coeff(L_i^2, mono) * h_i[var]
    sq = [[Fraction(1), 2 * Fraction(s), Fraction(s) ** 2] for s in slopes]  # u^2, uv, v^2 coefficients
    target = {(0, 0): 1, (1, 1): 1, (2, 2): 1}  # (binary monomial index, coefficient variable index)
    rows, rhs = [], []
    for mono in range(3):
        for var in range(3):
            row = [Fraction(0)] * 15
            for i in range(5):
                row[3 * i + var] = 3 * c[i] * sq[i][mono]
            rows.append(row)
            rhs.append(Fraction(target.get((mono, var), 0)))
    aug = [r + [b] for r, b in zip(rows, rhs)]
    sol = solve_particular(aug, 15)
    H = [lin(R, {"x": sol[3 * i], "y": sol[3 * i + 1], "z": sol[3 * i + 2]}) for i in range(5)]
    Lt = [add(L, mul(eps, h)) for L, h in zip(Ls, H)]
    fam = add(*[scale(power(Lt[i], 3), c[i]) for i in range(5)])
    f = shift_out(fam, 5, 1)
    assert at_zero(f, 5) == P5, "Perazzo family does not specialize to P"
    # the forms are independent for generic e (checked at two values) -- this also follows from Lemma 2
    forms_independent(Lt, 5, 5)
    return c


def algebra_trace_cubic(table, dim, socle_index, R, names):
    """lambda0(v^3) for v = sum names[i] * basis_i, where lambda0 = coefficient of basis[socle_index]."""
    coords = [R.var(n) for n in names]
    # v as vector of polynomials
    vvec = coords

    def multiply(p, q):
        out = [{} for _ in range(dim)]
        for i in range(dim):
            if not p[i]:
                continue
            for j in range(dim):
                if not q[j]:
                    continue
                pq = mul(p[i], q[j])
                for k, c in table.get((i, j), {}).items():
                    out[k] = add(out[k], scale(pq, c))
        return out
    v2 = multiply(vvec, vvec)
    v3 = multiply(v2, vvec)
    return v3[socle_index]


def B2():
    # (1,3,1): basis 1, a1, a2, a3, s with a_i a_j = delta_ij s
    t131 = {}
    for i in range(5):
        t131[(0, i)] = {i: 1}
        t131[(i, 0)] = {i: 1}
    for i in (1, 2, 3):
        t131[(i, i)] = {4: 1}
    R1 = Ring(("w", "a1", "a2", "a3", "b"))
    F131 = algebra_trace_cubic(t131, 5, 4, R1, ("w", "a1", "a2", "a3", "b"))
    w, a1, a2, a3, b = R1.vars()
    expect131 = add(scale(mul(mul(w, w), b), 3), scale(mul(w, add(mul(a1, a1), mul(a2, a2), mul(a3, a3))), 3))
    assert F131 == expect131
    # (1,2,1,1): basis 1, x, x^2, x^3, y with xy = 0, y^2 = x^3
    t1211 = {}
    for i in range(5):
        t1211[(0, i)] = {i: 1}
        t1211[(i, 0)] = {i: 1}
    t1211[(1, 1)] = {2: 1}
    t1211[(1, 2)] = {3: 1}
    t1211[(2, 1)] = {3: 1}
    t1211[(4, 4)] = {3: 1}
    R2 = Ring(("w", "a", "c", "b", "e"))
    F1211 = algebra_trace_cubic(t1211, 5, 3, R2, ("w", "a", "c", "b", "e"))
    w, a, c, b, e = R2.vars()
    expect1211 = add(scale(mul(mul(w, w), b), 3), scale(mul(w, mul(a, c)), 6), power(a, 3),
                     scale(mul(w, mul(e, e)), 3))
    assert F1211 == expect1211
    # associativity/commutativity of the two tables (sanity of the algebra models)
    for tab in (t131, t1211):
        for i in range(5):
            for j in range(5):
                assert tab.get((i, j), {}) == tab.get((j, i), {})
                for k in range(5):
                    lhs, rhs = {}, {}
                    for m, cm in tab.get((i, j), {}).items():
                        for n_, cn in tab.get((m, k), {}).items():
                            lhs[n_] = lhs.get(n_, 0) + cm * cn
                    for m, cm in tab.get((j, k), {}).items():
                        for n_, cn in tab.get((i, m), {}).items():
                            rhs[n_] = rhs.get(n_, 0) + cm * cn
                    assert {q: r for q, r in lhs.items() if r} == {q: r for q, r in rhs.items() if r}
    for F in (F131, F1211):
        assert gradient_rank(F, 5) == 5
        assert center_dimension(F, 5) == 5
    return F131, F1211


def B3(F131, F1211, s=None):
    # (1,2,1,1): points (e^2 s^2, e^3 s^3), weights nu_j e^-6, s = (1,2,3,4,-12/25)
    if s is None:
        s = [Fraction(1), Fraction(2), Fraction(3), Fraction(4), Fraction(-12, 25)]
    exps = [0, 2, 3, 4, 5]
    A = [[sj ** k for sj in s] for k in exps]
    ns = nullspace(A, 5)
    assert len(ns) == 1, "moment system does not have a one-dimensional kernel"
    nu = ns[0]
    norm = sum(nj * sj ** 6 for nj, sj in zip(nu, s))
    assert norm != 0
    nu = [nj / norm for nj in nu]
    assert all(nj != 0 for nj in nu)
    R = Ring(("w", "a", "c", "b", "e", "t"))
    w, a, c, b, e, t = R.vars()
    forms = []
    for sj in s:
        # evaluation of w + a x + c x^2 + b x^3 + e y at (x, y) = (t^2 s^2, t^3 s^3)
        X = scale(power(t, 2), sj ** 2)
        Y = scale(power(t, 3), sj ** 3)
        forms.append(add(w, mul(a, X), mul(c, power(X, 2)), mul(b, power(X, 3)), mul(e, Y)))
    fam = add(*[scale(power(L, 3), nj) for L, nj in zip(forms, nu)])
    f = shift_out(fam, 5, 6)
    assert at_zero(f, 5) == F1211, "(1,2,1,1) family does not specialize to the trace cubic"
    forms_independent(forms, 5, 5)

    # (1,3,1): L_j = w + t (v_j . a) + t^2 beta_j b with points v_j in Q^3
    pts = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    rows = [[Fraction(1)] * 5] + [[Fraction(p[k]) for p in pts] for k in range(3)]
    ns = nullspace(rows, 5)
    assert len(ns) == 1
    cw = ns[0]
    assert all(ci != 0 for ci in cw)
    M = [[sum(cw[j] * pts[j][k] * pts[j][l] for j in range(5)) for l in range(3)] for k in range(3)]
    assert rank(M) == 3, "second-moment matrix is singular"
    beta = [Fraction(0)] * 5
    beta[0] = 1 / cw[0]  # sum c_j beta_j = 1
    R1 = Ring(("w", "a1", "a2", "a3", "b", "t"))
    w, a1, a2, a3, b, t = R1.vars()
    avec = [a1, a2, a3]
    forms = []
    for j, p in enumerate(pts):
        lin_a = add(*[scale(avec[k], p[k]) for k in range(3)]) if any(p) else {}
        forms.append(add(w, mul(t, lin_a), scale(mul(power(t, 2), b), beta[j])))
    fam = add(*[scale(power(L, 3), cw[j]) for j, L in enumerate(forms)])
    f = shift_out(fam, 5, 2)
    quad = add(*[scale(mul(avec[k], avec[l]), M[k][l]) for k in range(3) for l in range(3)])
    expect = add(scale(mul(mul(w, w), b), 3), scale(mul(w, quad), 3))
    assert at_zero(f, 5) == drop_var(subs_zero(expect, 5), 5), "(1,3,1) family does not specialize correctly"
    forms_independent(forms, 5, 5)
    return nu, cw, M


def B4():
    # variables x1, x2 (on U), y1, y2 (on Y), z; parameter s
    R = Ring(("x1", "x2", "y1", "y2", "z", "s"))
    x1, x2, y1, y2, z, s = R.vars()
    D = add(power(y1, 3), mul(y2, mul(z, z)), power(z, 3), mul(y1, mul(y2, z)))  # an arbitrary sample D(Y, z)
    # secant pencil: F = x1 y1^2 + x2 y2^2 + D; family with t = s
    F = add(mul(x1, mul(y1, y1)), mul(x2, mul(y2, y2)), D)
    L = [y1, y2]
    X = [x1, x2]
    t = s
    fam = add(*[add(power(add(L[i], mul(t, X[i])), 3), scale(power(L[i], 3), -1)) for i in range(2)])
    fam = add(fam, scale(mul(t, D), 3))      # 3t * f_t
    f = shift_out(fam, 5, 1)
    f = scale(f, Fraction(1, 3))
    assert at_zero(f, 5) == drop_var(subs_zero(F, 5), 5)
    forms_independent([add(L[0], mul(t, X[0])), add(L[1], mul(t, X[1])), y1, y2, z], 5, 5)
    # tangent pencil: F = x1 y1^2 + x2 y1 y2 + D; L1 = y1, L2 = y1 + s y2,
    # X1 = x1 - x2/(2s), X2 = x2/(2s), t = s^3.  Multiply through by 2s so all coefficients are polynomial.
    F = add(mul(x1, mul(y1, y1)), mul(x2, mul(y1, y2)), D)
    Ls = [y1, add(y1, mul(s, y2))]
    twoS_X = [add(scale(mul(s, x1), 2), scale(x2, -1)), x2]     # 2s * X_i
    t = power(s, 3)
    # 3t * (2s)^3 * f = sum_i [ (2s L_i + t (2s X_i))^3 - (2s L_i)^3 ] + 3 t (2s)^3 D
    twos = scale(s, 2)
    fam = {}
    for Li, Xi in zip(Ls, twoS_X):
        Lsc = mul(twos, Li)
        fam = add(fam, power(add(Lsc, mul(t, Xi)), 3), scale(power(Lsc, 3), -1))
    fam = add(fam, scale(mul(t, mul(power(twos, 3), D)), 3))
    # divide by 3 t (2s)^3 = 24 s^6
    f = scale(shift_out(fam, 5, 6), Fraction(1, 24))
    assert at_zero(f, 5) == drop_var(subs_zero(F, 5), 5)
    lines = [add(mul(twos, Li), mul(t, Xi)) for Li, Xi in zip(Ls, twoS_X)]
    forms_independent(lines + [y1, y2, z], 5, 5)
    return True


def B5():
    R = Ring(("t", "p", "q", "r", "h"))
    t, p, q, r, h = R.vars()
    qY = add(mul(p, p), mul(q, q), mul(r, r), mul(h, h))
    F1 = add(mul(t, qY), scale(power(t, 3), 2))
    qY2 = add(mul(p, p), mul(q, q), mul(r, r))
    F2 = add(mul(t, qY2), mul(mul(t, t), h))
    for F in (F1, F2):
        hess = [[diff(diff(F, i), j) for j in range(5)] for i in range(5)]
        assert det_poly(hess) != {}
    return True


def solve_particular(aug, n):
    """One rational solution of an augmented system [A | b] (asserting consistency)."""
    m = [[Fraction(x) for x in r] for r in aug]
    pivots = []
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, len(m)) if m[i][col] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][col]
        m[r] = [x / pv for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][col] != 0:
                f = m[i][col]
                m[i] = [a - f * b for a, b in zip(m[i], m[r])]
        pivots.append(col)
        r += 1
    for i in range(r, len(m)):
        assert m[i][n] == 0, "inconsistent system"
    sol = [Fraction(0)] * n
    for i, col in enumerate(pivots):
        sol[col] = m[i][n]
    # check
    for row in aug:
        assert sum(Fraction(a) * b for a, b in zip(row[:n], sol)) == Fraction(row[n])
    return sol


def main():
    t0 = time.time()
    c = B1()
    print(f"B1 Perazzo cubic: concise, Hessian identically 0, center dimension 5; five-cube family checked; weights {[str(q) for q in c]}")
    F131, F1211 = B2()
    print("B2 trace cubics: (1,3,1) -> 3w^2b + 3w(a1^2+a2^2+a3^2); (1,2,1,1) -> 3w^2b + 6wac + a^3 + 3we^2; both concise, center dimension 5")
    nu, cw, M = B3(F131, F1211)
    print(f"B3 (1,2,1,1) family: weights nu = {[str(q) for q in nu]} (times t^-6)")
    print(f"   (1,3,1) family: weights {[str(q) for q in cw]}, second-moment matrix {[[str(q) for q in r] for r in M]} (nonsingular)")
    B4()
    print("B4 square-zero case: secant and tangent three-block families checked on one instance each")
    B5()
    print("B5 illustrative: reducible normal forms have nonzero Hessian determinant (n = 5 instances)")
    print(f"ALL ASSERTIONS HELD ({time.time() - t0:.2f} s)")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O: assertions are required.")
    main()
