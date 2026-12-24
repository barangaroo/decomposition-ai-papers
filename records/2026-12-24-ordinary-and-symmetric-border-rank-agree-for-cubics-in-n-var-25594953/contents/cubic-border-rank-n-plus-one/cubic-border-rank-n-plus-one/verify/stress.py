#!/usr/bin/env python3
"""Stress tests: try to break the checks of verify_noncommuting.py and verify_border_examples.py.

1. Independent recomputation for Example B: the polarization, the polars, the operators L_x and
   the commutator two-forms are recomputed from values of F by finite differences (no
   derivatives); the common factor dz is recomputed by testing that every two-form vanishes on
   the hyperplane z = 0 and that no other covector works.
2. Independent recomputation of the contraction of Step 6: at s = 10^-3 the value
   (b', 0) D_x^3 (a', 0)^T is computed at 20 rational points by matrix powers of the
   diagonal matrices in the original basis and compared with the cubic of verify_noncommuting.py;
   the limit value b L_x^3 e is compared with F(x) at the same points.
3. Step 0 on a base case: for x1^3 + x2^3 + x3^3 + x4^3 with its four-term decomposition the
   normalized slices commute, and so do the limiting operators L_x.
4. Mutation tests, each of which must be rejected (counted).
5. Every program refuses python -O.
Standard library only; exact rational arithmetic.
"""
import subprocess
import sys
import os
if not __debug__:
    raise SystemExit("Run without -O: verification requires assertions")
from fractions import Fraction as Fr
from exact import Poly, matmul, inverse, det, rank, nullspace, check
import verify_noncommuting as vn

HERE = os.path.dirname(os.path.abspath(__file__))
n = 4
X1, X2, X3, Z = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
SIG = [Fr(1), Fr(1), Fr(1), Fr(0)]


def Fval(v, a1=1):
    s = v[0] + v[1] + v[2]
    return a1 * v[0] ** 3 + v[1] ** 3 + v[2] ** 3 + v[3] ** 2 * s


def add(*vs):
    return [sum(c) for c in zip(*vs)]


def polar_fd(x, u, w):
    """T(x,u,w) for the cubic F, by the polarization formula (finite differences)."""
    return (Fval(add(x, u, w)) - Fval(add(x, u)) - Fval(add(x, w)) - Fval(add(u, w))
            + Fval(x) + Fval(u) + Fval(w)) / 6


def family(s, a1=1, wz=None):
    wz = -1 / (3 * s) if wz is None else wz
    return [(Fr(a1), X1), (Fr(1), X2), (Fr(1), X3),
            (1 / (3 * s), [Z[j] + s * SIG[j] for j in range(n)]), (wz, Z)]


def Tlim_B():
    basis = [X1, X2, X3, Z]
    return [[[polar_fd(basis[a], basis[b], basis[c]) for c in range(n)] for b in range(n)] for a in range(n)]


def part1():
    print("1. Example B recomputed by finite differences")
    T = Tlim_B()
    Tref = vn.T_from_terms([(Fr(1), X1), (Fr(1), X2), (Fr(1), X3)], n)
    for a in range(n):
        for b in range(n):
            for c in range(n):
                Tref[a][b][c] += Fr(1, 3) * (Z[a] * Z[b] * SIG[c] + Z[a] * SIG[b] * Z[c] + SIG[a] * Z[b] * Z[c])
    check(T == Tref, "finite-difference polarization agrees with the tensor used by verify_noncommuting.py")
    e = [Fr(1), Fr(1), Fr(1), Fr(0)]
    B = vn.polar(T, e)
    check(det(B) == 1, "polar at (1,1,1,0) has determinant 1")
    Bi = inverse(B)
    basis = [X1, X2, X3, Z]
    L = [matmul(Bi, vn.polar(T, x)) for x in basis]
    forms = []
    for i in range(n):
        for j in range(i + 1, n):
            C = vn.comm(L[i], L[j])
            forms.append([[sum(C[k][u] * B[k][w] for k in range(n)) for w in range(n)] for u in range(n)])
    check(any(any(v != 0 for r in f for v in r) for f in forms), "some commutator two-form is nonzero")
    H = [X1, X2, X3]
    check(all(sum(h1[u] * f[u][w] * h2[w] for u in range(n) for w in range(n)) == 0 for f in forms for h1 in H for h2 in H),
          "every two-form vanishes on the hyperplane z = 0, so dz is a common linear factor")
    # no other covector: l is a common factor iff every form vanishes on ker(l) x ker(l);
    # test the covectors dx1, dx2, dx3, dx1+dz: each fails
    def vanishes_on_kernel(l):
        K = nullspace([l])
        return all(sum(k1[u] * f[u][w] * k2[w] for u in range(n) for w in range(n)) == 0 for f in forms for k1 in K for k2 in K)
    others = [X1, X2, X3, [Fr(1), Fr(0), Fr(0), Fr(1)], [Fr(1), Fr(1), Fr(1), Fr(0)]]
    check(all(not vanishes_on_kernel(l) for l in others), "five other covectors are not common factors")
    return T


def part2(T):
    print("2. Step 6 recomputed from the products at s = 10^-3")
    s = Fr(1, 1000)
    terms = family(s)
    e = [Fr(1)] * n
    z = [Fr(1), Fr(2), Fr(3), Fr(5)]
    y = X1
    res = vn.construction(terms, n, e, T, z, y, verbose=False)
    check(all(res["ok"]), "construction identities hold")
    G = res["G"]
    # direct: rebuild delta, P, Q, k, b', a' independently and evaluate with matrix powers
    N = len(terms)
    lev = [vn.ev(l, e) for _, l in terms]
    delta = [[li / c for li in l] for (_, l), c in zip(terms, lev)]
    Bcal = [[terms[i][0] * lev[i] * terms[i][1][r] for i in range(N)] for r in range(n)]
    Q = [list(l) for _, l in terms]
    P = matmul(inverse(matmul(Bcal, Q)), Bcal)
    k = nullspace(P)[0]
    S = [Q[i] + [k[i]] for i in range(N)]
    Si = inverse(S)
    dz = [vn.ev(d, z) for d in delta]
    pz = [sum(P[r][i] * dz[i] * k[i] for i in range(N)) for r in range(n)]
    qz = [sum(Si[n][i] * dz[i] * Q[i][c] for i in range(N)) for c in range(n)]
    B = vn.polar(T, e)
    b = [sum(e[a] * B[a][c] for a in range(n)) for c in range(n)]
    bp = sum(b[r] * pz[r] for r in range(n))
    b1 = [b[r] - bp / sum(t * t for t in pz) * pz[r] for r in range(n)]
    qe = sum(qz[c] * e[c] for c in range(n))
    a1 = [e[c] - qe / sum(t * t for t in qz) * qz[c] for c in range(n)]
    pts = [[Fr((7 * i + 3 * j) % 11 - 5, 1 + (i + j) % 4) for j in range(n)] for i in range(20)]
    Bi = inverse(B)
    agree = True
    limit_ok = True
    for x in pts:
        D = [[Fr(0)] * N for _ in range(N)]
        for i in range(N):
            D[i][i] = vn.ev(delta[i], x)
        Dx = matmul(matmul(Si, D), S)
        D3 = matmul(matmul(Dx, Dx), Dx)
        val = sum(b1[r] * D3[r][c] * a1[c] for r in range(n) for c in range(n))
        agree = agree and (val == G.subs_point(x))
        Lx = matmul(Bi, vn.polar(T, x))
        v = [[t] for t in e]
        for _ in range(3):
            v = matmul(Lx, v)
        limit_ok = limit_ok and (sum(b[r] * v[r][0] for r in range(n)) == Fval(x))
    check(agree, "matrix-power evaluation equals the polynomial of verify_noncommuting.py at 20 points")
    check(limit_ok, "b L_x^3 e = F(x) at the same 20 points")


def part3():
    print("3. Step 0 on x1^3 + x2^3 + x3^3 + x4^3")
    terms = [(Fr(1), l) for l in (X1, X2, X3, Z)]
    T = vn.T_from_terms(terms, n)
    e = [Fr(1), Fr(2), Fr(3), Fr(4)]
    lev = [vn.ev(l, e) for _, l in terms]
    delta = [[li / c for li in l] for (_, l), c in zip(terms, lev)]
    Bcal = [[lev[i] * terms[i][1][r] for i in range(4)] for r in range(n)]
    Q = [list(l) for _, l in terms]
    P = matmul(inverse(matmul(Bcal, Q)), Bcal)
    I4 = [[Fr(int(i == j)) for j in range(4)] for i in range(4)]
    check(matmul(P, Q) == I4 and matmul(Q, P) == I4, "PQ = QP = I for four terms")
    Ms = []
    for x in (X1, X2, X3, Z):
        D = [vn.ev(d, x) for d in delta]
        Ms.append([[sum(P[r][i] * D[i] * Q[i][c] for i in range(4)) for c in range(n)] for r in range(n)])
    zero = [[Fr(0)] * n for _ in range(n)]
    check(all(vn.comm(Ms[i], Ms[j]) == zero for i in range(4) for j in range(4)), "the normalized slices commute")
    Bi = inverse(vn.polar(T, e))
    Ls = [matmul(Bi, vn.polar(T, x)) for x in (X1, X2, X3, Z)]
    check(all(vn.comm(Ls[i], Ls[j]) == zero for i in range(4) for j in range(4)), "the operators L_x commute")


def rejected(fn):
    try:
        fn()
    except (AssertionError, ZeroDivisionError, StopIteration, IndexError):
        return True
    return False


def converges(terms_of_s, T, Fpoly, e):
    z = [Fr(1), Fr(2), Fr(3), Fr(5)]
    errs = []
    for m in range(1, 5):
        s = Fr(1, 10 ** m)
        res = vn.construction(terms_of_s(s), n, e, T, z, X1, verbose=False)
        if not all(res["ok"]):
            raise AssertionError("identity failed")
        errs.append(vn.max_coeff(res["G"] - Fpoly))
    if not all(errs[i] < 3 * Fr(1, 10 ** (i + 1)) for i in range(len(errs))):
        raise AssertionError("no convergence at rate 3s")


def part4(T):
    print("4. Mutation tests")
    v = [Poly.var(n, j) for j in range(n)]
    Fpoly = v[0] ** 3 + v[1] ** 3 + v[2] ** 3 + v[3] * v[3] * (v[0] + v[1] + v[2])
    e = [Fr(1)] * n
    converges(family, T, Fpoly, e)
    print("  ok: control: the unmutated family passes the convergence test")
    results = []
    # M1: wrong weight on z^3
    results.append(("weight of z^3 changed by 1%", rejected(lambda: converges(lambda s: family(s, wz=-Fr(101, 100) / (3 * s)), T, Fpoly, e))))
    # M2: wrong target cubic (coefficient of x1^3 doubled)
    F2 = Fpoly + v[0] ** 3
    results.append(("target coefficient of x1^3 doubled", rejected(lambda: converges(family, T, F2, e))))
    # M3: sign flipped in identity (eq:comm)
    def m3():
        # recompute the identity with the wrong sign
        lev = [vn.ev(l, e) for _, l in family(Fr(1, 100))]
        terms = family(Fr(1, 100))
        delta = [[li / c for li in l] for (_, l), c in zip(terms, lev)]
        Bcal = [[terms[i][0] * lev[i] * terms[i][1][r] for i in range(5)] for r in range(n)]
        Q = [list(l) for _, l in terms]
        P = matmul(inverse(matmul(Bcal, Q)), Bcal)
        k = nullspace(P)[0]
        Si = inverse([Q[i] + [k[i]] for i in range(5)])
        blk = []
        for x in (X1, X2):
            d = [vn.ev(t, x) for t in delta]
            M = [[sum(P[r][i] * d[i] * Q[i][c] for i in range(5)) for c in range(n)] for r in range(n)]
            p = [sum(P[r][i] * d[i] * k[i] for i in range(5)) for r in range(n)]
            q = [sum(Si[n][i] * d[i] * Q[i][c] for i in range(5)) for c in range(n)]
            blk.append((M, p, q))
        (M1, p1, q1), (M2, p2, q2) = blk
        C = vn.comm(M1, M2)
        W = [[p1[r] * q2[c] - p2[r] * q1[c] for c in range(n)] for r in range(n)]
        if C != W:
            raise AssertionError("wrong-sign identity rejected")
    results.append(("sign of the commutator identity flipped", rejected(m3)))
    # M4: corrections dropped
    def m4():
        res = vn.construction(family(Fr(1, 100)), n, e, T, [Fr(1), Fr(2), Fr(3), Fr(5)], X1, mutate=True, verbose=False)
        if not res["ok"][3]:
            raise AssertionError("uncorrected vectors rejected")
    results.append(("corrections b' -> b, a' -> e", rejected(m4)))
    # M5: reference point with singular polar
    def m5():
        B = vn.polar(T, [Fr(0), Fr(0), Fr(0), Fr(1)])
        check(det(B) != 0, "polar nonsingular")
    results.append(("reference point (0,0,0,1) with singular polar", rejected(m5)))
    # M6: reference point where a limiting linear form vanishes
    def m6():
        vn.construction(family(Fr(1, 100)), n, [Fr(1), Fr(1), Fr(1), Fr(0)], T, [Fr(1), Fr(2), Fr(3), Fr(5)], X1, verbose=True)
    results.append(("reference point (1,1,1,0) where the form z vanishes", rejected(m6)))
    # M7-M9: the three programs with --mutate
    for prog in ("verify_noncommuting.py", "verify_border_examples.py", "verify_singular_hessian.py"):
        r = subprocess.run([sys.executable, "-B", os.path.join(HERE, prog), "--mutate"], capture_output=True, text=True, cwd=HERE)
        results.append(("%s --mutate" % prog, r.returncode != 0 and "AssertionError" in r.stderr))
    for name, ok in results:
        check(ok, "mutation rejected: " + name)
    return len(results)


def part5():
    print("5. Refusal of python -O")
    for prog in ("verify_noncommuting.py", "verify_border_examples.py", "verify_singular_hessian.py", "stress.py"):
        r = subprocess.run([sys.executable, "-B", "-O", os.path.join(HERE, prog)], capture_output=True, text=True, cwd=HERE)
        check(r.returncode != 0 and "Run without -O" in (r.stderr + r.stdout), "%s refuses python -O" % prog)


def main():
    T = part1()
    part2(T)
    part3()
    k = part4(T)
    part5()
    print("stress: all assertions held; independent recomputations agree; %d mutations rejected." % k)


if __name__ == "__main__":
    main()
