#!/usr/bin/env python3
"""Third, definition-level check for the note
"Trace-preserving PPT channels in dimensions 17 and 16 whose squares are not entanglement breaking".

Written separately from verifier_v1_py.py / verifier_v2_cpp.cpp.  Everything is built by applying the
maps of the paper to matrix units, exactly as they are defined there.  Integers and fractions only.

Checks (numbers refer to the paper):
  (a) the pencil identities M_i^T M_j = M_j^T M_i and M_0^T M_0 = 36 I               [Sec. 2]
  (b) Psi_1 : M_10 -> M_6 and Psi_2 : M_6 -> M_10 are CP and PPT                      [Lemma 2]
  (c) Zt = J(Psi_2 o Psi_1): entry (0,0) and trace                                    [Lemma 2]
  (d) Theta_17 built from formula (4): trace preserving, CP, PPT,
      rational Choi matrix, corner identity for Theta_17 o Theta_17                   [Theorem 4]
  (e) A_2 = Psi_2^dagger(I) > 0 and At_1 = Psi_1^dagger(A_2) > 0                      [Theorem 6]
"""
import itertools
import sys
from fractions import Fraction as Fr

M = [
    [[6, 0, 0, 0], [0, 6, 0, 0], [0, 0, 6, 0], [0, 0, 0, 6], [0, 0, 0, 0], [0, 0, 0, 0]],
    [[-12, 0, 0, 0], [0, -6, 0, 0], [0, 0, 6, 0], [0, 0, 0, 12], [-6, 0, 6, 6], [-6, -6, 6, 0]],
    [[0, 6, -2, 0], [6, 6, 0, 2], [-2, 0, 10, 0], [0, 2, 0, 24], [0, 0, 0, 6], [0, -6, 6, -6]],
    [[0, 0, -4, -3], [0, -2, -3, -4], [-4, -3, 11, 6], [-3, -4, 6, 25], [6, 6, 0, 0], [0, -6, 6, 6]],
]


def zeros(n, m):
    return [[0] * m for _ in range(n)]


def mul(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in bt] for row in a]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def transpose(a):
    return [list(r) for r in zip(*a)]


def unit(n, i, j):
    e = zeros(n, n)
    e[i][j] = 1
    return e


def psd(mat, strict=False):
    """Exact test of positive semidefiniteness (or definiteness) by symmetric elimination."""
    n = len(mat)
    a = [[Fr(x) for x in row] for row in mat]
    for i in range(n):
        for j in range(n):
            if a[i][j] != a[j][i]:
                return False
    for k in range(n):
        p = a[k][k]
        if p < 0:
            return False
        if p == 0:
            if strict or any(a[k][j] != 0 for j in range(k, n)):
                return False
            continue
        for i in range(k + 1, n):
            if a[i][k] != 0:
                f = a[i][k] / p
                for j in range(k + 1, n):
                    a[i][j] -= f * a[k][j]
                a[i][k] = 0
    return True


def psd_by_components(mat):
    """PSD test for a large sparse symmetric matrix: split into connected components first."""
    n = len(mat)
    seen = [False] * n
    sizes = []
    for s in range(n):
        if seen[s]:
            continue
        comp, stack = [], [s]
        seen[s] = True
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in range(n):
                if not seen[v] and (mat[u][v] != 0 or mat[v][u] != 0):
                    seen[v] = True
                    stack.append(v)
        comp.sort()
        if len(comp) == 1 and mat[comp[0]][comp[0]] == 0:
            continue
        if not psd([[mat[u][v] for v in comp] for u in comp]):
            return False, sizes
        sizes.append(len(comp))
    return True, sorted(sizes, reverse=True)


def choi(apply, a, b):
    """J(F) = sum_ij E_ij (x) F(E_ij) for F : M_a -> M_b; index (i*b+k, j*b+l)."""
    j_mat = zeros(a * b, a * b)
    for i in range(a):
        for j in range(a):
            out = apply(unit(a, i, j))
            for k in range(b):
                for l in range(b):
                    j_mat[i * b + k][j * b + l] = out[k][l]
    return j_mat


def out_transpose(j_mat, a, b):
    """Choi matrix of T_b o F."""
    r = zeros(a * b, a * b)
    for i in range(a):
        for j in range(a):
            for k in range(b):
                for l in range(b):
                    r[i * b + k][j * b + l] = j_mat[i * b + l][j * b + k]
    return r


def main():
    ok = True

    def report(name, cond):
        nonlocal ok
        print(("[PASS] " if cond else "[FAIL] ") + name)
        ok = ok and cond

    # (a) pencil identities
    mtm = [[mul(transpose(M[i]), M[j]) for j in range(4)] for i in range(4)]
    report("(a) M_i^T M_j = M_j^T M_i for all i, j, and M_0^T M_0 = 36 I",
           all(mtm[i][j] == mtm[j][i] for i in range(4) for j in range(4))
           and mtm[0][0] == [[36 if a == b else 0 for b in range(4)] for a in range(4)])

    # L(E_ij) = M_i^T M_j, extended linearly;  (L (x) L) on 16 x 16 matrices
    sym = [(i, j) for i in range(4) for j in range(i, 4)]
    asym = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    ut = zeros(16, 10)                      # U~
    for c, (i, j) in enumerate(sym):
        ut[i * 4 + j][c] += 1
        if i != j:
            ut[j * 4 + i][c] += 1
    vt = zeros(16, 6)                       # V~
    for c, (i, j) in enumerate(asym):
        vt[i * 4 + j][c] = 1
        vt[j * 4 + i][c] = -1
    kmat = zeros(6, 6)                      # K e_ij = eps_ijkl e_kl
    for c, (i, j) in enumerate(asym):
        k, l = [x for x in range(4) if x not in (i, j)]
        perm = [i, j, k, l]
        inv = sum(perm[u] > perm[v] for u in range(4) for v in range(u + 1, 4))
        kmat[asym.index((k, l))][c] = -1 if inv % 2 else 1

    def l_tensor_l(b):
        out = zeros(16, 16)
        for i in range(4):
            for k in range(4):
                for j in range(4):
                    for l in range(4):
                        co = b[i * 4 + k][j * 4 + l]
                        if co == 0:
                            continue
                        x, y = mtm[i][j], mtm[k][l]
                        for p in range(4):
                            for q in range(4):
                                xv = x[p][q]
                                if xv == 0:
                                    continue
                                for r in range(4):
                                    for s in range(4):
                                        out[p * 4 + r][q * 4 + s] += co * xv * y[r][s]
        return out

    def s_map(a):                            # S~(A) = V~^T (L (x) L)(U~ A U~^T) V~
        return mul(mul(transpose(vt), l_tensor_l(mul(mul(ut, a), transpose(ut)))), vt)

    s_units = {(i, j): s_map(unit(10, i, j)) for i in range(10) for j in range(10)}

    def lin(table, a, n_in, n_out):
        out = zeros(n_out, n_out)
        for i in range(n_in):
            for j in range(n_in):
                if a[i][j] != 0:
                    t = table[(i, j)]
                    for k in range(n_out):
                        for l in range(n_out):
                            out[k][l] += a[i][j] * t[k][l]
        return out

    # R~(A) = K S~(A)^T K^T ;  Psi_1 = S~ o T ;  Psi_2 = R~^dagger
    r_units = {key: mul(mul(kmat, transpose(val)), transpose(kmat)) for key, val in s_units.items()}
    psi1_units = {(i, j): s_units[(j, i)] for i in range(10) for j in range(10)}
    psi2_units = {(k, l): [[r_units[(p, q)][k][l] for q in range(10)] for p in range(10)]
                  for k in range(6) for l in range(6)}

    def psi1(a):
        return lin(psi1_units, a, 10, 6)

    def psi2(y):
        return lin(psi2_units, y, 6, 10)

    # adjoint relation tr(Y R~(A)) = tr(Psi_2(Y) A) on all matrix units (all entries real)
    adj_ok = all(tr(mul(unit(6, k, l), r_units[(p, q)])) == tr(mul(psi2_units[(l, k)], unit(10, q, p)))
                 for k in range(6) for l in range(6) for p in range(10) for q in range(10))
    report("    Psi_2 is the Hilbert-Schmidt adjoint of R~ (checked on all matrix units)", adj_ok)

    # (b) CP and PPT of Psi_1, Psi_2
    j1 = choi(psi1, 10, 6)
    j2 = choi(psi2, 6, 10)
    report("(b) Psi_1 : M_10 -> M_6 is CP and PPT", psd(j1) and psd(out_transpose(j1, 10, 6)))
    report("(b) Psi_2 : M_6 -> M_10 is CP and PPT", psd(j2) and psd(out_transpose(j2, 6, 10)))

    # (c) Zt = J(Psi_2 o Psi_1)
    comp_units = {(i, j): psi2(psi1_units[(i, j)]) for i in range(10) for j in range(10)}
    zt = zeros(100, 100)
    for (i, j), val in comp_units.items():
        for p in range(10):
            for q in range(10):
                zt[i * 10 + p][j * 10 + q] = val[p][q]
    report("(c) Zt has integer entries, Zt[0][0] = 40310784, tr Zt = 1381419987480",
           zt[0][0] == 40310784 and tr(zt) == 1381419987480)
    report("    Zt is positive semidefinite and nonzero", psd(zt) and tr(zt) > 0)

    # effects
    a1 = [[tr(psi1_units[(j, i)]) for j in range(10)] for i in range(10)]     # tr Psi_1(B) = tr(A_1 B)
    a2 = [[tr(psi2_units[(l, k)]) for l in range(6)] for k in range(6)]
    c1 = Fr(1, 1 + tr(a1))
    c2 = Fr(1, 1 + tr(a2))
    f1 = [[(1 if i == j else 0) - c1 * a1[i][j] for j in range(10)] for i in range(10)]
    f2 = [[(1 if i == j else 0) - c2 * a2[i][j] for j in range(6)] for i in range(6)]
    report("    tr A_1 = tr A_2 = 4923190, so c_1 = c_2 = 1/4923191",
           tr(a1) == 4923190 and tr(a2) == 4923190)

    # (d) Theta_17 from formula (4).  Basis: 0..9 block 0, 10..15 block 1, 16 flag.
    def theta(x):
        x00 = [[x[i][j] for j in range(10)] for i in range(10)]
        x11 = [[x[10 + i][10 + j] for j in range(6)] for i in range(6)]
        out = [[Fr(0)] * 17 for _ in range(17)]
        y1 = psi1(x00)
        y2 = psi2(x11)
        for k in range(6):
            for l in range(6):
                out[10 + k][10 + l] += c1 * y1[k][l]
        for p in range(10):
            for q in range(10):
                out[p][q] += c2 * y2[p][q]
        out[16][16] += tr(mul(f1, x00)) + tr(mul(f2, x11)) + x[16][16]
        return out

    th_units = {(a, b): theta(unit(17, a, b)) for a in range(17) for b in range(17)}
    report("(d) Theta_17 is trace preserving (all 289 matrix units)",
           all(tr(th_units[(a, b)]) == (1 if a == b else 0) for a in range(17) for b in range(17)))
    jt = zeros(289, 289)
    for (a, b), val in th_units.items():
        for k in range(17):
            for l in range(17):
                jt[a * 17 + k][b * 17 + l] = val[k][l]
    ok_cp, sizes_cp = psd_by_components(jt)
    ok_ppt, sizes_ppt = psd_by_components(out_transpose(jt, 17, 17))
    report(f"(d) Theta_17 is CP   (J >= 0; nonzero blocks of sizes {sizes_cp})", ok_cp)
    report(f"(d) Theta_17 is PPT  (J of T o Theta_17 >= 0; blocks of sizes {sizes_ppt})", ok_ppt)
    corner_ok = True
    for i in range(10):
        for j in range(10):
            once = th_units[(i, j)]
            twice = [[Fr(0)] * 17 for _ in range(17)]
            for a in range(17):
                for b in range(17):
                    if once[a][b] != 0:
                        t = th_units[(a, b)]
                        for k in range(17):
                            for l in range(17):
                                if t[k][l] != 0:
                                    twice[k][l] += once[a][b] * t[k][l]
            for p in range(10):
                for q in range(10):
                    if twice[p][q] != c1 * c2 * zt[i * 10 + p][j * 10 + q]:
                        corner_ok = False
    report("(d) corner of J(Theta_17 o Theta_17) equals c_1 c_2 Zt (all 10000 entries)", corner_ok)

    # (e) the two matrices of Theorem 6
    a1t = [[tr(mul(a2, psi1_units[(j, i)])) for j in range(10)] for i in range(10)]  # Psi_1^dagger(A_2)
    report("(e) A_2 = Psi_2^dagger(I_10) is positive definite", psd(a2, strict=True))
    report("(e) At_1 = Psi_1^dagger(A_2) is positive definite", psd(a1t, strict=True))

    print("ALL CHECKS PASSED" if ok else "SOME CHECK FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
