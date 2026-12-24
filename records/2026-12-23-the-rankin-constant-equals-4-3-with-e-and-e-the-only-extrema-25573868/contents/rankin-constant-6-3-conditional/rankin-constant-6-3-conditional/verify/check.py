#!/usr/bin/env python3
"""Exact checks of the finite inputs to the proof that gamma_{6,3} = 4/sqrt(3).

All arithmetic is in integers and fractions.Fraction; the script audits its own source
for float literals and float/sqrt calls. It checks, and asserts:
  1. the H-model simple roots of E6 give the E6 Cartan Gram matrix (det 3) and its dual basis;
  2. seven 6-dimensional perfect Gram matrices: determinant, minimum and kissing number
     (exact Fincke-Pohst enumeration), perfection (rank 21 of the zz^T), gamma_6^6, and the
     comparison with gamma_6(E6*)^6 = 4096/243;
  3. the shells of E6* up to squared norm 10/3 (54, 72, 432 vectors) and the explicit
     27 antipodal pairs of minimal vectors;
  4. the operator identities of Lemma 3.2 for all 36 positive roots and all 216 pairs of
     minimal vectors with inner product +-1/3, and sum_{v in Min/+-} v v^T = 6 I;
  5. the Gram determinants of all C(27,3) = 2925 triples of minimal vectors;
  6. every numerical inequality used in Proposition 3.4(4), Proposition 3.6 and Corollary 2;
  7. the lower-bound witness A3 in E6;
  8. four mutation tests: corrupted inputs must be rejected.
It does not check the analytic arguments (Lemmas 3.3, 3.5, 3.7, the proof of Theorem 1)
or the cited theorems.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import ast
import math
import pathlib
import sys
from fractions import Fraction
from itertools import combinations


def ast_zero_float_audit(path: pathlib.Path) -> None:
    """Assert this script contains zero float literals and zero float/sqrt calls."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "sqrt"}:
                raise AssertionError(f"Forbidden call {node.func.id} at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in {"sqrt"}:
                raise AssertionError(f"Forbidden attr call .{node.func.attr} at line {node.lineno}")


def ip_H(u, v):
    return sum(u[i] * v[i] for i in range(6)) + Fraction(1, 2) * u[6] * v[6]


def norm2_H(u):
    return ip_H(u, u)


def add_H(u, v):
    return tuple(u[i] + v[i] for i in range(7))


def sub_H(u, v):
    return tuple(u[i] - v[i] for i in range(7))


def neg_H(u):
    return tuple(-u[i] for i in range(7))


def det_frac(M):
    A = [[Fraction(x) for x in row] for row in M]
    n = len(A)
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            for k in range(c, n):
                A[r][k] -= f * A[c][k]
    return d


def inv_frac(M):
    n = len(M)
    A = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        d = A[c][c]
        A[c] = [x / d for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [A[r][k] - f * A[c][k] for k in range(2 * n)]
    return [row[n:] for row in A]


def exact_rank_frac(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    m, n = len(M), len(M[0])
    rk = 0
    for col in range(n):
        piv = next((r for r in range(rk, m) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        d = M[rk][col]
        for r in range(rk + 1, m):
            if M[r][col] != 0:
                f = M[r][col] / d
                for k in range(col, n):
                    M[r][k] -= f * M[rk][k]
        rk += 1
    return rk


def fincke_pohst_up_to(M, bound):
    """Return all nonzero integer vectors z with z^T M z <= bound (zero floats)."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    D = [Fraction(0)] * n
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            L[i][j] = (A[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))) / D[j]
        D[i] = A[i][i] - sum(L[i][k] ** 2 * D[k] for k in range(i))
        assert D[i] > 0, "Matrix is not positive definite"
    U = [[L[j][i] for j in range(n)] for i in range(n)]
    bound = Fraction(bound)
    out = []
    cur = [0] * n

    def isqrt_ceil_frac(f):
        if f <= 0:
            return 0
        c = (f.numerator + f.denominator - 1) // f.denominator
        r = math.isqrt(c)
        if r * r < c:
            r += 1
        assert Fraction(r * r) >= f
        return r

    def floor_frac(f):
        return f.numerator // f.denominator

    def ceil_frac(f):
        return -((-f.numerator) // f.denominator)

    def rec(k, rem):
        if k < 0:
            if any(cur):
                val = sum(cur[i] * A[i][j] * cur[j] for i in range(n) for j in range(n))
                assert val <= bound
                out.append((val, tuple(cur)))
            return
        shift = sum(U[k][j] * cur[j] for j in range(k + 1, n))
        rad = isqrt_ceil_frac(rem / D[k])
        lo = floor_frac(-shift) - rad
        hi = ceil_frac(-shift) + rad
        for x in range(lo, hi + 1):
            term = D[k] * (x + shift) ** 2
            if term <= rem:
                cur[k] = x
                rec(k - 1, rem - term)
        cur[k] = 0

    rec(n - 1, bound)
    return out


def check_operator_identity(vecs, target_v, mult_I, mult_target, basis):
    for b in basis:
        lhs = tuple(sum(ip_H(w, b) * w[c] for w in vecs) for c in range(7))
        t_coeff = mult_target * ip_H(target_v, b)
        rhs = tuple(mult_I * b[c] + t_coeff * target_v[c] for c in range(7))
        assert lhs == rhs, f"Operator identity failed on {b}: {lhs} != {rhs}"


def check_barnes_form(M, exp_min, exp_det, exp_kiss, exp_g66):
    d = det_frac(M)
    assert d == exp_det, f"det={d} != {exp_det}"
    short = fincke_pohst_up_to(M, min(M[i][i] for i in range(6)))
    mn = min(v[0] for v in short)
    mvecs = [v[1] for v in short if v[0] == mn]
    assert mn == exp_min, f"min={mn} != {exp_min}"
    assert len(mvecs) == exp_kiss, f"kiss={len(mvecs)} != {exp_kiss}"
    sym_rows = [[z[i] * z[j] for i in range(6) for j in range(i, 6)] for z in mvecs]
    assert exact_rank_frac(sym_rows) == 21, "Form is not perfect (rank < 21)"
    g66 = Fraction(mn) ** 6 / d
    assert g66 == exp_g66, f"gamma_6^6={g66} != {exp_g66}"
    return g66


def g_det(x, y, z):
    return Fraction(4, 3) ** 3 + 2 * x * y * z - Fraction(4, 3) * (x ** 2 + y ** 2 + z ** 2)


def main():
    ast_zero_float_audit(pathlib.Path(__file__))
    print("[OK] 0. AST zero-float audit passed (0 float literals, 0 float/sqrt calls).")

    # 1. H-model simple roots of E_6
    simple_roots = [
        (Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(0)),
        (Fraction(-1, 2), Fraction(-1, 2), Fraction(-1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1)),
    ]
    G_E6 = [
        [ 2,-1, 0, 0, 0, 0],
        [-1, 2,-1, 0, 0, 0],
        [ 0,-1, 2,-1, 0,-1],
        [ 0, 0,-1, 2,-1, 0],
        [ 0, 0, 0,-1, 2, 0],
        [ 0, 0,-1, 0, 0, 2],
    ]
    for i in range(6):
        assert sum(simple_roots[i][:6]) == 0
        for j in range(6):
            assert ip_H(simple_roots[i], simple_roots[j]) == G_E6[i][j]
    assert det_frac(G_E6) == 3
    G_E6_inv = inv_frac(G_E6)
    dual_basis = [
        tuple(sum(G_E6_inv[i][j] * simple_roots[j][c] for j in range(6)) for c in range(7))
        for i in range(6)
    ]
    for i in range(6):
        for j in range(6):
            assert ip_H(simple_roots[i], dual_basis[j]) == (1 if i == j else 0)
            assert ip_H(dual_basis[i], dual_basis[j]) == G_E6_inv[i][j]
    print("[OK] 1. H-model simple roots and dual basis verified against E_6 Cartan matrix (det = 3).")

    # 2. Seven 6D perfect forms (pairwise non-similar: distinct gamma_6^6)
    G_E6s_x3 = [[int(3 * x) for x in row] for row in G_E6_inv]
    G_D6 = [
        [ 2,-1, 0, 0, 0, 0],
        [-1, 2,-1, 0, 0, 0],
        [ 0,-1, 2,-1, 0, 0],
        [ 0, 0,-1, 2,-1,-1],
        [ 0, 0, 0,-1, 2, 0],
        [ 0, 0, 0,-1, 0, 2],
    ]
    G_P64 = [
        [4,1,2,2,2,2],
        [1,4,2,2,2,2],
        [2,2,4,1,1,2],
        [2,2,1,4,1,2],
        [2,2,1,1,4,2],
        [2,2,2,2,2,4],
    ]
    G_P65 = [
        [ 4,-1,-2, 1, 1,-2],
        [-1, 4,-1,-2, 1, 1],
        [-2,-1, 4,-1,-2, 1],
        [ 1,-2,-1, 4,-1,-2],
        [ 1, 1,-2,-1, 4,-1],
        [-2, 1, 1,-2,-1, 4],
    ]
    G_P66 = [
        [4,1,2,2,2,2],
        [1,4,2,2,2,2],
        [2,2,4,1,2,2],
        [2,2,1,4,2,2],
        [2,2,2,2,4,1],
        [2,2,2,2,1,4],
    ]
    G_A6 = [[2 if i == j else (-1 if abs(i - j) == 1 else 0) for j in range(6)] for i in range(6)]

    thresh = Fraction(4096, 243)
    barnes7 = [
        ("P6.1 (E6)",     G_E6,     2, 3,   72, Fraction(64, 3)),
        ("P6.2 (E6*)",    G_E6s_x3, 4, 243, 54, Fraction(4096, 243)),
        ("P6.3 (D6)",     G_D6,     2, 4,   60, Fraction(16, 1)),
        ("P6.4 (A6,2)",   G_P64,    4, 324, 44, Fraction(1024, 81)),
        ("P6.5 (A6^(2))", G_P65,    4, 343, 42, Fraction(4096, 343)),
        ("P6.6 (A6,1)",   G_P66,    4, 351, 42, Fraction(4096, 351)),
        ("P6.7 (A6)",     G_A6,     2, 7,   42, Fraction(64, 7)),
    ]
    g66_seen = set()
    for name, M, mn, det_v, kiss, g66_exp in barnes7:
        g66 = check_barnes_form(M, mn, det_v, kiss, g66_exp)
        assert g66 not in g66_seen, "two forms share gamma_6^6; similarity classes not separated"
        g66_seen.add(g66)
        if name == "P6.1 (E6)":
            assert g66 > thresh
        elif name == "P6.2 (E6*)":
            assert g66 == thresh
        else:
            assert g66 < thresh
    print("[OK] 2. Seven pairwise non-similar 6D perfect forms checked (det, FP min, kissing, Q-rank 21, exact gamma_6^6).")

    # 3. Exact FP shells of E_6* up to 10/3
    short_e6s = fincke_pohst_up_to(G_E6_inv, Fraction(10, 3))
    shell_counts = {}
    shell1_z, shell2_z = [], []
    for val, z in short_e6s:
        shell_counts[val] = shell_counts.get(val, 0) + 1
        if val == Fraction(4, 3) and next(c for c in z if c != 0) > 0:
            shell1_z.append(z)
        elif val == Fraction(2, 1) and next(c for c in z if c != 0) > 0:
            shell2_z.append(z)
    assert shell_counts == {Fraction(4, 3): 54, Fraction(2, 1): 72, Fraction(10, 3): 432}
    assert len(shell1_z) == 27 and len(shell2_z) == 36

    def dual_z_to_H(z):
        return tuple(sum(z[i] * dual_basis[i][c] for i in range(6)) for c in range(7))

    shell1_H = [dual_z_to_H(z) for z in shell1_z]
    shell2_H = [dual_z_to_H(z) for z in shell2_z]

    def d_vec(i):
        return tuple(Fraction(1 if k == i else 0) - Fraction(1, 6) for k in range(6))

    w_plus = [d_vec(i) + (Fraction(1),) for i in range(6)]
    w_minus = [d_vec(i) + (Fraction(-1),) for i in range(6)]
    z_pairs = [tuple(d_vec(i)[c] + d_vec(j)[c] for c in range(6)) + (Fraction(0),) for i, j in combinations(range(6), 2)]
    explicit_27 = w_plus + w_minus + z_pairs

    def canon_sign(v):
        return v if next(c for c in v if c != 0) > 0 else neg_H(v)

    assert set(canon_sign(v) for v in shell1_H) == set(canon_sign(v) for v in explicit_27)
    print("[OK] 3. Exact FP shells of E_6* up to 10/3 (54/72/432) and explicit 27-pair H-model verified.")

    # 4. Exact operator identities on H (canonical + exhaustive across all 36 roots and 216 pairs)
    check_operator_identity(explicit_27, (Fraction(0),) * 7, Fraction(6), Fraction(0), dual_basis)
    s0 = (Fraction(0),) * 6 + (Fraction(2),)  # represents (0; 2/sqrt(2)) = (0; sqrt(2))
    assert norm2_H(s0) == 2
    check_operator_identity(w_plus, s0, Fraction(1), Fraction(1), dual_basis)
    # Canonical (w_1, w'_1) pair with w_1 - w'_1 = s0 and w_1 + w'_1 = (2 d_1; 0)
    w1, w1p = w_plus[0], w_minus[0]
    assert sub_H(w1, w1p) == s0 and ip_H(w1, w1p) == Fraction(1, 3)
    S7_canon = [w1, w1p] + [z_pairs[k] for k in range(5)]  # z_{1,2}, ..., z_{1,6}
    assert all(ip_H(z, w1) == Fraction(2, 3) and ip_H(z, w1p) == Fraction(2, 3) for z in S7_canon[2:])
    check_operator_identity(S7_canon, add_H(w1, w1p), Fraction(1), Fraction(1), dual_basis)

    for s in shell2_H:
        hit12 = [w if ip_H(w, s) == 1 else neg_H(w) for w in shell1_H if abs(ip_H(w, s)) == 1]
        assert len(hit12) == 12
        check_operator_identity(hit12, s, Fraction(2), Fraction(2), dual_basis)
        w0 = hit12[0]
        S6 = [w0] + [w for w in hit12[1:] if ip_H(w0, w) == Fraction(1, 3)]
        assert len(S6) == 6
        check_operator_identity(S6, s, Fraction(1), Fraction(1), dual_basis)

    pair_count = 0
    for u1, u2 in combinations(shell1_H, 2):
        ip12 = ip_H(u1, u2)
        assert abs(ip12) in {Fraction(1, 3), Fraction(2, 3)}
        if abs(ip12) == Fraction(1, 3):
            u2_al = u2 if ip12 == Fraction(1, 3) else neg_H(u2)
            assert norm2_H(sub_H(u1, u2_al)) == 2 and norm2_H(add_H(u1, u2_al)) == Fraction(10, 3)
            S5 = []
            for w in shell1_H:
                a, b = ip_H(w, u1), ip_H(w, u2_al)
                if (a, b) == (Fraction(2, 3), Fraction(2, 3)):
                    S5.append(w)
                elif (a, b) == (Fraction(-2, 3), Fraction(-2, 3)):
                    S5.append(neg_H(w))
            assert len(S5) == 5
            check_operator_identity([u1, u2_al] + S5, add_H(u1, u2_al), Fraction(1), Fraction(1), dual_basis)
            pair_count += 1
    assert pair_count == 216
    print("[OK] 4. All exact operator identities verified (6*I_H, all 36 roots, all 216 pairs, canonical pair).")

    # 5. All C(27,3) = 2925 Shell-1 triples
    det_counts = {}
    for u1, u2, u3 in combinations(shell1_H, 3):
        G3 = [[ip_H(a, b) for b in (u1, u2, u3)] for a in (u1, u2, u3)]
        d = det_frac(G3)
        det_counts[d] = det_counts.get(d, 0) + 1
        if d == Fraction(2, 1):
            v2 = u2 if ip_H(u1, u2) > 0 else neg_H(u2)
            v3 = u3 if ip_H(u1, u3) > 0 else neg_H(u3)
            assert ip_H(u1, v2) == ip_H(u1, v3) == ip_H(v2, v3) == Fraction(1, 3)
    assert det_counts == {Fraction(0): 45, Fraction(4, 3): 2160, Fraction(2, 1): 720}
    print("[OK] 5. All 2925 Shell-1 triples classified: 45 det^2=0, 2160 det^2=4/3, 720 det^2=2.")

    # 6. All exact integer/rational inequalities in the proof
    assert 3 ** 5 * 4 ** 3 == 15552 < 15625 == 25 ** 3                 # 3^(5/3) < 25/4
    assert 20 * 25 ** 5 == 195312500 > 184600341 == 9 * 29 ** 5        # (20/9)^(1/5) > 29/25
    assert Fraction(9, 20) + 5 * Fraction(29, 25) == Fraction(25, 4)
    assert Fraction(8, 9) ** 2 > Fraction(9, 20) ** 30                 # D >= (8/9)^(2/5) > (9/20)^6
    assert Fraction(9, 20) * Fraction(10, 3) == Fraction(3, 2)         # Shell >= 3 > 3/2
    # Prop. 3.6: abc <= 8/3 with a, b, c >= 4/3 gives each <= 3/2 and each pair product <= 2;
    # (a - 4/3)(b - 4/3) >= 0 then gives a + b <= 17/6; the diagonal derivative bound is 855/576.
    assert Fraction(8, 3) / Fraction(4, 3) ** 2 == Fraction(3, 2)
    assert Fraction(8, 3) / Fraction(4, 3) == 2
    assert 2 + Fraction(16, 9) == Fraction(34, 9) and Fraction(34, 9) / Fraction(4, 3) == Fraction(17, 6)
    assert Fraction(4, 3) ** 2 - Fraction(13, 24) ** 2 == Fraction(855, 576) > 0
    assert 6 * Fraction(4, 3) - Fraction(25, 4) == Fraction(7, 4) > Fraction(3, 2)
    assert 7 * Fraction(4, 3) - Fraction(25, 4) == Fraction(37, 12) > 3
    x_max = (Fraction(17, 6) - Fraction(7, 4)) / 2
    x_min = (Fraction(3, 1) - Fraction(17, 6)) / 2
    assert x_max == Fraction(13, 24) and x_min == Fraction(1, 12) > 0
    corners = [
        (Fraction(0), Fraction(0), Fraction(0)),
        (x_max, Fraction(0), Fraction(0)),
        (x_max, x_max, Fraction(0)),
        (x_max, x_max, x_max),
    ]
    corner_vals = [g_det(*pt) for pt in corners]
    assert corner_vals == [Fraction(64, 27), Fraction(95, 48), Fraction(343, 216), Fraction(10469, 6912)]
    assert all(v > Fraction(4, 3) for v in corner_vals)
    # Also verify exact dyadic trace constant c_{6,3} = 6^3 / (4/sqrt(3))^2 = 81/2
    assert Fraction(6 ** 3, 1) / Fraction(16, 3) == Fraction(81, 2)
    print("[OK] 6. All integer/rational inequalities and 4-corner det bounds verified.")

    # 7. Lower bound witness A_3 subset E_6
    G_A3 = [row[:3] for row in G_E6[:3]]
    assert det_frac(G_A3) == 4
    print("[OK] 7. Lower bound A_3 subset E_6 verified (det = 4 => gamma_{6,3}(E_6) = 4/sqrt(3)).")

    # 8. Non-vacuous mutation tests (every corrupted check MUST raise AssertionError)
    mutations_caught = 0
    # Mutation 1: Perturb P6.4 Gram entry [0][1] from 1 to 2
    G_P64_bad = [list(row) for row in G_P64]
    G_P64_bad[0][1] = G_P64_bad[1][0] = 2
    try:
        check_barnes_form(G_P64_bad, 4, 324, 44, Fraction(1024, 81))
    except AssertionError:
        mutations_caught += 1
    else:
        raise RuntimeError("Mutation 1 was not caught!")

    # Mutation 2: Drop one vector from S6 in Shell-2 identity
    try:
        check_operator_identity(w_plus[:-1], s0, Fraction(1), Fraction(1), dual_basis)
    except AssertionError:
        mutations_caught += 1
    else:
        raise RuntimeError("Mutation 2 was not caught!")

    # Mutation 3: Flip sign of one vector in S7_canon identity target
    try:
        check_operator_identity(S7_canon, sub_H(w1, w1p), Fraction(1), Fraction(1), dual_basis)
    except AssertionError:
        mutations_caught += 1
    else:
        raise RuntimeError("Mutation 3 was not caught!")

    # Mutation 4: Test corner bound with inflated off-diagonal 2/3 (must fail > 4/3)
    try:
        assert g_det(Fraction(2, 3), Fraction(2, 3), Fraction(2, 3)) > Fraction(4, 3)
    except AssertionError:
        mutations_caught += 1
    else:
        raise RuntimeError("Mutation 4 was not caught!")

    assert mutations_caught == 4
    print(f"[OK] 8. Mutation tests: {mutations_caught}/4 corrupted checks rejected.")
    print("All 8 check groups succeeded in exact arithmetic.")


if __name__ == "__main__":
    main()
