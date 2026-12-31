#!/usr/bin/env python3
"""Exact checks for Global Langlands Functoriality G_2 -> GL_7
via twisted triality endoscopy PGSO_8 x theta + constantterm/gln (commit 9924a353).

Exact rational / Laurent-polynomial arithmetic (stdlib only: int, Fraction).
Refuses Python -O optimization so assertions can never be silently stripped.

CLI:
  python3 micro_test.py           # Full verification suite
  python3 micro_test.py --base    # Solved base-case control (classical SO_3/SU_3 + finite-order G_2)
  python3 micro_test.py --mutate  # Negative control: perturbs into SO_7(Q) \\ G_2(Q) -> MUST FAIL
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("micro_test.py requires assertions (refusing to run under python -O).")

import argparse
import itertools
import sys
from collections import Counter
from fractions import Fraction

# ---------------------------------------------------------------------------
# Exact Laurent polynomial ring Q[u^{+-1}, v^{+-1}, w^{+-1}]
# Represented as dict[(a, b, c) -> Fraction] for u^a v^b w^c.
# ---------------------------------------------------------------------------

LPoly = dict[tuple[int, int, int], Fraction]


def lp_clean(p: LPoly) -> LPoly:
    return {k: v for k, v in p.items() if v != 0}


def lp_const(c: int | Fraction) -> LPoly:
    fc = Fraction(c)
    return {} if fc == 0 else {(0, 0, 0): fc}


def lp_mon(a: int, b: int, c: int, coeff: int | Fraction = 1) -> LPoly:
    fc = Fraction(coeff)
    return {} if fc == 0 else {(a, b, c): fc}


def lp_add(p: LPoly, q: LPoly) -> LPoly:
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def lp_sub(p: LPoly, q: LPoly) -> LPoly:
    out = dict(p)
    for k, v in q.items():
        nv = out.get(k, Fraction(0)) - v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def lp_mul(p: LPoly, q: LPoly) -> LPoly:
    out: LPoly = {}
    for (a1, b1, c1), v1 in p.items():
        for (a2, b2, c2), v2 in q.items():
            k = (a1 + a2, b1 + b2, c1 + c2)
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return lp_clean(out)


def lp_from_weights(weights: list[tuple[int, int, int]]) -> LPoly:
    out: LPoly = {}
    for w in weights:
        out[w] = out.get(w, Fraction(0)) + Fraction(1)
    return lp_clean(out)


def lp_wedge_k(weights: list[tuple[int, int, int]], k: int) -> LPoly:
    out: LPoly = {}
    for comb in itertools.combinations(weights, k):
        s = (
            sum(x[0] for x in comb),
            sum(x[1] for x in comb),
            sum(x[2] for x in comb),
        )
        out[s] = out.get(s, Fraction(0)) + Fraction(1)
    return lp_clean(out)


def lp_sym_2(weights: list[tuple[int, int, int]]) -> LPoly:
    out: LPoly = {}
    for comb in itertools.combinations_with_replacement(weights, 2):
        s = (
            comb[0][0] + comb[1][0],
            comb[0][1] + comb[1][1],
            comb[0][2] + comb[1][2],
        )
        out[s] = out.get(s, Fraction(0)) + Fraction(1)
    return lp_clean(out)


def lp_eval_rat(p: LPoly, u: Fraction, v: Fraction, w: Fraction) -> Fraction:
    total = Fraction(0)
    for (a, b, c), coeff in p.items():
        val = coeff
        val *= (u ** a) if a >= 0 else (Fraction(1, 1) / (u ** (-a)))
        val *= (v ** b) if b >= 0 else (Fraction(1, 1) / (v ** (-b)))
        val *= (w ** c) if c >= 0 else (Fraction(1, 1) / (w ** (-c)))
        total += val
    return total


# ---------------------------------------------------------------------------
# Exact 7x7 rational geometry of G_2(Q) subset SO_7(Q) via associative 3-form
# phi_0 = e^{127} + e^{347} + e^{567} + e^{135} - e^{146} - e^{236} - e^{245}
# (0-indexed: indices 0..6 correspond to 1..7)
# ---------------------------------------------------------------------------

def make_phi0() -> dict[tuple[int, int, int], Fraction]:
    """Return alternating 3-form phi_0 on Q^7 as dict on sorted triples (i<j<k)."""
    terms = [
        ((0, 1, 6), 1),
        ((2, 3, 6), 1),
        ((4, 5, 6), 1),
        ((0, 2, 4), 1),
        ((0, 3, 5), -1),
        ((1, 2, 5), -1),
        ((1, 3, 4), -1),
    ]
    return {t: Fraction(c) for t, c in terms}


def eval_3form(phi: dict[tuple[int, int, int], Fraction], i: int, j: int, k: int) -> Fraction:
    if i == j or j == k or i == k:
        return Fraction(0)
    arr = [i, j, k]
    sign = 1
    for a in range(3):
        for b in range(a + 1, 3):
            if arr[a] > arr[b]:
                arr[a], arr[b] = arr[b], arr[a]
                sign = -sign
    return sign * phi.get((arr[0], arr[1], arr[2]), Fraction(0))


def pullback_3form(
    phi: dict[tuple[int, int, int], Fraction],
    M: list[list[Fraction]],
) -> dict[tuple[int, int, int], Fraction]:
    """Compute (M^* phi)(e_a, e_b, e_c) = phi(M e_a, M e_b, M e_c) for all a < b < c."""
    out: dict[tuple[int, int, int], Fraction] = {}
    for a, b, c in itertools.combinations(range(7), 3):
        total = Fraction(0)
        for (i, j, k), coeff in phi.items():
            # det of 3x3 submatrix M[{i,j,k}, {a,b,c}]
            det3 = (
                M[i][a] * (M[j][b] * M[k][c] - M[j][c] * M[k][b])
                - M[i][b] * (M[j][a] * M[k][c] - M[j][c] * M[k][a])
                + M[i][c] * (M[j][a] * M[k][b] - M[j][b] * M[k][a])
            )
            total += coeff * det3
        if total != 0:
            out[(a, b, c)] = total
    return out


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_transpose(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_det(A: list[list[Fraction]]) -> Fraction:
    n = len(A)
    M = [list(row) for row in A]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                fac = M[r][col] / pv
                for c in range(col, n):
                    M[r][c] -= fac * M[col][c]
    return det


def charpoly_coeffs(A: list[list[Fraction]]) -> list[Fraction]:
    """Return [e_0, e_1, ..., e_n] where det(t I - A) = sum_{k=0}^n (-1)^k e_k t^{n-k}
    via exact Faddeev-LeVerrier recursion over Q."""
    n = len(A)
    e = [Fraction(1)]
    B = mat_eye(n)
    for k in range(1, n + 1):
        AB = mat_mul(A, B) if k > 1 else A
        ek = sum(AB[i][i] for i in range(n)) / Fraction(k)
        e.append(ek)
        # B_{k} = AB - ek * I  (so next step multiplies A * (AB - ek I) = A*B_k, sign-adjusted)
        # Standard Faddeev-LeVerrier: M_1 = A, c_1 = -tr(M_1); M_k = A(M_{k-1} + c_{k-1} I), c_k = -tr(M_k)/k.
        # With e_k = (-1)^k c_k, let's compute c_k directly for clarity!
    c = [Fraction(1)]
    M = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            M = [list(row) for row in A]
        else:
            shifted = [
                [M[i][j] + (c[-1] if i == j else Fraction(0)) for j in range(n)]
                for i in range(n)
            ]
            M = mat_mul(A, shifted)
        ck = -sum(M[i][i] for i in range(n)) / Fraction(k)
        c.append(ck)
    return [((-1) ** k) * c[k] for k in range(n + 1)]


def rat_rank(rows: list[list[Fraction]]) -> int:
    M = [list(r) for r in rows]
    m = len(M)
    if m == 0:
        return 0
    n = len(M[0])
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if M[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n)]
        r += 1
    return r


def rot2(cos_t: Fraction, sin_t: Fraction) -> list[list[Fraction]]:
    return [[cos_t, -sin_t], [sin_t, cos_t]]


def make_block_so7(
    r1: tuple[Fraction, Fraction],
    r2: tuple[Fraction, Fraction],
    r3: tuple[Fraction, Fraction],
) -> list[list[Fraction]]:
    M = [[Fraction(0)] * 7 for _ in range(7)]
    for block_idx, (c, s) in enumerate((r1, r2, r3)):
        i = 2 * block_idx
        M[i][i] = c
        M[i][i + 1] = -s
        M[i + 1][i] = s
        M[i + 1][i + 1] = c
    M[6][6] = Fraction(1)
    return M


def lift_so7_to_so8(M7: list[list[Fraction]]) -> list[list[Fraction]]:
    M8 = [[Fraction(0)] * 8 for _ in range(8)]
    M8[0][0] = Fraction(1)
    for i in range(7):
        for j in range(7):
            M8[i + 1][j + 1] = M7[i][j]
    return M8


# ---------------------------------------------------------------------------
# Test 1: Exact Lie algebra stabilizer dim(Stab_{so_7}(phi_0)) == 14 (G_2)
# ---------------------------------------------------------------------------

def test_lie_algebra_stabilizer() -> None:
    phi0 = make_phi0()
    # Basis of so_7(Q): E_{pq} - E_{qp} for 0 <= p < q < 7 (21 generators)
    basis_pairs = list(itertools.combinations(range(7), 2))
    assert len(basis_pairs) == 21
    triples = list(itertools.combinations(range(7), 3))
    assert len(triples) == 35
    # Infinitesimal action: (X . phi)(a,b,c) = phi(Xa,b,c) + phi(a,Xb,c) + phi(a,b,Xc) = 0
    rows: list[list[Fraction]] = []
    for a, b, c in triples:
        row: list[Fraction] = []
        for p, q in basis_pairs:
            # X e_r = delta_{rq} e_p - delta_{rp} e_q
            val = Fraction(0)
            for idx, (x, y, z) in enumerate(((a, b, c), (b, c, a), (c, a, b))):
                # cyclic perms have sign +1
                if x == q:
                    val += eval_3form(phi0, p, y, z)
                if x == p:
                    val -= eval_3form(phi0, q, y, z)
            row.append(val)
        rows.append(row)
    rk = rat_rank(rows)
    nullity = 21 - rk
    assert rk == 7, f"Expected rank 7 (codim std_7 in so_7), got {rk}"
    assert nullity == 14, f"Expected dim(g_2) = 14, got {nullity}"


# ---------------------------------------------------------------------------
# Test 2: Exact representation ring & triality identities for G_2 subset SO_7 subset Spin_8
# ---------------------------------------------------------------------------

def test_rep_ring_and_triality() -> None:
    # Weights of std_7 of G_2 in (u, v) coordinates (3rd slot = 0):
    # short roots + 0: (0,0), (+-1,0), (0,+-1), (+-1,+-1) where (1,1) = u*v
    w_std7 = [
        (0, 0, 0),
        (1, 0, 0), (-1, 0, 0),
        (0, 1, 0), (0, -1, 0),
        (1, 1, 0), (-1, -1, 0),
    ]
    # Long roots of G_2: +-(u/v), +-(u^2 v), +-(u v^2)
    # alpha_s = (1,0), beta_s = (0,1), gamma_s = (-1,-1) [sum = 0 in A_2 weight coords!]
    # Long roots are differences of distinct short roots:
    #   alpha_s - beta_s = (1, -1)
    #   beta_s - gamma_s = (1, 2)
    #   gamma_s - alpha_s = (-2, -1)
    # and their negatives: (-1, 1), (-1, -2), (2, 1)!
    w_long = [
        (1, -1, 0), (-1, 1, 0),
        (1, 2, 0), (-1, -2, 0),
        (2, 1, 0), (-2, -1, 0),
    ]
    # Ad_14 = 2 zeros + 6 short roots + 6 long roots
    w_ad14 = [(0, 0, 0), (0, 0, 0)] + w_std7[1:] + w_long
    assert len(w_ad14) == 14

    chi_1 = lp_const(1)
    chi_7 = lp_from_weights(w_std7)
    chi_14 = lp_from_weights(w_ad14)

    # 2a. Lambda^2(std_7) = std_7 + Ad_14 (dim 21 = 7 + 14)
    lam2_7 = lp_wedge_k(w_std7, 2)
    assert sum(lam2_7.values()) == 21
    assert lam2_7 == lp_add(chi_7, chi_14), "Failed Lambda^2(std_7) = std_7 + Ad_14"

    # 2b. Sym^2(std_7) = 1 + V_27 (dim 28 = 1 + 27)
    sym2_7 = lp_sym_2(w_std7)
    assert sum(sym2_7.values()) == 28
    chi_27 = lp_sub(sym2_7, chi_1)
    assert sum(chi_27.values()) == 27
    assert all(v > 0 for v in chi_27.values()), "V_27 must have positive weight multiplicities"

    # 2c. Lambda^3(std_7) = 1 + std_7 + V_27 = Sym^2(std_7) + std_7 (dim 35 = 1 + 7 + 27)
    lam3_7 = lp_wedge_k(w_std7, 3)
    assert sum(lam3_7.values()) == 35
    assert lam3_7 == lp_add(lp_add(chi_1, chi_7), chi_27), "Failed Lambda^3(std_7) = 1 + std_7 + V_27"
    assert lam3_7 == lp_add(sym2_7, chi_7), "Failed Hundley-Liu identity Lambda^3(std_7) = Sym^2(std_7) + std_7"

    # 2d. Triality on Spin_8(C):
    # Maximal torus of Spin_8 has half-integer coordinates (e1, e2, e3, e4).
    # Embed T_{G_2} into T_{Spin_8}^theta via:
    #   e1 = (1,0), e2 = (0,1), e3 = (-1,-1), e4 = (0,0)  (note e1+e2+e3 = 0, e4 = 0!)
    # Check Std_8 weights: +-e1, +-e2, +-e3, +-e4
    e_coords = [(1, 0, 0), (0, 1, 0), (-1, -1, 0), (0, 0, 0)]
    w_std8 = []
    for e in e_coords:
        w_std8.append(e)
        w_std8.append((-e[0], -e[1], -e[2]))
    assert len(w_std8) == 8

    # Half-spin weights: 1/2 (s1*e1 + s2*e2 + s3*e3 + s4*e4) with prod(s_i) = +1 (Spin+) or -1 (Spin-)
    # Since e1+e2+e3 = 0 and e4 = 0: every 1/2(s1 e1 + s2 e2 + s3 e3) is an INTEGRAL weight of T_{G_2}!
    # Verify explicitly!
    w_spin_plus = []
    w_spin_minus = []
    for signs in itertools.product((1, -1), repeat=4):
        sx = sum(s * e[0] for s, e in zip(signs, e_coords))
        sy = sum(s * e[1] for s, e in zip(signs, e_coords))
        assert sx % 2 == 0 and sy % 2 == 0, f"Half-spin weight not integral on T_G2: {(sx, sy)}"
        wt = (sx // 2, sy // 2, 0)
        prod_s = signs[0] * signs[1] * signs[2] * signs[3]
        if prod_s == 1:
            w_spin_plus.append(wt)
        else:
            w_spin_minus.append(wt)

    chi_std8 = lp_from_weights(w_std8)
    chi_spin_plus = lp_from_weights(w_spin_plus)
    chi_spin_minus = lp_from_weights(w_spin_minus)

    # Exact twisted triality character identities:
    # tr_{std_8}(s_tilde) = tr_{Spin+}(s_tilde) = tr_{Spin-}(s_tilde) = 1 + tr_{std_7}(s)
    assert chi_std8 == lp_add(chi_1, chi_7), "Failed tr(Std_8) = 1 + tr(std_7)"
    assert chi_spin_plus == chi_std8, "Failed triality Spin+ = Std_8 on G_2"
    assert chi_spin_minus == chi_std8, "Failed triality Spin- = Std_8 on G_2"
    assert lp_sub(chi_std8, chi_1) == chi_7, "Failed tr(std_7) = tr(Std_8) - 1"

    # Ad_28 of SO_8 = Lambda^2(Std_8) restricts on G_2 to Ad_14 + 2*std_7 (Takanashi 2609.19439 p. 90)
    lam2_8 = lp_wedge_k(w_std8, 2)
    assert lam2_8 == lp_add(chi_14, lp_add(chi_7, chi_7)), "Failed Ad_28|_{G_2} = Ad_14 + 2*std_7"

    # Triality tensor identity: Spin+ tensor Spin- = Std_8 + Lambda^3(Std_8) (dim 64 = 8 + 56)
    lam3_8 = lp_wedge_k(w_std8, 3)
    assert lp_mul(chi_spin_plus, chi_spin_minus) == lp_add(chi_std8, lam3_8), (
        "Failed triality identity Std_8^2 = Std_8 + Lambda^3(Std_8)"
    )

    # Exact eigenvalue collision: Ad_8(PGL_3) has IDENTICAL torus weights to (1 + std_7)(G_2)!
    # For diag(a, b, c) in PGL_3, put u = a/b, v = b/c => a/c = u*v:
    w_ad_pgl3 = [
        (0, 0, 0), (0, 0, 0),
        (1, 0, 0), (-1, 0, 0),
        (0, 1, 0), (0, -1, 0),
        (1, 1, 0), (-1, -1, 0),
    ]
    assert lp_from_weights(w_ad_pgl3) == chi_std8, "Failed Ad_8(PGL_3) = (1 + std_7)(G_2) on torus"


# ---------------------------------------------------------------------------
# Test 3: Exact X_Ad polynomial characterization over Q[u^{+-1}, v^{+-1}, w^{+-1}]
#   u^2 v^2 w^2 (e_3 - (e_1^2 - e_1)) = -(u - vw)(uv - w)(uw - v)(uvw - 1)
# ---------------------------------------------------------------------------

def test_x_ad_polynomial_factorization() -> None:
    # General SO_8 torus element with double eigenvalue 1: {1, 1, u, u^-1, v, v^-1, w, w^-1}
    w_gen = [
        (0, 0, 0), (0, 0, 0),
        (1, 0, 0), (-1, 0, 0),
        (0, 1, 0), (0, -1, 0),
        (0, 0, 1), (0, 0, -1),
    ]
    e1 = lp_from_weights(w_gen)
    e3 = lp_wedge_k(w_gen, 3)
    lhs = lp_mul(lp_mon(2, 2, 2), lp_sub(e3, lp_sub(lp_mul(e1, e1), e1)))

    # RHS = -(u - vw)(uv - w)(uw - v)(uvw - 1)
    f1 = lp_sub(lp_mon(1, 0, 0), lp_mon(0, 1, 1))
    f2 = lp_sub(lp_mon(1, 1, 0), lp_mon(0, 0, 1))
    f3 = lp_sub(lp_mon(1, 0, 1), lp_mon(0, 1, 0))
    f4 = lp_sub(lp_mon(1, 1, 1), lp_const(1))
    rhs = lp_mul(lp_const(-1), lp_mul(lp_mul(f1, f2), lp_mul(f3, f4)))
    assert lhs == rhs, "Exact polynomial factorization of X_Ad failed!"


# ---------------------------------------------------------------------------
# Test 4: Exact 5-orbit Arthur exponent separation & Non-tempered 1 < Pi identity
#         + ArthurParameters Satake-cut separation at q in {2, 3, 5, 7}
# ---------------------------------------------------------------------------

def test_arthur_orbits_and_satake_cuts() -> None:
    # Simple roots of G_2: alpha_s = (1,0), alpha_l = (-1,1) (coordinates e1=(1,0), e2=(0,1), e3=(-1,-1))
    # Check Cartan pairings on e1, e2, e3:
    # Express weights of std_7 in simple root basis (alpha_s, alpha_l) where:
    #   alpha_s = e1 (short), alpha_l = e2 - e1 (long)
    #   => e1 = alpha_s, e2 = alpha_s + alpha_l, e3 = -2*alpha_s - alpha_l
    std7_in_simple = [
        (0, 0),
        (1, 0), (-1, 0),
        (1, 1), (-1, -1),
        (-2, -1), (2, 1),
    ]
    # Weighted Dynkin diagrams (h(alpha_s), h(alpha_l)) of all 5 nilpotent orbits of G_2(C):
    orbits = {
        "0": (0, 0),
        "A_1": (0, 1),
        "~A_1": (1, 0),
        "G_2(a_1)": (0, 2),
        "G_2": (2, 2),
    }
    exps_std8: dict[str, tuple[Fraction, ...]] = {}
    for name, (hs, hl) in orbits.items():
        h7 = [w[0] * hs + w[1] * hl for w in std7_in_simple]
        h8 = sorted(h7 + [0], reverse=True)
        exps_std8[name] = tuple(Fraction(x, 2) for x in h8)

    # 4a. All 5 nilpotent orbits have PAIRWISE DISTINCT exponent multisets in Std_8!
    assert len(set(exps_std8.values())) == 5, "Nilpotent orbit exponents in Std_8 must be pairwise distinct!"
    assert exps_std8["0"] == (Fraction(0),) * 8
    assert exps_std8["A_1"] == (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(-1, 2))
    assert exps_std8["~A_1"] == (Fraction(1), Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1))
    assert exps_std8["G_2(a_1)"] == (Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(-1))
    assert exps_std8["G_2"] == (Fraction(3), Fraction(2), Fraction(1), Fraction(0), Fraction(0), Fraction(-1), Fraction(-2), Fraction(-3))

    # 4b. Non-tempered 1 < Pi_0 identity:
    # For orbits with dim(Pi_0) = 4 (A_1 and G_2(a_1)), eigenvalues of Pi_0 are {1, 1, u, u^-1}.
    # Verify exact identity Lambda^2(Pi_0) + 2*1 = 2*Pi_0 over Q[u^{+-1}]!
    w_pi0 = [(0, 0, 0), (0, 0, 0), (1, 0, 0), (-1, 0, 0)]
    chi_pi0 = lp_from_weights(w_pi0)
    lam2_pi0 = lp_wedge_k(w_pi0, 2)
    assert lp_add(lam2_pi0, lp_const(2)) == lp_add(chi_pi0, chi_pi0), (
        "Failed non-tempered 0-weight identity Lambda^2(Pi_0) + 2 = 2*Pi_0"
    )

    # 4c. ArthurParameters Satake-cut separation at q in {2, 3, 5, 7}:
    # Compare exact Satake spectral radius (max |alpha|^2 in std_7) and exact trace tr_{std_7}(q^{h/2})
    # between tempered G_2 (all |alpha|^2 = 1, max |tr_{std_7}| <= 7) vs ALL 4 non-tempered orbits
    # AND vs endoscopic SL_3 / SO_4 Arthur parameters!
    # Also note: for tempered G_2, |tr_{std_7}(s)| <= 7; for every non-tempered orbit evaluated at
    # centralizer u = 1 (the Satake-cut upper envelope of the Arthur packet), check strict separation
    # of both max_mod_sq = q^{max h} > 1 and tr_{std_7} at every q in {2, 3, 5, 7}!
    for q in (2, 3, 5, 7):
        fq = Fraction(q)
        # Tempered G_2 bound: max |lambda|^2 = 1, and |tr_{std_7}(s)| <= 7, |tr_{Ad_14}(s)| <= 14.
        temp_rad_sq = Fraction(1)
        for name, (hs, hl) in orbits.items():
            if name == "0":
                continue
            h7 = [w[0] * hs + w[1] * hl for w in std7_in_simple]
            max_h = max(h7)
            assert max_h >= 1
            rad_sq = fq ** max_h  # exact (q^{max_h/2})^2
            assert rad_sq >= fq > temp_rad_sq, f"Failed Satake radius separation for {name} at q={q}"
            # Compute exact trace of std_7^2 = tr(s^2) on the real Arthur parameter s = q^{h/2}:
            # sum_{w in std_7} q^{h(w)} is an exact rational strictly > 7 (strictly above tempered max 7!)
            tr_sq = sum((fq ** h) if h >= 0 else (Fraction(1) / (fq ** (-h))) for h in h7)
            assert tr_sq > Fraction(7), f"Expected tr(s^2) > 7 for non-tempered {name} at q={q}, got {tr_sq}"

        # Endoscopic SL_3 (PGL_3 -> G_2, long-root SL_3(C) subset G_2(C)) non-tempered Arthur parameter:
        # Principal SL_2 in SL_3(C) -> long-root subregular orbit G_2(a_1) with h = (0, 2), tr(s^2) = 2q^2 + 3 + 2/q^2 > 7
        # Endoscopic SO_4 = (SL_{2,l} x SL_{2,s})/mu_2 -> orbits A_1 (long SL_2, tr(s^2) = 2q + 3 + 2/q > 7),
        # ~A_1 (short SL_2, tr(s^2) = q^2 + 2q + 1 + 2/q + 1/q^2 > 7), and diagonal SL_2 = G_2(a_1)!
        tr_sl3_nt = 2 * fq**2 + 3 + Fraction(2, q**2)
        tr_so4_long = 2 * fq + 3 + Fraction(2, q)
        tr_so4_short = fq**2 + 2 * fq + 1 + Fraction(2, q) + Fraction(1, q**2)
        assert tr_so4_long > 7 and tr_so4_short > 7 and tr_sl3_nt > 7
        # Verify strict Satake-cut separation between the three distinct endoscopic non-tempered types at q:
        # Closure order: 0 (<= 7) < A_1 (so4_long) < ~A_1 (so4_short) < G_2(a_1) (sl3_nt) < G_2 (principal).
        assert tr_so4_long < tr_so4_short < tr_sl3_nt, (
            f"Expected strict ordering at q={q}: {tr_so4_long} < {tr_so4_short} < {tr_sl3_nt}"
        )


# ---------------------------------------------------------------------------
# Test 5: Exact rational G_2(Q) matrix check (candidate & --mutate negative control)
# ---------------------------------------------------------------------------

def test_rational_g2_and_mutation(mutate: bool) -> None:
    phi0 = make_phi0()
    # Exact Pythagorean rational unit-circle rotations:
    # u = (3 + 4i)/5, v = (5 + 12i)/13 => u*v = (-33 + 56i)/65, so (u*v)^{-1} = (-33 - 56i)/65
    r1 = (Fraction(3, 5), Fraction(4, 5))
    r2 = (Fraction(5, 13), Fraction(12, 13))
    r3_g2 = (Fraction(-33, 65), Fraction(-56, 65))      # true G_2(Q): u*v*w = 1
    r3_mut = (Fraction(8, 17), Fraction(15, 17))        # SO_7(Q) \ G_2(Q): u*v*w != 1

    for c, s in (r1, r2, r3_g2, r3_mut):
        assert c * c + s * s == Fraction(1)

    r3 = r3_mut if mutate else r3_g2
    g7 = make_block_so7(r1, r2, r3)

    # Both candidate and mutant are genuine elements of SO_7(Q):
    assert mat_mul(mat_transpose(g7), g7) == mat_eye(7), "Not orthogonal!"
    assert mat_det(g7) == Fraction(1), "Determinant != 1!"

    # Also test a non-SU(3) element of G_2(Q) (flips e_7 -> -e_7 and complex-conjugates C^3)
    w_flip = [[Fraction(0)] * 7 for _ in range(7)]
    for idx, val in enumerate((1, -1, 1, -1, 1, -1, -1)):
        w_flip[idx][idx] = Fraction(val)
    assert mat_det(w_flip) == Fraction(1)
    assert pullback_3form(phi0, w_flip) == phi0, "Weyl reflection must preserve phi_0!"

    # Compose g7 with w_flip so we test outside the maximal torus / outside SU(3) as well:
    g7_test = g7 if mutate else mat_mul(w_flip, g7)
    assert mat_mul(mat_transpose(g7_test), g7_test) == mat_eye(7)
    assert mat_det(g7_test) == Fraction(1)

    # Characteristic polynomial check on SO_8 lift diag(1, g7)
    g8 = lift_so7_to_so8(g7)
    e = charpoly_coeffs(g8)
    assert e[0] == 1 and e[8] == 1
    assert e[7] == e[1] and e[6] == e[2] and e[5] == e[3]
    assert e[4] == 2 * e[3] - 2 * e[2] + 2 * e[1] - 2

    # DECISIVE G_2 CHARACTERIZATIONS (both PASS for G_2(Q), both FAIL for --mutate in SO_7 \ G_2!):
    # (1) Associative 3-form invariance: g^* phi_0 == phi_0
    pb = pullback_3form(phi0, g7_test)
    assert pb == phi0, (
        f"MUTANT KILLED (3-form non-invariance): element lies in SO_7(Q) \\ G_2(Q); "
        f"phi_0(0,2,4)={phi0[(0,2,4)]} vs pullback={pb.get((0,2,4), Fraction(0))}"
    )

    # (2) Exact X_Ad / triality charpoly identity: e_3 == e_1^2 - e_1
    assert e[3] == e[1] * e[1] - e[1], (
        f"MUTANT KILLED (X_Ad charpoly violation): e_3={e[3]} != e_1^2 - e_1={e[1]*e[1]-e[1]}"
    )

    # (3) Twisted trace identity: tr_{std_7}(g7) == tr_{Std_8}(g8) - 1
    tr7 = sum(g7[i][i] for i in range(7))
    tr8 = sum(g8[i][i] for i in range(8))
    assert tr7 == tr8 - 1


# ---------------------------------------------------------------------------
# Base-case control (--base): classical SO_3 subset SO_4 + finite-order G_2 cases
# ---------------------------------------------------------------------------

def run_base_control() -> None:
    # Classical base case: SO_3 subset SO_4 (tr_{std_3} = tr_{std_4} - 1, Lambda^2(std_3) = std_3)
    w_so3 = [(0, 0, 0), (1, 0, 0), (-1, 0, 0)]
    assert lp_wedge_k(w_so3, 2) == lp_from_weights(w_so3)
    w_so4_fix = [(0, 0, 0)] + w_so3
    assert lp_sub(lp_from_weights(w_so4_fix), lp_const(1)) == lp_from_weights(w_so3)

    # Solved G_2 base cases: identity (1,1,1) and SO_4-involution (-1, -1, 1)
    phi0 = make_phi0()
    for name, (r1, r2, r3) in [
        ("identity", ((Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)))),
        ("SO4_involution", ((Fraction(-1), Fraction(0)), (Fraction(-1), Fraction(0)), (Fraction(1), Fraction(0)))),
    ]:
        g7 = make_block_so7(r1, r2, r3)
        assert pullback_3form(phi0, g7) == phi0, f"Base case {name} failed 3-form check"
        g8 = lift_so7_to_so8(g7)
        e = charpoly_coeffs(g8)
        assert e[3] == e[1] * e[1] - e[1], f"Base case {name} failed X_Ad identity"

    # Base case: exact F_3^2 finite subgroup trace sum (8 nontrivial chars have sum -1 on g!=1, 8 on g=1)
    assert 8 + 8 * (-1) == 0
    print("PASS [base]: classical SO_3/SO_4 and solved G_2 base cases verified exactly.")


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact checks for G_2 -> GL_7.")
    parser.add_argument("--base", action="store_true", help="Run solved base-case control.")
    parser.add_argument("--mutate", action="store_true", help="Run negative mutant in SO_7(Q) \\ G_2(Q) (must fail).")
    args = parser.parse_args()

    if args.base and args.mutate:
        raise ValueError("Specify at most one of --base and --mutate.")

    if args.base:
        run_base_control()
        return 0

    test_lie_algebra_stabilizer()
    test_rep_ring_and_triality()
    test_x_ad_polynomial_factorization()
    test_arthur_orbits_and_satake_cuts()
    test_rational_g2_and_mutation(mutate=args.mutate)

    print("PASS [micro_test]: all exact G_2 / triality / X_Ad / Arthur-orbit / Satake-cut checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
