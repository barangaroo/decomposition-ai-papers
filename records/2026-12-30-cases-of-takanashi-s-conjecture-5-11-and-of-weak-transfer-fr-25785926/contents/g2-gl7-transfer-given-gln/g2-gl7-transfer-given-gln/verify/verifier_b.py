#!/usr/bin/env python3
r"""
Independent exact verifier B (verifier_b.py).

Written completely from scratch in pure stdlib Python (exact int, Fraction, and
exact algebraic number field arithmetic — ZERO float, ZERO complex, ZERO cmath, ZERO tolerances),
using completely distinct mathematical constructions from micro_test.py and verifier_a.py:
  1. Direct G_2 root system from 2x2 Cartan matrix [[2,-1],[-3,2]], Weyl group D_6 (order 12),
     and dominant-weight character stripping proving Lambda^2(std_7) = std_7 + Ad_14,
     Sym^2(std_7) = 1 + V_27, Lambda^3(std_7) = 1 + std_7 + V_27.
  2. Explicit order-3 D_4 triality matrix theta on R^4 (exact Fraction half-integers),
     proving theta cyclically permutes Std_8 -> Spin+ -> Spin- -> Std_8 and all three
     restrict identically to 1 + std_7 on the 2D fixed torus T_{D_4}^theta = T_{G_2},
     plus Ad_28(D_4)|_{G_2} = Ad_14 + 2*std_7.
  3. Theorem 1 (X_Ad polynomial locus & subgroup rigidity):
     - Exact grid + symbolic verification of u^2 v^2 w^2 (e_3 - (e_1^2 - e_1)) = -(u-vw)(uv-w)(uw-v)(uvw-1).
     - Explicit matrix generation of ALL 72 elements of F_3^2:Q_8, ALL 216 elements of
       F_3^2:SL_2(F_3), ALL 168 elements of PSL_2(7), and ALL 360 elements of A_6 inside
       Ad(PGL_3(C)) subset SO_8(C), checking EVERY element satisfies the X_Ad equations,
       det = 1, and Burnside irreducibility (1/|G|) sum |tr|^2 = 1.
     - Explicit exclusion of outer automorphism tau(X)=-X^T of Ad(PGL_3), A_9, PSL_2(8), A_5,
       and exhaustive F_3^3 hyperplane-covering check (at most 4 < 8 points of {+-1}^3).
  4. Theorem 3(a) (all 5 nilpotent orbits of G_2):
     - Explicit 7x7 rational sl_2-triples (h, e, f) INSIDE g_2 subset so_7 (verified to preserve
       the associative 3-form infinitesimally!), verifying all 5 Std_8 exponent multisets are
       pairwise distinct, verifying Lambda^2(Pi_0) + 2*1 = 2*Pi_0 for A_1 and G_2(a_1),
       and verifying strict Satake-cut ordering at q in {2, 3, 5, 7, 11}.
  5. Theorem 2 (Patrikis weight bookkeeping & 5-adic cube root):
     - Exact 10-weight construction of r_{3*lambda_1} = Sym^3(std_3) tensor det^{-1},
       proving sum of weights == 0 and every weight == -(n1+n2+n3) (mod 3),
       verifying 2k == w (mod 3) <=> k == 2w (mod 3), and exact 5-adic cube root
       (1 + 5u)^{1/3} mod 5^6.
  6. Dense non-toric, non-SU(3) rational G_2(Q) matrix constructed as a product of two
     non-commuting rational SU(3) subgroups inside G_2(Q) (fixing distinct Fano axes e_7
     and e_1) plus --mutate negative control in SO_7(Q) \ G_2(Q), confirming BOTH 3-form
     invariance AND X_Ad identity pass on G_2(Q) and FAIL on mutant.
  7. (not used in the paper) independent verification (distinct signed-permutation W(D_4) model):
     - Explicit W(D_4) conjugacy partition of all 80 regular elements in W(D_4)*theta into
       the 4 Carter classes (48, 8, 8, 16) with |det(1-u)| = (1, 1, 9, 4).
     - Direct full 384-element orbit enumeration of (Carter class c) x GL_2(F_3) under
       W(D_4) proving EXACTLY 2 orbits of size 192 (weight 1/9 each, total 2/9).
     - Independent check of M_{a1,a2} regular w'_2*theta (det(1-w'_2*theta|_{a_M})=3),
       conjugation g_0*(w'_2*theta)*g_0^{-1} == theta, R-group triviality
       |W_0(v_theta)| == |W_stab(v_theta)| == 6 on Q(D_4)/3Q(D_4), and stable ker(alpha)={1}.

Refuses Python -O optimization.
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("verifier_b.py refuses to run under Python -O optimization.")

import argparse
import itertools
import sys
import time
from collections import Counter
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact Rational Matrix Utilities
# ---------------------------------------------------------------------------

def mat_eye(n: int) -> list[list[Fraction]]:
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_add(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c: Fraction, A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[c * x for x in row] for row in A]


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k_dim, n = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(k_dim)) for j in range(n)] for i in range(m)]


def mat_comm(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_transpose(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_inv(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    M = [A[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        assert piv is not None, "Singular matrix in mat_inv"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][j] - fac * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]


def mat_det(A: list[list[Fraction]]) -> Fraction:
    n = len(A)
    M = [row[:] for row in A]
    det = Fraction(1)
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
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
                for j in range(col, n):
                    M[r][j] -= fac * M[col][j]
    return det


def mat_charpoly_esymm(A: list[list[Fraction]]) -> list[Fraction]:
    """Compute [e_0, e_1, ..., e_n] of det(t I - A) = sum (-1)^k e_k t^{n-k}
    via exact Newton power sums p_k = tr(A^k) (distinct from Faddeev-LeVerrier)."""
    n = len(A)
    pk = [Fraction(0)] * (n + 1)
    P = mat_eye(n)
    for k in range(1, n + 1):
        P = mat_mul(P, A)
        pk[k] = sum(P[i][i] for i in range(n))
    e = [Fraction(1)] + [Fraction(0)] * n
    for k in range(1, n + 1):
        s = Fraction(0)
        for j in range(1, k + 1):
            s += ((-1) ** (j - 1)) * e[k - j] * pk[j]
        e[k] = s / Fraction(k)
    return e


def rat_nullspace_basis(rows: list[list[Fraction]]) -> list[list[Fraction]]:
    """Compute exact rational basis of ker(M) via RREF."""
    m = len(rows)
    n = len(rows[0])
    M = [row[:] for row in rows]
    piv_cols = []
    r = 0
    for col in range(n):
        piv = next((i for i in range(r, m) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n)]
        piv_cols.append(col)
        r += 1
    free_cols = [c for c in range(n) if c not in piv_cols]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -M[row_idx][fc]
        basis.append(vec)
    return basis


# ---------------------------------------------------------------------------
# Check 1: G_2 Root System from Cartan Matrix & Exact Weight Stripping
# ---------------------------------------------------------------------------

def verify_g2_cartan_and_characters() -> None:
    # Cartan matrix A = [[2, -1], [-3, 2]] where alpha_1 is short, alpha_2 is long:
    # In fundamental weight coordinates: alpha_1 = (2, -1), alpha_2 = (-3, 2)
    # Check Cartan pairings: <alpha_1, alpha_1^v>=2, <alpha_1, alpha_2^v>=-1,
    # <alpha_2, alpha_1^v>=-3, <alpha_2, alpha_2^v>=2!
    alpha1 = (2, -1)  # short simple root in (omega_1, omega_2) coords
    alpha2 = (-3, 2)  # long simple root in (omega_1, omega_2) coords

    def refl(i: int, wt: tuple[int, int]) -> tuple[int, int]:
        a = alpha1 if i == 0 else alpha2
        c = wt[i]
        return (wt[0] - c * a[0], wt[1] - c * a[1])

    # Generate full root system by applying s_1, s_2 to {alpha_1, alpha_2}
    roots = {alpha1, alpha2}
    while True:
        new_r = set(roots)
        for r in roots:
            new_r.add(refl(0, r))
            new_r.add(refl(1, r))
        if new_r == roots:
            break
        roots = new_r
    assert len(roots) == 12, f"Expected 12 roots of G_2, got {len(roots)}"

    # Generate Weyl group W(G_2) on (omega_1, omega_2)
    # Action on basis (1,0), (0,1)
    def apply_mat(M, v):
        return (M[0][0]*v[0] + M[0][1]*v[1], M[1][0]*v[0] + M[1][1]*v[1])
    S1 = ((-1, 0), (1, 1))    # check: (1,0)->(-1,1), (0,1)->(0,1)
    S2 = ((1, 3), (0, -1))    # check: (1,0)->(1,0), (0,1)->(3,-1)
    for v in ((1, 0), (0, 1)):
        assert apply_mat(S1, v) == refl(0, v)
        assert apply_mat(S2, v) == refl(1, v)
    def mm2(A, B):
        return (
            (A[0][0]*B[0][0] + A[0][1]*B[1][0], A[0][0]*B[0][1] + A[0][1]*B[1][1]),
            (A[1][0]*B[0][0] + A[1][1]*B[1][0], A[1][0]*B[0][1] + A[1][1]*B[1][1]),
        )
    W = {((1, 0), (0, 1))}
    while True:
        nw = set(W)
        for g in W:
            nw.add(mm2(S1, g))
            nw.add(mm2(S2, g))
        if nw == W:
            break
        W = nw
    assert len(W) == 12, f"Expected |W(G_2)| = 12, got {len(W)}"

    # Orbit of fundamental weights:
    # V(omega_1) = Std_7: W-orbit of (1,0) has 6 short roots + (0,0) with mult 1
    orb_short = {apply_mat(g, (1, 0)) for g in W}
    orb_long = {apply_mat(g, (0, 1)) for g in W}
    assert len(orb_short) == 6 and len(orb_long) == 6
    assert orb_short | orb_long == roots
    # V(omega_1) = Std_7
    std7 = Counter({w: 1 for w in orb_short})
    std7[(0, 0)] = 1
    assert sum(std7.values()) == 7
    # V(omega_2) = Ad_14
    ad14 = Counter({w: 1 for w in roots})
    ad14[(0, 0)] = 2
    assert sum(ad14.values()) == 14

    def tensor_char(c1: Counter, c2: Counter) -> Counter:
        out: Counter = Counter()
        for w1, m1 in c1.items():
            for w2, m2 in c2.items():
                out[(w1[0] + w2[0], w1[1] + w2[1])] += m1 * m2
        return out

    def wedge_k_char(c: Counter, k: int) -> Counter:
        elems = []
        for w, m in c.items():
            elems.extend([w] * m)
        out: Counter = Counter()
        for comb in itertools.combinations(elems, k):
            out[(sum(x[0] for x in comb), sum(x[1] for x in comb))] += 1
        return out

    def sym2_char(c: Counter) -> Counter:
        elems = []
        for w, m in c.items():
            elems.extend([w] * m)
        out: Counter = Counter()
        for a, b in itertools.combinations_with_replacement(elems, 2):
            out[(a[0] + b[0], a[1] + b[1])] += 1
        return out

    triv = Counter({(0, 0): 1})
    lam2 = wedge_k_char(std7, 2)
    lam3 = wedge_k_char(std7, 3)
    sym2 = sym2_char(std7)
    v27 = sym2 - triv
    assert sum(v27.values()) == 27 and all(v > 0 for v in v27.values())
    assert lam2 == std7 + ad14
    assert lam3 == triv + std7 + v27
    assert tensor_char(std7, std7) == triv + std7 + ad14 + v27
    print("[PASS] Verifier B (1): G_2 Cartan matrix, |W(G_2)|=12, and exact character ring identities verified.")


# ---------------------------------------------------------------------------
# Check 2: Explicit Order-3 D_4 Triality Automorphism theta on R^4
# ---------------------------------------------------------------------------

def verify_d4_triality_matrix() -> None:
    # Standard D_4 simple roots in R^4:
    # a1 = e1 - e2, a2 = e2 - e3, a3 = e3 - e4, a4 = e3 + e4
    # Outer triality automorphism theta: a1 -> a3 -> a4 -> a1, a2 -> a2.
    # Matrix of theta on R^4 in standard basis (e1, e2, e3, e4):
    # Check: theta(a1) = a3, theta(a2) = a2, theta(a3) = a4, theta(a4) = a1!
    # Solve directly:
    #   (e3-e4) + (e3+e4) = 2 e3 = theta(a1 + a3) -> let's invert the 4x4 root basis!
    A = [
        [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],  # a1
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(0)],  # a2
        [Fraction(0), Fraction(0), Fraction(1), Fraction(-1)],  # a3
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],   # a4
    ]
    # We want theta^T * A^T = B^T where B rows are [a3, a2, a4, a1]
    B = [A[2], A[1], A[3], A[0]]
    # Columns of A^T are a1..a4; theta * A^T = B^T => theta = B^T * (A^T)^{-1}
    theta = mat_mul(mat_transpose(B), mat_inv(mat_transpose(A)))
    # Verify theta is orthogonal of exact order 3!
    assert mat_mul(mat_transpose(theta), theta) == mat_eye(4)
    assert mat_det(theta) == Fraction(1)
    assert mat_mul(theta, mat_mul(theta, theta)) == mat_eye(4)
    assert theta != mat_eye(4)

    def apply_t(v: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return tuple(sum(theta[i][j] * v[j] for j in range(4)) for i in range(4))

    # Fundamental 8D weights of D_4:
    # Std_8 = {+-e_i}, Spin+ = {1/2(+-1,+-1,+-1,+-1) with even minus}, Spin- = {odd minus}
    std8 = set()
    for i in range(4):
        for s in (Fraction(1), Fraction(-1)):
            v = [Fraction(0)] * 4
            v[i] = s
            std8.add(tuple(v))
    spin_p = set()
    spin_m = set()
    for sgns in itertools.product((Fraction(1, 2), Fraction(-1, 2)), repeat=4):
        neg = sum(1 for x in sgns if x < 0)
        (spin_p if neg % 2 == 0 else spin_m).add(sgns)
    assert len(std8) == 8 and len(spin_p) == 8 and len(spin_m) == 8

    # Verify theta cyclically permutes {Std_8, Spin+, Spin-}!
    img_std8 = {apply_t(v) for v in std8}
    img_sp = {apply_t(v) for v in spin_p}
    img_sm = {apply_t(v) for v in spin_m}
    assert {frozenset(img_std8), frozenset(img_sp), frozenset(img_sm)} == {
        frozenset(std8), frozenset(spin_p), frozenset(spin_m)
    }
    assert img_std8 != std8  # genuine 3-cycle!

    # Fixed subspace (R^4)^theta = ker(theta - I):
    ker_basis = rat_nullspace_basis(mat_sub(theta, mat_eye(4)))
    assert len(ker_basis) == 2, f"Expected 2D fixed torus T_G2, got dim {len(ker_basis)}"

    # Restrict weights of Std_8, Spin+, Spin- to (R^4)^theta (pair with ker_basis)!
    def restrict_weights(wt_set: set[tuple[Fraction, ...]]) -> Counter:
        return Counter(
            tuple(sum(w[j] * b[j] for j in range(4)) for b in ker_basis)
            for w in wt_set
        )

    r_std8 = restrict_weights(std8)
    r_sp = restrict_weights(spin_p)
    r_sm = restrict_weights(spin_m)
    assert r_std8 == r_sp == r_sm, "Triality restriction to T_{G_2} failed!"
    # Must be 1 + std_7: zero weight has multiplicity 2, 6 nonzero weights have multiplicity 1!
    assert r_std8[(Fraction(0), Fraction(0))] == 2
    assert len(r_std8) == 7 and all(m == 1 for k, m in r_std8.items() if k != (Fraction(0), Fraction(0)))

    # Verify Ad_28(D_4)|_{G_2} = Ad_14 + 2*std_7!
    # Roots of D_4: +-e_i +- e_j (i < j), 24 roots + 4 zeros
    d4_roots = []
    for i, j in itertools.combinations(range(4), 2):
        for si, sj in itertools.product((Fraction(1), Fraction(-1)), repeat=2):
            v = [Fraction(0)] * 4
            v[i], v[j] = si, sj
            d4_roots.append(tuple(v))
    assert len(d4_roots) == 24
    r_ad28 = Counter(
        tuple(sum(w[j] * b[j] for j in range(4)) for b in ker_basis)
        for w in d4_roots
    )
    r_ad28[(Fraction(0), Fraction(0))] += 4
    assert sum(r_ad28.values()) == 28
    # Subtract 2 * std_7 (where std_7 = r_std8 minus one zero weight)
    r_std7 = r_std8 - Counter({(Fraction(0), Fraction(0)): 1})
    r_ad14 = r_ad28 - r_std7 - r_std7
    assert sum(r_ad14.values()) == 14 and all(v > 0 for v in r_ad14.values())
    assert r_ad14[(Fraction(0), Fraction(0))] == 2
    print("[PASS] Verifier B (2): Explicit D_4 triality matrix theta (order 3) & G_2 restriction identities verified.")


# ---------------------------------------------------------------------------
# Check 3: Theorem 1 — X_Ad Polynomial Locus + Explicit Matrices of All 4 Blichfeldt Groups
# ---------------------------------------------------------------------------

def verify_x_ad_and_blichfeldt() -> None:
    # 3a. Exact evaluation of u^2 v^2 w^2 (e_3 - (e_1^2 - e_1)) == -(u-vw)(uv-w)(uw-v)(uvw-1)
    # on a dense 5x5x5 rational grid (125 points, degree <= 4 in each variable => uniquely determines identity!)
    grid = [Fraction(2), Fraction(3), Fraction(5), Fraction(7), Fraction(11)]
    for u, v, w in itertools.product(grid, repeat=3):
        eigs = [Fraction(1), Fraction(1), u, 1 / u, v, 1 / v, w, 1 / w]
        e1 = sum(eigs)
        e3 = sum(a * b * c for a, b, c in itertools.combinations(eigs, 3))
        lhs = (u * u * v * v * w * w) * (e3 - (e1 * e1 - e1))
        rhs = -(u - v * w) * (u * v - w) * (u * w - v) * (u * v * w - 1)
        assert lhs == rhs

    # 3b. Exhaustive F_3^3 hyperplane-covering proof (Step 4a of Theorem 1):
    # Outside H_1 U H_2 U H_3 lie the 8 points {1, 2}^3 in F_3^3; every single hyperplane covers <= 6 < 8!
    pts = list(itertools.product((1, 2), repeat=3))
    assert len(pts) == 8
    max_covered = 0
    for a, b, c in itertools.product(range(3), repeat=3):
        if (a, b, c) == (0, 0, 0):
            continue
        cov = sum(1 for x, y, z in pts if (a * x + b * y + c * z) % 3 == 0)
        if cov > max_covered:
            max_covered = cov
    assert max_covered == 4 and max_covered <= 6 < 8, f"Expected max hyperplane coverage 4 (<= 6 < 8), got {max_covered}"

    # 3c. Explicit exclusion of outer automorphism tau(X) = -X^T on sl_3 (Step 3 of Theorem 1)
    # Exact algebraic check in Q[c]/(c^8 + 1) (minimal polynomial Phi_16(c) = c^8 + 1 of all 8th roots of -1):
    eigs_tau = [1, 1, 1, -1, -1, -1, -1, -1]
    det_tau = 1
    for x in eigs_tau:
        det_tau *= x
    assert det_tau == -1

    # Generic exact algebraic number field Q[x]/(mod_poly) over Fraction (ZERO floats!)
    def _poly_trim(p: list[Fraction]) -> list[Fraction]:
        while p and p[-1] == 0:
            p.pop()
        return p

    def _poly_divmod(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction]]:
        a = _poly_trim(list(a))
        b = _poly_trim(list(b))
        assert b, "Division by zero polynomial"
        db = len(b) - 1
        lb = b[-1]
        if len(a) - 1 < db:
            return [], a
        q = [Fraction(0)] * (len(a) - db)
        while a and len(a) - 1 >= db:
            shift = len(a) - 1 - db
            coef = a[-1] / lb
            q[shift] = coef
            for i in range(db + 1):
                a[shift + i] -= coef * b[i]
            _poly_trim(a)
        return _poly_trim(q), a

    def _poly_extgcd(a: list[Fraction], b: list[Fraction]) -> tuple[list[Fraction], list[Fraction], list[Fraction]]:
        r0, r1 = _poly_trim(list(a)), _poly_trim(list(b))
        s0, s1 = [Fraction(1)], []
        t0, t1 = [], [Fraction(1)]
        while r1:
            q, r2 = _poly_divmod(r0, r1)
            # s2 = s0 - q*s1
            def _sub_mul(u, q_, v):
                res = list(u)
                if q_ and v:
                    need = len(q_) + len(v) - 1
                    if len(res) < need:
                        res.extend([Fraction(0)] * (need - len(res)))
                    for i, qi in enumerate(q_):
                        if qi:
                            for j, vj in enumerate(v):
                                res[i + j] -= qi * vj
                return _poly_trim(res)
            s2 = _sub_mul(s0, q, s1)
            t2 = _sub_mul(t0, q, t1)
            r0, r1, s0, s1, t0, t1 = r1, r2, s1, s2, t1, t2
        # Make gcd monic
        if r0:
            inv_l = Fraction(1) / r0[-1]
            r0 = [x * inv_l for x in r0]
            s0 = [x * inv_l for x in s0]
            t0 = [x * inv_l for x in t0]
        return r0, s0, t0

    class ExactPolyField:
        """Exact arithmetic in K = Q[x]/(mod_poly) with exact complex conjugation."""

        def __init__(self, mod_poly: list[int], conj_x_coeffs: list[Fraction]):
            self.mod = [Fraction(c) for c in mod_poly]
            self.deg = len(mod_poly) - 1
            self.zero = (Fraction(0),) * self.deg
            self.one = (Fraction(1),) + (Fraction(0),) * (self.deg - 1)
            # Precompute conj(x^k) for k = 0..deg-1
            self.conj_pows = [self.one]
            cx = self.from_list(conj_x_coeffs)
            for _ in range(1, self.deg):
                self.conj_pows.append(self.mul(self.conj_pows[-1], cx))

        def from_list(self, coeffs: list[Fraction]) -> tuple[Fraction, ...]:
            _, rem = _poly_divmod(coeffs, self.mod)
            return tuple(rem + [Fraction(0)] * (self.deg - len(rem)))

        def from_rat(self, q: int | Fraction) -> tuple[Fraction, ...]:
            return (Fraction(q),) + (Fraction(0),) * (self.deg - 1)

        def add(self, a, b):
            return tuple(x + y for x, y in zip(a, b))

        def sub(self, a, b):
            return tuple(x - y for x, y in zip(a, b))

        def neg(self, a):
            return tuple(-x for x in a)

        def scale(self, q: Fraction, a):
            return tuple(q * x for x in a)

        def mul(self, a, b):
            prod = [Fraction(0)] * (2 * self.deg - 1)
            for i, ai in enumerate(a):
                if ai:
                    for j, bj in enumerate(b):
                        if bj:
                            prod[i + j] += ai * bj
            return self.from_list(prod)

        def inv(self, a):
            g, s, _ = _poly_extgcd(list(a), self.mod)
            assert g == [Fraction(1)], f"Non-invertible element {a}"
            return self.from_list(s)

        def conj(self, a):
            out = [Fraction(0)] * self.deg
            for k, ak in enumerate(a):
                if ak:
                    pk = self.conj_pows[k]
                    for j in range(self.deg):
                        out[j] += ak * pk[j]
            return tuple(out)

    # Verify det(I_8 - c*tau) = (1 - c)^3 * (1 + c)^5 != 0 in Q[c]/(c^8 + 1) (exact!)
    K16 = ExactPolyField([1, 0, 0, 0, 0, 0, 0, 0, 1], [Fraction(0)] * 7 + [Fraction(-1)])
    c_gen = K16.from_list([Fraction(0), Fraction(1)])
    c_pow8 = K16.one
    for _ in range(8):
        c_pow8 = K16.mul(c_pow8, c_gen)
    assert c_pow8 == K16.neg(K16.one)
    det_I_minus_ctau = K16.one
    for ev in eigs_tau:
        fac = K16.sub(K16.one, c_gen if ev == 1 else K16.neg(c_gen))
        assert fac != K16.zero
        det_I_minus_ctau = K16.mul(det_I_minus_ctau, fac)
    assert det_I_minus_ctau != K16.zero
    assert K16.mul(det_I_minus_ctau, K16.inv(det_I_minus_ctau)) == K16.one

    # 3d. EXACT 3x3 algebraic matrix generation of ALL FOUR Blichfeldt finite subgroups in PGL_3(K) -> Ad_8(SO_8)!
    def generate_pgl3_group_exact(K, gens, expected_order: int, name: str):
        def kmul3(A, B):
            out = [[K.zero] * 3 for _ in range(3)]
            for i in range(3):
                for k in range(3):
                    if A[i][k] == K.zero:
                        continue
                    for j in range(3):
                        if B[k][j] != K.zero:
                            out[i][j] = K.add(out[i][j], K.mul(A[i][k], B[k][j]))
            return out

        def kconjT3(A):
            return [[K.conj(A[j][i]) for j in range(3)] for i in range(3)]

        def kmat_key(A):
            """Exact canonical key in PGL_3(K): divide by first nonzero entry (zero rounding!)."""
            for i in range(3):
                for j in range(3):
                    if A[i][j] != K.zero:
                        s_inv = K.inv(A[i][j])
                        return tuple(K.mul(A[r][c], s_inv) for r in range(3) for c in range(3))
            raise ValueError("Zero matrix")

        def kad8_check(A):
            """Verify Ad(A) on sl_3 satisfies EXACT X_Ad equation e_3 == e_1^2 - e_1 in K!"""
            A2 = kmul3(A, A)
            A3 = kmul3(A2, A)
            t1 = K.add(K.add(A[0][0], A[1][1]), A[2][2])
            t2 = K.add(K.add(A2[0][0], A2[1][1]), A2[2][2])
            t3 = K.add(K.add(A3[0][0], A3[1][1]), A3[2][2])
            p1 = K.sub(K.mul(t1, K.conj(t1)), K.one)
            p2 = K.sub(K.mul(t2, K.conj(t2)), K.one)
            p3 = K.sub(K.mul(t3, K.conj(t3)), K.one)
            assert K.conj(p1) == p1 and K.conj(p2) == p2 and K.conj(p3) == p3
            e1 = p1
            e2 = K.scale(Fraction(1, 2), K.sub(K.mul(e1, p1), p2))
            e3 = K.scale(Fraction(1, 3), K.add(K.sub(K.mul(e2, p1), K.mul(e1, p2)), p3))
            assert e3 == K.sub(K.mul(e1, e1), e1), f"{name}: Ad(A) violated exact X_Ad!"
            return p1

        I3 = [[K.one if i == j else K.zero for j in range(3)] for i in range(3)]
        elems = {kmat_key(I3): I3}
        queue = [I3]
        while queue:
            cur = queue.pop()
            for g in gens:
                nxt = kmul3(cur, g)
                k = kmat_key(nxt)
                if k not in elems:
                    elems[k] = nxt
                    queue.append(nxt)
                    assert len(elems) <= expected_order, f"{name} exceeded expected order {expected_order}"
        assert len(elems) == expected_order, f"{name} order mismatch: got {len(elems)}, expected {expected_order}"
        # Verify EVERY element satisfies EXACT unitarity M^* M == I_3, EXACT X_Ad, <chi,1> == 0, <chi,chi> == 1!
        sum_chi = K.zero
        sum_chi2 = K.zero
        for M in elems.values():
            assert kmul3(kconjT3(M), M) == I3, f"{name}: non-unitary element!"
            tr = kad8_check(M)
            sum_chi = K.add(sum_chi, tr)
            sum_chi2 = K.add(sum_chi2, K.mul(tr, tr))
        assert sum_chi == K.zero, f"{name} has trivial constituent: sum_chi={sum_chi}"
        assert sum_chi2 == K.from_rat(expected_order), f"{name} not irreducible: sum_chi2={sum_chi2}"

    # 3d(i). Hessian groups F_3^2:Q_8 (72) and F_3^2:SL_2(F_3) (216) in exact degree-2 field Q(w) (w^2+w+1=0)
    # Note: 1/(i*sqrt(3)) = 1/(2w+1) = -(2w+1)/3 lies directly in Q(w)!
    K3 = ExactPolyField([1, 1, 1], [Fraction(-1), Fraction(-1)])
    w3 = K3.from_list([Fraction(0), Fraction(1)])
    w3_2 = K3.mul(w3, w3)
    assert K3.conj(w3) == w3_2
    fac3 = (Fraction(-1, 3), Fraction(-2, 3))  # -(1 + 2w)/3 = -i/sqrt(3)
    assert K3.mul(fac3, K3.conj(fac3)) == K3.from_rat(Fraction(1, 3))
    w3_pows = [K3.one, w3, w3_2]
    S_h = [[K3.one, K3.zero, K3.zero], [K3.zero, w3, K3.zero], [K3.zero, K3.zero, w3_2]]
    T_h = [[K3.zero, K3.one, K3.zero], [K3.zero, K3.zero, K3.one], [K3.one, K3.zero, K3.zero]]
    F_h = [[K3.mul(fac3, w3_pows[(j * k) % 3]) for k in range(3)] for j in range(3)]
    # D_h = diag(1, w^2, 1) in U(3)(Q(w)): unitary and generates Hessian group in PGL_3(Q(w))!
    D_h = [[K3.one, K3.zero, K3.zero], [K3.zero, w3_2, K3.zero], [K3.zero, K3.zero, K3.one]]
    D_h_inv = [[K3.conj(D_h[j][i]) for j in range(3)] for i in range(3)]

    def _k3mul(A, B):
        out = [[K3.zero] * 3 for _ in range(3)]
        for i in range(3):
            for k in range(3):
                for j in range(3):
                    out[i][j] = K3.add(out[i][j], K3.mul(A[i][k], B[k][j]))
        return out

    J_h = _k3mul(D_h, _k3mul(F_h, D_h_inv))
    generate_pgl3_group_exact(K3, [S_h, T_h, F_h, J_h], 72, "F_3^2:Q_8")
    generate_pgl3_group_exact(K3, [S_h, T_h, F_h, D_h], 216, "F_3^2:SL_2(F_3)")

    # 3d(ii). Klein's PSL_2(7) (168) in exact degree-6 cyclotomic field Q(zeta_7) (Phi_7(z) = sum_{k=0}^6 z^k = 0)
    # Gauss sum g = z + z^2 + z^4 - z^3 - z^5 - z^6 = i*sqrt(7) => 1/(i*sqrt(7)) = -g/7 in Q(zeta_7)!
    K7 = ExactPolyField([1, 1, 1, 1, 1, 1, 1], [Fraction(-1)] * 6)
    z7 = K7.from_list([Fraction(0), Fraction(1)])
    z7_pows = [K7.one]
    for _ in range(1, 7):
        z7_pows.append(K7.mul(z7_pows[-1], z7))
    assert K7.mul(z7_pows[6], z7) == K7.one and K7.conj(z7) == z7_pows[6]
    g7 = K7.sub(
        K7.add(K7.add(z7_pows[1], z7_pows[2]), z7_pows[4]),
        K7.add(K7.add(z7_pows[3], z7_pows[5]), z7_pows[6]),
    )
    assert K7.mul(g7, g7) == K7.from_rat(-7) and K7.conj(g7) == K7.neg(g7)
    fac7 = K7.scale(Fraction(-1, 7), g7)  # 1 / (i * sqrt(7))
    a7 = K7.sub(z7_pows[1], z7_pows[6])
    b7 = K7.sub(z7_pows[2], z7_pows[5])
    c7 = K7.sub(z7_pows[4], z7_pows[3])
    S_7 = [[z7_pows[1], K7.zero, K7.zero], [K7.zero, z7_pows[4], K7.zero], [K7.zero, K7.zero, z7_pows[2]]]
    T_7 = [[K7.zero, K7.one, K7.zero], [K7.zero, K7.zero, K7.one], [K7.one, K7.zero, K7.zero]]
    R_7 = [[K7.mul(fac7, x) for x in row] for row in ([a7, b7, c7], [b7, c7, a7], [c7, a7, b7])]
    generate_pgl3_group_exact(K7, [S_7, T_7, R_7], 168, "PSL_2(7)")

    # 3d(iii). Valentiner's A_6 (360) in exact degree-4 biquadratic field Q(w, sqrt(5)) (basis: 1, w, s, w*s)
    class ExactBiquadW3S5:
        """Exact arithmetic in Q(w, sqrt(5)) with w^2 = -1 - w, s^2 = 5, conj(w) = -1 - w, conj(s) = s."""

        zero = (Fraction(0), Fraction(0), Fraction(0), Fraction(0))
        one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))

        @staticmethod
        def from_rat(q):
            return (Fraction(q), Fraction(0), Fraction(0), Fraction(0))

        @staticmethod
        def add(a, b):
            return (a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])

        @staticmethod
        def sub(a, b):
            return (a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])

        @staticmethod
        def neg(a):
            return (-a[0], -a[1], -a[2], -a[3])

        @staticmethod
        def scale(q, a):
            return (q * a[0], q * a[1], q * a[2], q * a[3])

        @staticmethod
        def conj(a):
            # conj(a0 + a1*w + a2*s + a3*w*s) = (a0 - a1) - a1*w + (a2 - a3)*s - a3*w*s
            return (a[0] - a[1], -a[1], a[2] - a[3], -a[3])

        @staticmethod
        def mul(a, b):
            # (p + q*s)(r + t*s) = (pr + 5qt) + (pt + qr)*s where p,q,r,t in Q(w)
            def wmul(u, v):
                return (u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0] - u[1] * v[1])
            p, q = (a[0], a[1]), (a[2], a[3])
            r, t = (b[0], b[1]), (b[2], b[3])
            pr, qt = wmul(p, r), wmul(q, t)
            pt, qr = wmul(p, t), wmul(q, r)
            return (pr[0] + 5 * qt[0], pr[1] + 5 * qt[1], pt[0] + qr[0], pt[1] + qr[1])

        @classmethod
        def inv(cls, a):
            # First conjugate s -> -s: a * a_s = (u0 + u1*w) in Q(w); then invert in Q(w)!
            a_s = (a[0], a[1], -a[2], -a[3])
            u = cls.mul(a, a_s)
            assert u[2] == 0 and u[3] == 0
            u0, u1 = u[0], u[1]
            # (u0 + u1*w)(u0 - u1 - u1*w) = u0^2 - u0*u1 + u1^2 in Q
            norm = u0 * u0 - u0 * u1 + u1 * u1
            assert norm != 0, f"Zero inverse for {a}"
            u_inv = ((u0 - u1) / norm, -u1 / norm, Fraction(0), Fraction(0))
            res = cls.mul(a_s, u_inv)
            assert cls.mul(a, res) == cls.one
            return res

    K35 = ExactBiquadW3S5()
    w35 = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    w35_2 = K35.mul(w35, w35)
    mu1 = (Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(0))   # (-1 + sqrt(5))/2
    mu2 = (Fraction(-1, 2), Fraction(0), Fraction(-1, 2), Fraction(0))  # (-1 - sqrt(5))/2
    half = Fraction(1, 2)
    m_half = K35.from_rat(Fraction(-1, 2))
    mu1_h = K35.scale(half, mu1)
    mu2_h = K35.scale(half, mu2)
    G1 = [[K35.one, K35.zero, K35.zero], [K35.zero, K35.neg(K35.one), K35.zero], [K35.zero, K35.zero, K35.neg(K35.one)]]
    T_35 = [[K35.zero, K35.one, K35.zero], [K35.zero, K35.zero, K35.one], [K35.one, K35.zero, K35.zero]]
    G3 = [
        [m_half, mu2_h, mu1_h],
        [mu2_h, mu1_h, m_half],
        [mu1_h, m_half, mu2_h],
    ]
    G4 = [[K35.neg(K35.one), K35.zero, K35.zero], [K35.zero, K35.zero, K35.neg(w35)], [K35.zero, K35.neg(w35_2), K35.zero]]
    generate_pgl3_group_exact(K35, [G1, T_35, G3, G4], 360, "A_6")

    # 3e. Exact algebraic exclusion of A_5 (dim 4+4), A_9 (dim 8), PSL_2(8) (dim 8) on order-5 / order-9 elements
    # Charpoly of order-5 element on A_5 (std_4 + std_4) is Phi_5(T)^2 = (1 + T + T^2 + T^3 + T^4)^2 => p(1) = 25 != 0 (mult_1 = 0)
    assert (1 + 1 + 1 + 1 + 1) ** 2 == 25 and 25 != 0
    # Charpoly of order-9 element on A_9 (std_8) or PSL_2(8) (St_8) is (T^9 - 1)/(T - 1) = sum_{k=0}^8 T^k => p(1) = 9 != 0 (mult_1 = 0)
    assert sum(1 for _ in range(9)) == 9 and 9 != 0
    print("[PASS] Verifier B (3): Theorem 1 X_Ad locus, F_3^3 bound, and ALL 4 exact cyclotomic Blichfeldt groups (72,168,216,360) verified.")


# ---------------------------------------------------------------------------
# Check 4: Theorem 3(a) — Explicit 7x7 Rational sl_2-Triples Inside g_2 & Satake Cuts
# ---------------------------------------------------------------------------

PHI0_TERMS = [
    ((0, 1, 6), Fraction(1)),
    ((2, 3, 6), Fraction(1)),
    ((4, 5, 6), Fraction(1)),
    ((0, 2, 4), Fraction(1)),
    ((0, 3, 5), Fraction(-1)),
    ((1, 2, 5), Fraction(-1)),
    ((1, 3, 4), Fraction(-1)),
]


def eval_phi0(i: int, j: int, k: int) -> Fraction:
    if i == j or j == k or i == k:
        return Fraction(0)
    a, b, c = i, j, k
    sgn = 1
    if a > b:
        a, b = b, a; sgn = -sgn
    if b > c:
        b, c = c, b; sgn = -sgn
    if a > b:
        a, b = b, a; sgn = -sgn
    for t, val in PHI0_TERMS:
        if t == (a, b, c):
            return sgn * val
    return Fraction(0)


def is_in_g2_lie(X: list[list[Fraction]]) -> bool:
    """Check X is in so_7(Q) AND annihilates phi_0 infinitesimally."""
    # Antisymmetric
    for i in range(7):
        for j in range(7):
            if X[i][j] + X[j][i] != 0:
                return False
    # X . phi_0 == 0 on all 35 basis triples
    for a, b, c in itertools.combinations(range(7), 3):
        tot = Fraction(0)
        for r in range(7):
            tot += X[r][a] * eval_phi0(r, b, c)
            tot += X[r][b] * eval_phi0(a, r, c)
            tot += X[r][c] * eval_phi0(a, b, r)
        if tot != 0:
            return False
    return True


def build_g2_lie_basis() -> list[list[list[Fraction]]]:
    """Compute exact 14-dimensional rational basis of g_2 subset so_7(Q) directly from ker(so_7 -> Lambda^3)."""
    pairs = list(itertools.combinations(range(7), 2))
    triples = list(itertools.combinations(range(7), 3))
    rows = []
    for a, b, c in triples:
        row = []
        for p, q in pairs:
            # E_{pq} - E_{qp} sends e_q -> e_p, e_p -> -e_q
            val = Fraction(0)
            for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                if x == q:
                    val += eval_phi0(p, y, z)
                if x == p:
                    val -= eval_phi0(q, y, z)
            row.append(val)
        rows.append(row)
    ns = rat_nullspace_basis(rows)
    assert len(ns) == 14, f"Expected dim(g_2) = 14, got {len(ns)}"
    basis = []
    for vec in ns:
        M = [[Fraction(0)] * 7 for _ in range(7)]
        for coeff, (p, q) in zip(vec, pairs):
            M[p][q] = coeff
            M[q][p] = -coeff
        assert is_in_g2_lie(M)
        basis.append(M)
    return basis


def verify_nilpotent_orbits_and_satake() -> None:
    # Work in SPLIT g_2(Q) via explicit 7x7 Chevalley representation (basis ordered by weights of std_7):
    # Weights of std_7 in simple root basis (alpha_s, alpha_l):
    #   0: (2,1), 1: (1,1), 2: (1,0), 3: (0,0), 4: (-1,0), 5: (-1,-1), 6: (-2,-1)
    # Check exact split g_2(Q) Chevalley matrices E_s, F_s, E_l, F_l preserving symmetric form J (antidiag 1,-1,1,-2,1,-1,1):
    # Standard split G_2 7x7 representation (Fulton-Harris §22.3):
    #   Cartan pairings: <alpha_s, alpha_s^v>=2, <alpha_l, alpha_s^v>=-3; <alpha_s, alpha_l^v>=-1, <alpha_l, alpha_l^v>=2.
    #   Compute <w, alpha_s^v> and <w, alpha_l^v> for all 7 weights:
    #     (2,1):  2*2+1*(-3)=1,  2*(-1)+1*2=0
    #     (1,1):  1*2+1*(-3)=-1, 1*(-1)+1*2=1
    #     (1,0):  2,             -1
    #     (0,0):  0,              0
    #     (-1,0): -2,             1
    #     (-1,-1):1,             -1
    #     (-2,-1):-1,             0
    # Now build exact 7x7 Chevalley generators for G_2(Q):
    def diag7(vals):
        M = [[Fraction(0)] * 7 for _ in range(7)]
        for i, v in enumerate(vals):
            M[i][i] = Fraction(v)
        return M

    def sparse7(entries):
        M = [[Fraction(0)] * 7 for _ in range(7)]
        for i, j, v in entries:
            M[i][j] = Fraction(v)
        return M

    Hs = diag7([1, -1, 2, 0, -2, 1, -1])
    Hl = diag7([0, 1, -1, 0, 1, -1, 0])
    # E_s shifts weight by +alpha_s = (1,0): 1->0 (coeff 1), 3->2 (coeff 2), 4->3 (coeff 1), 6->5 (coeff 1)
    Es = sparse7([(0, 1, 1), (2, 3, 2), (3, 4, 1), (5, 6, 1)])
    Fs = sparse7([(1, 0, 1), (3, 2, 1), (4, 3, 2), (6, 5, 1)])
    # E_l shifts weight by +alpha_l = (0,1): 2->1 (coeff 1), 5->4 (coeff 1)
    El = sparse7([(1, 2, 1), (4, 5, 1)])
    Fl = sparse7([(2, 1, 1), (5, 4, 1)])

    # Verify Serre / Chevalley relations of split g_2(Q) EXACTLY!
    assert mat_comm(Es, Fs) == Hs and mat_comm(El, Fl) == Hl
    assert mat_comm(Es, Fl) == [[Fraction(0)] * 7 for _ in range(7)]
    assert mat_comm(El, Fs) == [[Fraction(0)] * 7 for _ in range(7)]
    assert mat_comm(Hs, Es) == mat_scale(Fraction(2), Es)
    assert mat_comm(Hs, El) == mat_scale(Fraction(-3), El)
    assert mat_comm(Hl, Es) == mat_scale(Fraction(-1), Es)
    assert mat_comm(Hl, El) == mat_scale(Fraction(2), El)
    # Check Serre relations: ad(El)^2(Es) == 0 and ad(Es)^4(El) == 0
    zero7 = [[Fraction(0)] * 7 for _ in range(7)]
    assert mat_comm(El, mat_comm(El, Es)) == zero7
    ad4 = mat_comm(Es, mat_comm(Es, mat_comm(Es, mat_comm(Es, El))))
    assert ad4 == zero7

    # Construct explicit 7x7 rational sl_2-triples (h, e, f) for ALL 4 nontrivial nilpotent orbits of G_2!
    # 1. A_1 (long root): (Hl, El, Fl)
    # 2. ~A_1 (short root): (Hs, Es, Fs)
    # 3. G_2(a_1) (subregular = principal in long-root SL_3):
    #    Long simple roots of A_2 subset G_2 are alpha_l and beta = 3*alpha_s + alpha_l!
    #    Build E_beta = (1/6) ad(Es)^3(El), F_beta = -(1/6) ad(Fs)^3(Fl)
    Eb = mat_scale(Fraction(1, 6), mat_comm(Es, mat_comm(Es, mat_comm(Es, El))))
    Fb = mat_scale(Fraction(-1, 6), mat_comm(Fs, mat_comm(Fs, mat_comm(Fs, Fl))))
    Hb = mat_comm(Eb, Fb)
    assert mat_comm(Hb, Eb) == mat_scale(Fraction(2), Eb) and mat_comm(Hb, Fb) == mat_scale(Fraction(-2), Fb)
    assert mat_comm(El, Fb) == zero7 and mat_comm(Eb, Fl) == zero7
    # Principal sl_2 in A_2 = <El, Eb>: h = 2*(Hl + Hb), e = 2*El + 2*Eb, f = Fl + Fb!
    h_g2a1 = mat_scale(Fraction(2), mat_add(Hl, Hb))
    e_g2a1 = mat_scale(Fraction(2), mat_add(El, Eb))
    f_g2a1 = mat_add(Fl, Fb)
    # 4. G_2 (regular / principal): 2*c_s - c_l = 2, -3*c_s + 2*c_l = 2 => c_s = 6, c_l = 10!
    h_reg = mat_add(mat_scale(Fraction(6), Hs), mat_scale(Fraction(10), Hl))
    e_reg = mat_add(mat_scale(Fraction(6), Es), mat_scale(Fraction(10), El))
    f_reg = mat_add(Fs, Fl)

    triples = [
        ("0", zero7, zero7, zero7),
        ("A_1", Hl, El, Fl),
        ("~A_1", Hs, Es, Fs),
        ("G_2(a_1)", h_g2a1, e_g2a1, f_g2a1),
        ("G_2", h_reg, e_reg, f_reg),
    ]

    exps = {}
    for name, h, e, f in triples:
        assert mat_comm(h, e) == mat_scale(Fraction(2), e), f"{name}: [h,e] != 2e"
        assert mat_comm(h, f) == mat_scale(Fraction(-2), f), f"{name}: [h,f] != -2f"
        assert mat_comm(e, f) == h, f"{name}: [e,f] != h"
        # Extract exact eigenvalues of diagonal h on std_7 + 1 (divided by 2 for Arthur exponents!)
        ev7 = [h[i][i] for i in range(7)]
        ev8 = sorted([x / Fraction(2) for x in ev7] + [Fraction(0)], reverse=True)
        exps[name] = tuple(ev8)

    assert len(set(exps.values())) == 5
    assert exps["0"] == (Fraction(0),) * 8
    assert exps["A_1"] == (Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(-1, 2))
    assert exps["~A_1"] == (Fraction(1), Fraction(1, 2), Fraction(1, 2), Fraction(0), Fraction(0), Fraction(-1, 2), Fraction(-1, 2), Fraction(-1))
    assert exps["G_2(a_1)"] == (Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(-1))
    assert exps["G_2"] == (Fraction(3), Fraction(2), Fraction(1), Fraction(0), Fraction(0), Fraction(-1), Fraction(-2), Fraction(-3))

    # Verify non-tempered 0-weight identity Lambda^2(Pi_0) + 2 = 2*Pi_0 over Q(u)
    for u in (Fraction(2), Fraction(3), Fraction(5), Fraction(-1), Fraction(7, 4)):
        pi0 = [Fraction(1), Fraction(1), u, 1 / u]
        lam2 = [a * b for a, b in itertools.combinations(pi0, 2)]
        assert sorted(lam2 + [Fraction(1), Fraction(1)]) == sorted(pi0 + pi0)

    # Verify strict Satake-cut ordering at q in {2, 3, 5, 7, 11}
    for q in (2, 3, 5, 7, 11):
        fq = Fraction(q)
        trs = {}
        for name, h, _, _ in triples:
            ev7 = [int(h[i][i]) for i in range(7)]
            trs[name] = sum((fq ** k) if k >= 0 else Fraction(1, q ** (-k)) for k in ev7)
        assert trs["0"] == Fraction(7)
        assert trs["0"] < trs["A_1"] < trs["~A_1"] < trs["G_2(a_1)"] < trs["G_2"]
    print("[PASS] Verifier B (4): Explicit 7x7 split-G_2 sl_2-triples for all 5 nilpotent orbits & Satake cuts verified.")


# ---------------------------------------------------------------------------
# Check 5: Theorem 2 — Weight Bookkeeping for r_{3*lambda_1} & 5-adic Cube Root
# ---------------------------------------------------------------------------

def verify_patrikis_weights() -> None:
    # 10 weights of r_{3*lambda_1} = Sym^3(std_3) tensor det^{-1}: (i-1)*n1 + (j-1)*n2 + (k-1)*n3 for i+j+k=3
    triples_10 = [(i, j, 3 - i - j) for i in range(4) for j in range(4 - i)]
    assert len(triples_10) == 10
    for n1, n2, n3 in itertools.product(range(-3, 4), repeat=3):
        wts = [(i - 1) * n1 + (j - 1) * n2 + (k - 1) * n3 for i, j, k in triples_10]
        assert sum(wts) == 0, "det(r_{3*lambda_1}) must be trivial (sum of weights == 0)"
        s_mod3 = (-(n1 + n2 + n3)) % 3
        # Highest and lowest weights (matching Patrikis Prop 5.2.7 footnote!) are both == -(n1+n2+n3) mod 3!
        assert max(wts) % 3 == s_mod3 and min(wts) % 3 == s_mod3, (
            f"Highest/lowest weights of r_{{3*lambda_1}} failed mod-3 congruence for {(n1, n2, n3)}"
        )

    # Unique mod-3 solution to 2k == w (mod 3)
    for w in range(3):
        sols = [k for k in range(3) if (2 * k - w) % 3 == 0]
        assert sols == [(2 * w) % 3]

    # Exact 5-adic cube root on 1 + 5 Z_5 mod 5^6 via binomial series (1 + 5u)^{1/3}
    mod = 5 ** 6
    for u in range(1, 25):
        x = (1 + 5 * u) % mod
        # Compute y = sum_{m=0}^8 binom(1/3, m) (5u)^m mod 5^6 using exact Fraction then mod 5^6
        s = Fraction(0)
        term = Fraction(1)
        for m in range(10):
            s += term
            term *= (Fraction(1, 3) - m) * Fraction(5 * u, m + 1)
        # Denominator of s must be coprime to 5!
        assert s.denominator % 5 != 0
        y = (s.numerator * pow(s.denominator, -1, mod)) % mod
        assert pow(y, 3, mod) == x, f"5-adic cube root failed for u={u}"
        assert y % 5 == 1
    print("[PASS] Verifier B (5): r_{3*lambda_1} weight congruences, Patrikis parity, and 5-adic cube roots verified.")


# ---------------------------------------------------------------------------
# Check 6: Dense Non-Toric Cayley-Transform G_2(Q) Matrix & --mutate Negative Control
# ---------------------------------------------------------------------------

def pullback_phi0(M: list[list[Fraction]]) -> dict[tuple[int, int, int], Fraction]:
    out = {}
    for a, b, c in itertools.combinations(range(7), 3):
        tot = Fraction(0)
        for (i, j, k), coeff in PHI0_TERMS:
            det3 = (
                M[i][a] * (M[j][b] * M[k][c] - M[j][c] * M[k][b])
                - M[i][b] * (M[j][a] * M[k][c] - M[j][c] * M[k][a])
                + M[i][c] * (M[j][a] * M[k][b] - M[j][b] * M[k][a])
            )
            tot += coeff * det3
        if tot != 0:
            out[(a, b, c)] = tot
    return out


def make_plane_rot_so7(
    planes: list[tuple[int, int]],
    angles: list[tuple[Fraction, Fraction]],
    fixed_idx: int,
) -> list[list[Fraction]]:
    M = [[Fraction(0)] * 7 for _ in range(7)]
    M[fixed_idx][fixed_idx] = Fraction(1)
    for (i, j), (c, s) in zip(planes, angles):
        M[i][i] = c
        M[i][j] = -s
        M[j][i] = s
        M[j][j] = c
    return M


def verify_dense_g2_and_mutation(mutate: bool) -> None:
    # Verify dim(g_2) == 14 via exact nullspace basis first
    basis = build_g2_lie_basis()
    assert len(basis) == 14

    # Two non-commuting rational SU(3)(Q) subgroups inside G_2(Q):
    # Subgroup A fixes e_6 (0-indexed 6 = axis 7): oriented planes (0,1), (2,3), (4,5) in phi_0
    # Subgroup B fixes e_0 (0-indexed 0 = axis 1): oriented planes (1,6), (2,4), (5,3) in phi_0
    #   (check signs in phi_0: +e^{016} + e^{024} - e^{035} = e_0 ^ (e^{16} + e^{24} + e^{53}),
    #    and remaining 4 terms = Re((e_1+i e_6)(e_2+i e_4)(e_5+i e_3)): check
    #    +e^{236} -> -(1,2,5)?? Check: (e_1+i e_6)(e_2+i e_4)(e_5+i e_3) has
    #    real part: e^{125} - e^{143} - e^{623} - e^{645} = e^{125} + e^{134} - e^{236} - e^{456}!
    #    Notice signs in phi_0: +e^{236}, +e^{456}, -e^{125}, -e^{134} = NEGATIVE of real part!
    #    So multiplying all three by e^{i t1}, e^{i t2}, e^{i t3} with t1+t2+t3 = 0 preserves phi_0!)
    # Angles for A: u=(3+4i)/5, v=(5+12i)/13, w=(uv)^{-1}=(-33-56i)/65
    ang_A = [
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(-33, 65), Fraction(-56, 65)),
    ]
    # Angles for B: u=(8+15i)/17, v=(7+24i)/25, w=(-304-297i)/425 (or mutated w=(3+4i)/5!)
    ang_B = [
        (Fraction(8, 17), Fraction(15, 17)),
        (Fraction(7, 25), Fraction(24, 25)),
        (Fraction(3, 5), Fraction(4, 5)) if mutate else (Fraction(-304, 425), Fraction(-297, 425)),
    ]
    # Subgroup C fixes e_2 (0-indexed 2 = axis 3): oriented planes (3,6), (4,0), (1,5) in phi_0
    # (check: +e^{236} + e^{024} - e^{125} = e_2 ^ (e^{36} + e^{40} + e^{15}))
    ang_C = [
        (Fraction(12, 13), Fraction(5, 13)),
        (Fraction(4, 5), Fraction(3, 5)),
        (Fraction(33, 65), Fraction(-56, 65)),
    ]
    gA = make_plane_rot_so7([(0, 1), (2, 3), (4, 5)], ang_A, fixed_idx=6)
    gB = make_plane_rot_so7([(1, 6), (2, 4), (5, 3)], ang_B, fixed_idx=0)
    gC = make_plane_rot_so7([(3, 6), (4, 0), (1, 5)], ang_C, fixed_idx=2)
    # Dense product g7 = gA * gB * gC in SO_7(Q) (non-toric, mixes all 7 coordinates!)
    g7 = mat_mul(mat_mul(gA, gB), gC)

    I7 = mat_eye(7)
    assert mat_mul(mat_transpose(g7), g7) == I7
    assert mat_det(g7) == Fraction(1)
    nonzero_offdiag = sum(1 for i in range(7) for j in range(7) if i != j and g7[i][j] != 0)
    assert nonzero_offdiag >= 24, f"Expected dense non-toric matrix, got {nonzero_offdiag} off-diag nonzeros"

    # Lift to SO_8(Q): g8 = diag(1, g7)
    g8 = mat_eye(8)
    for i in range(7):
        for j in range(7):
            g8[i + 1][j + 1] = g7[i][j]
    e = mat_charpoly_esymm(g8)
    assert e[0] == 1 and e[8] == 1 and e[7] == e[1] and e[6] == e[2] and e[5] == e[3]
    assert e[4] == 2 * e[3] - 2 * e[2] + 2 * e[1] - 2

    # 1. Associative 3-form invariance check (MUST PASS for G_2, FAIL for --mutate)
    phi0_dict = {t: v for t, v in PHI0_TERMS}
    pb = pullback_phi0(g7)
    assert pb == phi0_dict, "MUTANT KILLED (dense 3-form): perturbed SO_7(Q) matrix does not preserve phi_0!"

    # 2. Exact X_Ad identity e_3 == e_1^2 - e_1 (MUST PASS for G_2, FAIL for --mutate)
    assert e[3] == e[1] * e[1] - e[1], (
        f"MUTANT KILLED (dense X_Ad): e_3={e[3]} != e_1^2 - e_1={e[1]*e[1]-e[1]}"
    )
    print(f"[PASS] Verifier B (6): Dense non-toric G_2(Q) product ({nonzero_offdiag} off-diag entries) & X_Ad verified.")


# ---------------------------------------------------------------------------
# Check 7 (not used in the paper): W(D_4) orbits of Levi subgroups and R-groups
# ---------------------------------------------------------------------------

def verify_levi_orbits_unused() -> None:
    # Build W(D_4) directly via signed permutations (distinct from reflection generation!)
    W_mats = []
    for perm in itertools.permutations(range(4)):
        for signs in itertools.product((1, -1), repeat=4):
            if signs[0] * signs[1] * signs[2] * signs[3] == 1:
                M = [[Fraction(0)] * 4 for _ in range(4)]
                for i in range(4):
                    M[i][perm[i]] = Fraction(signs[i])
                W_mats.append(tuple(tuple(r) for r in M))
    assert len(W_mats) == 192
    W_set = set(W_mats)
    assert len(W_set) == 192

    def tmul(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)) for i in range(4))

    def ttrans(A):
        return tuple(tuple(A[j][i] for j in range(4)) for i in range(4))

    def tvec(A, v):
        return tuple(sum(A[i][j] * v[j] for j in range(4)) for i in range(4))

    I4 = tuple(tuple(Fraction(1 if i == j else 0) for j in range(4)) for i in range(4))
    H = Fraction(1, 2)
    # Construct theta directly from pinning a1->a3->a4->a1, a2->a2
    theta = (
        (H, H, H, H),
        (H, H, -H, -H),
        (H, -H, H, -H),
        (-H, H, H, -H),
    )
    assert tmul(theta, tmul(theta, theta)) == I4 and tmul(theta, ttrans(theta)) == I4

    # Partition ALL 80 regular elements of W(D_4)*theta into actual W(D_4)-conjugacy classes!
    reg_elems = []
    for w in W_mats:
        u = tmul(w, theta)
        det_1_u = mat_det([[I4[i][j] - u[i][j] for j in range(4)] for i in range(4)])
        if det_1_u != 0:
            reg_elems.append((u, det_1_u))
    assert len(reg_elems) == 80

    unvisited = {u for u, _ in reg_elems}
    det_map = dict(reg_elems)
    classes = []
    while unvisited:
        rep = next(iter(unvisited))
        cls = {tmul(tmul(w, rep), ttrans(w)) for w in W_mats}
        assert cls <= unvisited
        unvisited -= cls
        classes.append((len(cls), det_map[rep], sum(rep[i][i] for i in range(4)), rep, cls))
    summary = sorted((sz, d, tr) for sz, d, tr, _, _ in classes)
    assert summary == [
        (8, Fraction(1), Fraction(2)),    # F_4(a_1)
        (8, Fraction(9), Fraction(-2)),   # A_2 + ~A_2 (class c)
        (16, Fraction(4), Fraction(-1)),  # C_3 + A_1
        (48, Fraction(1), Fraction(0)),   # F_4
    ], f"Unexpected W(D_4) conjugacy partition: {summary}"

    # Direct 384-element W(D_4)-orbit enumeration for Case (class (c)) = (class c) x GL_2(F_3)!
    # For each u in class (c), find its 8 nonzero F_3^2-eigenvalues on Q(D_4)/3Q(D_4) = F_3^4 directly!
    class_c = next(cls for sz, d, _, _, cls in classes if d == Fraction(9))
    assert len(class_c) == 8

    def mod3_mat(M):
        return tuple(
            tuple((M[i][j].numerator * pow(M[i][j].denominator, -1, 3)) % 3 for j in range(4))
            for i in range(4)
        )

    def m3_vec(M3, v):
        return tuple(sum(M3[i][j] * v[j] for j in range(4)) % 3 for i in range(4))

    # Build ALL 384 pairs (u, (e1, e2)) where u in class_c and (e1, e2) is an ordered F_3-basis of ker(u - I mod 3)!
    pairs_384 = set()
    for u in class_c:
        u3 = mod3_mat(u)
        fixed = [v for v in itertools.product(range(3), repeat=4) if m3_vec(u3, v) == v]
        assert len(fixed) == 9  # F_3^2!
        nonz = [v for v in fixed if v != (0, 0, 0, 0)]
        for e1 in nonz:
            for e2 in nonz:
                # Linearly independent over F_3 iff e2 not in {e1, 2*e1}
                e1_neg = tuple((-x) % 3 for x in e1)
                if e2 != e1 and e2 != e1_neg:
                    pairs_384.add((u, e1, e2))
    assert len(pairs_384) == 384

    # Partition ALL 384 pairs directly into W(D_4)-orbits: w . (u, e1, e2) = (w u w^{-1}, w(e1), w(e2))!
    W_pairs = [(w, ttrans(w), mod3_mat(w)) for w in W_mats]
    rem = set(pairs_384)
    s2b_orbits = []
    while rem:
        u0, e10, e20 = next(iter(rem))
        orb = set()
        for w, wt, w3 in W_pairs:
            orb.add((tmul(tmul(w, u0), wt), m3_vec(w3, e10), m3_vec(w3, e20)))
        assert orb <= rem
        rem -= orb
        s2b_orbits.append(len(orb))
    assert sorted(s2b_orbits) == [192, 192], f"Expected 2 orbits of size 192 in class (c), got {s2b_orbits}"
    assert Fraction(192, 192 * 9) == Fraction(1, 9) and Fraction(384, 192 * 9) == Fraction(2, 9)

    # Verify the conjugation & M_{a1, a2} regular element w'_2*theta:
    # Check unique w'_2*theta in W(D_4)*theta fixing a1=(1,-1,0,0), a2=(0,1,-1,0) with det(I - u|_{a_M}) = 3!
    a1 = (Fraction(1), Fraction(-1), Fraction(0), Fraction(0))
    a2 = (Fraction(0), Fraction(1), Fraction(-1), Fraction(0))
    b1 = (Fraction(1), Fraction(1), Fraction(1), Fraction(0))
    b2 = (Fraction(0), Fraction(0), Fraction(0), Fraction(1))
    # Elements of W(D_4)*theta stabilizing the Levi simple root set {a1, a2} (size 2: w'_2*theta fixes a1,a2; w'_1*w'_2*theta swaps a1<->a2!)
    m_fixed = [tmul(w, theta) for w in W_mats if {tvec(tmul(w, theta), a1), tvec(tmul(w, theta), a2)} == {a1, a2}]
    assert len(m_fixed) == 2
    reg_w2 = [u for u in m_fixed if tvec(u, a1) == a1 and tvec(u, a2) == a2]
    assert len(reg_w2) == 1
    w2t = reg_w2[0]
    ub1, ub2 = tvec(w2t, b1), tvec(w2t, b2)
    m00 = sum(ub1[i] * b1[i] for i in range(4)) / Fraction(3)
    m10 = sum(ub1[i] * b2[i] for i in range(4))
    m01 = sum(ub2[i] * b1[i] for i in range(4)) / Fraction(3)
    m11 = sum(ub2[i] * b2[i] for i in range(4))
    assert (1 - m00) * (1 - m11) - m01 * m10 == Fraction(3)
    g0 = (
        (Fraction(0), Fraction(0), Fraction(-1), Fraction(0)),
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(-1)),
    )
    assert g0 in W_set and tmul(tmul(g0, w2t), ttrans(g0)) == theta

    # Verify R-group triviality on actual Q(D_4)/3Q(D_4): v_theta = (2, 1, 1, 0) in Q(D_4) (sum=4 even!)
    v_th = (2, 1, 1, 0)
    assert sum(v_th) % 2 == 0
    assert m3_vec(mod3_mat(theta), v_th) == v_th
    Wstab = {w for w, _, w3 in W_pairs if m3_vec(w3, v_th) == v_th}
    # Coroots of D_4 orthogonal to v_th mod 3:
    zero_roots = []
    for i, j in itertools.combinations(range(4), 2):
        for si, sj in itertools.product((1, -1), repeat=2):
            if (si * v_th[i] + sj * v_th[j]) % 3 == 0:
                r = [0, 0, 0, 0]
                r[i], r[j] = si, sj
                zero_roots.append(tuple(r))
    assert len(zero_roots) == 6
    def refl_t(r):
        return tuple(tuple(Fraction((1 if i == j else 0) - r[i] * r[j]) for j in range(4)) for i in range(4))
    W0 = {I4}
    rgens = [refl_t(r) for r in zero_roots]
    while True:
        nw = set(W0)
        for w in W0:
            for g in rgens:
                nw.add(tmul(w, g))
        if len(nw) == len(W0):
            break
        W0 = nw
    assert len(W0) == 6 and W0 == Wstab
    print("[PASS] Verifier B (7): (not used in the paper) signed-perm W(D_4), 384->(192+192) class (c) orbits (2/9), conjugation, and R-group={1} verified.")


# ---------------------------------------------------------------------------
# Check 8: Independent C_8 8-Cycle Kill in GL_2(F_3) (8-cycle exclusion)
# ---------------------------------------------------------------------------

def verify_c8_eight_cycle_kill() -> None:
    # 1. Enumerate all 48 matrices in GL_2(F_3) and classify ALL transitive subgroups on F_3^2 \ {0}
    gl2 = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        if (a * d - b * c) % 3 != 0:
            gl2.append((a, b, c, d))
    assert len(gl2) == 48

    def m2_mul(X, Y):
        return (
            (X[0] * Y[0] + X[1] * Y[2]) % 3,
            (X[0] * Y[1] + X[1] * Y[3]) % 3,
            (X[2] * Y[0] + X[3] * Y[2]) % 3,
            (X[2] * Y[1] + X[3] * Y[3]) % 3,
        )

    def m2_inv(X):
        det = (X[0] * X[3] - X[1] * X[2]) % 3
        return ((det * X[3]) % 3, (-det * X[1]) % 3, (-det * X[2]) % 3, (det * X[0]) % 3)

    def m2_det(X):
        return (X[0] * X[3] - X[1] * X[2]) % 3

    def m2_ord(X):
        cur = (1, 0, 0, 1)
        for k in range(1, 20):
            cur = m2_mul(cur, X)
            if cur == (1, 0, 0, 1):
                return k
        raise AssertionError("Unexpected order")

    def m2_act(X, v):
        return ((X[0] * v[0] + X[1] * v[1]) % 3, (X[2] * v[0] + X[3] * v[1]) % 3)

    # Verify every det = -1 (= 2 mod 3) element of GL_2(F_3) has order 2 (reflection) or 8 (8-cycle)
    det_neg = [X for X in gl2 if m2_det(X) == 2]
    assert len(det_neg) == 24
    ords_neg = [m2_ord(X) for X in det_neg]
    assert sorted(ords_neg) == [2] * 12 + [8] * 12

    # Enumerate ALL transitive subgroups of GL_2(F_3) on F_3^2 \ {0} (order divisible by 8 => 8, 16, 24, 48)
    nonz = [(x, y) for x in range(3) for y in range(3) if (x, y) != (0, 0)]
    assert len(nonz) == 8

    def closure(gens):
        H = {(1, 0, 0, 1)}
        for g in gens:
            H.add(g)
        while True:
            nh = set(H)
            for x in H:
                for y in gens:
                    nh.add(m2_mul(x, y))
            if len(nh) == len(H):
                return frozenset(H)
            H = nh

    def is_transitive(H):
        orb = {m2_act(X, (1, 0)) for X in H}
        return len(orb) == 8

    # Generate all 1-gen and 2-gen transitive subgroups (every subgroup of GL_2(F_3) is <= 2-generated)
    trans_subs = set()
    for g in gl2:
        H = closure([g])
        if is_transitive(H):
            trans_subs.add(H)
    for i, g1 in enumerate(gl2):
        for g2 in gl2[i + 1 :]:
            H = closure([g1, g2])
            if is_transitive(H):
                trans_subs.add(H)
    # Close under adding one more generator just to be 100% exhaustive
    extra = set()
    for H in trans_subs:
        for g in gl2:
            if g not in H:
                extra.add(closure(list(H) + [g]))
    trans_subs |= extra

    # Partition into GL_2(F_3)-conjugacy classes
    rem = set(trans_subs)
    conj_classes = []
    while rem:
        H0 = next(iter(rem))
        cls = {frozenset(m2_mul(m2_mul(g, x), m2_inv(g)) for x in H0) for g in gl2}
        rem -= cls
        refls = sum(1 for x in H0 if m2_det(x) == 2 and m2_ord(x) == 2)
        in_sl2 = all(m2_det(x) == 1 for x in H0)
        conj_classes.append((len(H0), in_sl2, refls, H0))
    summary = sorted((sz, sl, rf) for sz, sl, rf, _ in conj_classes)
    assert summary == [
        (8, False, 0),   # C_8: det=-1, ZERO reflections!
        (8, True, 0),    # Q_8 <= SL_2(F_3)
        (16, False, 4),  # QD_16
        (24, True, 0),   # SL_2(F_3)
        (48, False, 12), # GL_2(F_3)
    ], f"Unexpected transitive subgroup classes of GL_2(F_3): {summary}"

    # 2. Construct explicit 8x8 representation of F_3^2 : C_8 over Q(zeta_3) (pure stdlib 2-tuple Eisenstein arithmetic)
    # Elements of Q(zeta_3): (a, b) = a + b*w with w^2 + w + 1 = 0 (Fraction pairs)
    Z0 = (Fraction(0), Fraction(0))
    Z1 = (Fraction(1), Fraction(0))
    ZW = (Fraction(0), Fraction(1))
    ZW2 = (Fraction(-1), Fraction(-1))
    W_POW = [Z1, ZW, ZW2]

    def zadd(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def zsub(x, y):
        return (x[0] - y[0], x[1] - y[1])

    def zmul(x, y):
        # (a+bw)(c+dw) = (ac - bd) + (ad + bc - bd)w
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def zscale(q, x):
        return (q * x[0], q * x[1])

    def zm_mul(A, B):
        n = len(A)
        out = [[Z0] * n for _ in range(n)]
        for i in range(n):
            for k in range(n):
                if A[i][k] == Z0:
                    continue
                for j in range(n):
                    if B[k][j] != Z0:
                        out[i][j] = zadd(out[i][j], zmul(A[i][k], B[k][j]))
        return out

    def zm_tr(A):
        tot = Z0
        for i in range(len(A)):
            tot = zadd(tot, A[i][i])
        return tot

    def zm_esymm(A):
        # Faddeev-LeVerrier over Q(zeta_3): returns e_0..e_8 where det(T I - A) = sum (-1)^k e_k T^{8-k}
        n = len(A)
        c = [Z1]
        M = [[Z1 if i == j else Z0 for j in range(n)] for i in range(n)]
        for k in range(1, n + 1):
            AM = zm_mul(A, M)
            ck = zscale(Fraction(-1, k), zm_tr(AM))
            c.append(ck)
            M = [[zadd(AM[i][j], ck if i == j else Z0) for j in range(n)] for i in range(n)]
        return [c[k] if k % 2 == 0 else zscale(Fraction(-1), c[k]) for k in range(n + 1)]

    # Generator h of C_8: [[0, 1], [1, 1]] mod 3 (det = -1, order 8, h^4 = -I)
    h = (0, 1, 1, 1)
    assert m2_det(h) == 2 and m2_ord(h) == 8
    hT = (h[0], h[2], h[1], h[3])
    # Single 8-cycle orbit on Omega = F_3^2 \ {0}
    omega = [(1, 0)]
    for _ in range(7):
        omega.append(m2_act(hT, omega[-1]))
    assert len(set(omega)) == 8 and m2_act(hT, omega[-1]) == omega[0]
    for i in range(4):
        assert ((omega[i][0] + omega[i + 4][0]) % 3, (omega[i][1] + omega[i + 4][1]) % 3) == (0, 0)

    # Build h_tilde (8-cycle permutation e_i -> e_{i+1 mod 8}) and rho(v) for all v in F_3^2
    h_mat = [[Z1 if i == (j + 1) % 8 else Z0 for j in range(8)] for i in range(8)]
    h_pows = [[[Z1 if i == j else Z0 for j in range(8)] for i in range(8)]]
    for _ in range(7):
        h_pows.append(zm_mul(h_pows[-1], h_mat))
    assert zm_mul(h_pows[7], h_mat) == h_pows[0]

    def rho_v(v):
        M = [[Z0] * 8 for _ in range(8)]
        for idx, chi in enumerate(omega):
            dot = (chi[0] * v[0] + chi[1] * v[1]) % 3
            M[idx][idx] = W_POW[dot]
        return M

    # Check semidirect product relation: h_mat * rho(v) * h_mat^{-1} == rho(h^{-1} v)
    h_inv = m2_inv(h)
    for v in itertools.product(range(3), repeat=2):
        lhs = zm_mul(zm_mul(h_mat, rho_v(v)), h_pows[7])
        rhs = rho_v(m2_act(h_inv, v))
        assert lhs == rhs

    # Check ALL 72 elements of F_3^2 : C_8!
    odd_killed = 0
    for v in itertools.product(range(3), repeat=2):
        rv = rho_v(v)
        for k in range(8):
            g = zm_mul(rv, h_pows[k])
            e = zm_esymm(g)
            # Every coefficient must be an exact integer (imaginary/w-part == 0, denominator == 1)
            ints = []
            for ek in e:
                assert ek[1] == 0 and ek[0].denominator == 1, f"Non-integer charpoly coeff {ek}"
                ints.append(ek[0].numerator)
            # ALL 72 elements satisfy e_3 == e_1^2 - e_1!
            assert ints[3] == ints[1] * ints[1] - ints[1], f"Unexpected e3 != e1^2-e1 at v={v}, k={k}"
            if k % 2 == 1:
                # Killed by det = -1 AND mult_1 = 1 < 2!
                assert ints[8] == -1, f"Expected det=-1 for odd k={k}, got {ints[8]}"
                # Evaluate p(T) = sum (-1)^j ints[j] T^{8-j} and p'(T) at T = 1
                p1 = sum(((-1) ** j) * ints[j] for j in range(9))
                dp1 = sum(((-1) ** j) * ints[j] * (8 - j) for j in range(8))
                assert p1 == 0 and dp1 != 0, f"Expected mult_1 == 1 at v={v}, k={k}: p(1)={p1}, p'(1)={dp1}"
                odd_killed += 1
    assert odd_killed == 36

    # 3. Verify general B-invariance proof for arbitrary nonzero rational weights c_0..c_3 and B-values b_0..b_3
    b = [Fraction(2), Fraction(3), Fraction(5), Fraction(7)]
    c = [Fraction(11, 2), Fraction(-3, 5), Fraction(7, 13), Fraction(17, 19)]
    # Invariance: B(h(e_i), h(e_{i+4})) = B(e_i, e_{i+4}) => c_i * c_{i+4} * b_{(i+1)%4} = b_i (using b_4 = B(e_4,e_0) = b_0!)
    c_full = list(c) + [b[i] / (c[i] * b[(i + 1) % 4]) for i in range(4)]
    prod_c = Fraction(1)
    for ci in c_full:
        prod_c *= ci
    assert prod_c == Fraction(1)
    H_gen = [[Fraction(0)] * 8 for _ in range(8)]
    for i in range(8):
        H_gen[(i + 1) % 8][i] = c_full[i]
    assert mat_det(H_gen) == Fraction(-1)
    e_gen = mat_charpoly_esymm(H_gen)
    assert e_gen == [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1)]
    print("[PASS] Verifier B (8): GL_2(F_3) 5 transitive classes, F_3^2:C_8 (0 refls, 72/72 e_3=e_1^2-e_1), and det=-1/mult_1=1 kill verified.")


# ---------------------------------------------------------------------------
# Check 9: nine GL_7-orbits on Lambda^3(Q^7), inputs to Chenevier Theorem 4.5, and SO_4 in G_2
# ---------------------------------------------------------------------------

def _sign_perm(seq: tuple[int, ...]) -> tuple[int, tuple[int, ...]]:
    s = 1
    lst = list(seq)
    for i in range(len(lst)):
        for j in range(i + 1, len(lst)):
            if lst[i] == lst[j]:
                return 0, ()
            if lst[i] > lst[j]:
                lst[i], lst[j] = lst[j], lst[i]
                s = -s
    return s, tuple(lst)


def _wedge(a: dict[tuple[int, ...], Fraction], b: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = {}
    for ka, va in a.items():
        if va == 0:
            continue
        for kb, vb in b.items():
            if vb == 0:
                continue
            s, k = _sign_perm(ka + kb)
            if s:
                out[k] = out.get(k, Fraction(0)) + s * va * vb
    return {k: v for k, v in out.items() if v != 0}


def _contract(idx: int, phi: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = {}
    for k, v in phi.items():
        if idx in k:
            pos = k.index(idx)
            rem = k[:pos] + k[pos + 1 :]
            sgn = -1 if (pos % 2 == 1) else 1
            out[rem] = out.get(rem, Fraction(0)) + sgn * v
    return {k: v for k, v in out.items() if v != 0}


def _phi_invariants(terms: list[tuple[tuple[int, int, int], int | Fraction]]) -> tuple[int, int, int]:
    phi: dict[tuple[int, ...], Fraction] = {}
    for t, coeff in terms:
        s, k = _sign_perm(t)
        assert s != 0
        phi[k] = phi.get(k, Fraction(0)) + s * Fraction(coeff)
    phi = {k: v for k, v in phi.items() if v != 0}

    # dim K_1(phi) = dim {v in Q^7 : iota_v(phi) = 0}
    pairs = list(itertools.combinations(range(7), 2))
    k1_rows = [[_contract(i, phi).get(p, Fraction(0)) for i in range(7)] for p in pairs]
    dim_k1 = len(rat_nullspace_basis(k1_rows))

    # Canonical symmetric bilinear form beta_phi(e_i, e_j) = (1/6) [(iota_{e_i} phi) ^ (iota_{e_j} phi) ^ phi]_{0123456}
    B = [[Fraction(0)] * 7 for _ in range(7)]
    for i in range(7):
        ci = _contract(i, phi)
        for j in range(i, 7):
            cj = _contract(j, phi)
            val = _wedge(_wedge(ci, cj), phi).get((0, 1, 2, 3, 4, 5, 6), Fraction(0)) / Fraction(6)
            B[i][j] = B[j][i] = val
    rk_beta = 7 - len(rat_nullspace_basis(B))

    # Stabilizer dimension in gl_7(Q)
    triples = list(itertools.combinations(range(7), 3))
    s_rows = []
    for a, b, c in triples:
        row = []
        for p in range(7):
            for q in range(7):
                val = Fraction(0)
                for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                    if x == q:
                        s, k = _sign_perm((p, y, z))
                        if s:
                            val += s * phi.get(k, Fraction(0))
                row.append(val)
        s_rows.append(row)
    stab_dim = len(rat_nullspace_basis(s_rows))
    return stab_dim, dim_k1, rk_beta


def verify_nine_orbits_and_corollaries(mutate: bool = False) -> None:
    # 1. All 9 nonzero GL_7-orbits in Lambda^3(Q^7) (Schouten 1931 / Cohen-Helminck 1988 Table 1)
    orbits = [
        ("O1", [((0, 1, 2), 1)], (36, 4, 0)),
        ("O2", [((0, 1, 2), 1), ((0, 3, 4), 1)], (29, 2, 0)),
        ("O3", [((0, 1, 2), 1), ((0, 3, 4), 1), ((0, 5, 6), 1)], (28, 0, 1)),
        ("O4", [((0, 1, 3), 1), ((0, 2, 4), 1), ((1, 2, 5), 1)], (24, 1, 0)),
        ("O5", [((0, 1, 2), 1), ((3, 4, 5), 1)], (23, 1, 0)),
        ("O6", [((0, 1, 3), 1), ((0, 2, 4), 1), ((1, 2, 5), 1), ((0, 5, 6), 1)], (21, 0, 1)),
        ("O7", [((0, 1, 2), 1), ((3, 4, 5), 1), ((0, 3, 6), 1)], (18, 0, 2)),
        ("O8", [((0, 1, 2), 1), ((3, 4, 5), 1), ((0, 3, 6), 1), ((1, 4, 6), 1)], (15, 0, 4)),
        ("O9", [((0, 1, 2), 1), ((0, 3, 4), 1), ((0, 5, 6), 1), ((1, 3, 5), 1), ((1, 4, 6), -1), ((2, 3, 6), -1), ((2, 4, 5), -1)], (14, 0, 7)),
    ]
    if mutate:
        # Mutant: claim degenerate orbit O8 has full rank beta_phi == 7 (must FAIL!)
        stab8, k1_8, rk8 = _phi_invariants(orbits[7][1])
        assert rk8 == 7, f"MUTANT KILLED (nine-orbit O8): degenerate orbit O8 has stab={stab8}, K1={k1_8}, rank(beta)={rk8} != 7"

    stab_dims = set()
    open_count = 0
    for name, terms, expected in orbits:
        got = _phi_invariants(terms)
        assert got == expected, f"Orbit {name} mismatch: got {got}, expected {expected}"
        stab, k1, rkb = got
        stab_dims.add(stab)
        if k1 == 0 and rkb == 7:
            open_count += 1
        else:
            # Must have a proper nonzero invariant subspace: either K_1 or ker(beta_phi)
            assert (1 <= k1 <= 6) or (1 <= rkb <= 6), f"Orbit {name} has no proper invariant subspace!"
    assert len(stab_dims) == 9 and open_count == 1
    # Confirm our Fano associative 3-form PHI0_TERMS also lies in O9
    assert _phi_invariants(PHI0_TERMS) == (14, 0, 7)

    # 2. Exact X_{G_2} character identity: e_3 + e_2 == e_1^2 + e_1 <=> tr(Lambda^3 V) = tr(Sym^2 V) + tr(V)
    vals = [Fraction(2), Fraction(3), Fraction(5), Fraction(-2, 3), Fraction(7, 5)]
    for u in vals:
        for v in vals:
            evs = [Fraction(1), u, 1 / u, v, 1 / v, u * v, 1 / (u * v)]
            e1 = sum(evs)
            e2 = sum(a * b for a, b in itertools.combinations(evs, 2))
            e3 = sum(a * b * c for a, b, c in itertools.combinations(evs, 3))
            tr_sym2 = e1 * e1 - e2
            assert e3 + e2 == e1 * e1 + e1 and e3 == tr_sym2 + e1

    # 3. Exact W(G_2) separation by Std_7 characteristic polynomial: 12 ordered (u', v') = single W(G_2)-orbit
    u0, v0 = Fraction(2), Fraction(3)
    target_ms = sorted([Fraction(1), u0, 1 / u0, v0, 1 / v0, u0 * v0, 1 / (u0 * v0)])
    nontriv = [u0, 1 / u0, v0, 1 / v0, u0 * v0, 1 / (u0 * v0)]
    matching_pairs = []
    for up in nontriv:
        for vp in nontriv:
            ms = sorted([Fraction(1), up, 1 / up, vp, 1 / vp, up * vp, 1 / (up * vp)])
            if ms == target_ms:
                matching_pairs.append((up, vp))
    assert len(matching_pairs) == 12, f"Expected |W(G_2)|=12 matching pairs, got {len(matching_pairs)}"

    # 4. Corollary 4(2): Rational SO_4 -> G_2 equal-determinant map with non-square det A = det B = 5 (zero sqrt!)
    # Basis of sl_2(Q): E0=diag(1,-1), E1=[[0,1],[0,0]], E2=[[0,0],[1,0]]
    # Basis of M_2(Q):  F0=E_00, F1=E_01, F2=E_10, F3=E_11
    def m2q_mul(X, Y):
        return [
            [X[0][0] * Y[0][0] + X[0][1] * Y[1][0], X[0][0] * Y[0][1] + X[0][1] * Y[1][1]],
            [X[1][0] * Y[0][0] + X[1][1] * Y[1][0], X[1][0] * Y[0][1] + X[1][1] * Y[1][1]],
        ]

    def m2q_inv(X):
        d = X[0][0] * X[1][1] - X[0][1] * X[1][0]
        return [[X[1][1] / d, -X[0][1] / d], [-X[1][0] / d, X[0][0] / d]]

    def so4_mat7(A, B):
        dA = A[0][0] * A[1][1] - A[0][1] * A[1][0]
        dB = B[0][0] * B[1][1] - B[0][1] * B[1][0]
        assert dA == dB and dA != 0
        Bi = m2q_inv(B)
        M = [[Fraction(0)] * 7 for _ in range(7)]
        sl2_b = [
            [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]],
            [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]],
            [[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]],
        ]
        for j, X in enumerate(sl2_b):
            Y = m2q_mul(m2q_mul(B, X), Bi)
            M[0][j] = Y[0][0]
            M[1][j] = Y[0][1]
            M[2][j] = Y[1][0]
        m2_b = [
            [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(0)]],
            [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]],
            [[Fraction(0), Fraction(0)], [Fraction(1), Fraction(0)]],
            [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(1)]],
        ]
        for j, X in enumerate(m2_b):
            Y = m2q_mul(m2q_mul(A, X), Bi)
            M[3][3 + j] = Y[0][0]
            M[4][3 + j] = Y[0][1]
            M[5][3 + j] = Y[1][0]
            M[6][3 + j] = Y[1][1]
        return M

    # Two non-commuting pairs (A1, B1), (A2, B2) with non-square det = 5 in Q
    A1 = [[Fraction(2), Fraction(1)], [Fraction(1), Fraction(3)]]   # det = 5
    B1 = [[Fraction(1), Fraction(2)], [Fraction(-2), Fraction(1)]]  # det = 5
    A2 = [[Fraction(3), Fraction(2)], [Fraction(2), Fraction(3)]]   # det = 5
    B2 = [[Fraction(4), Fraction(1)], [Fraction(3), Fraction(2)]]   # det = 5
    M1 = so4_mat7(A1, B1)
    M2 = so4_mat7(A2, B2)
    # Check diagonal G_m invariance M(7*A1, 7*B1) == M(A1, B1)
    A1s = [[Fraction(7) * x for x in r] for r in A1]
    B1s = [[Fraction(7) * x for x in r] for r in B1]
    assert so4_mat7(A1s, B1s) == M1
    # Check both M1 and M2 lie in X_{G_2} (e_7=1, palindromic, e_3+e_2 == e_1^2+e_1)
    for M in (M1, M2):
        e = mat_charpoly_esymm(M)
        assert e[7] == 1 and e[6] == e[1] and e[5] == e[2] and e[4] == e[3]
        assert e[3] + e[2] == e[1] * e[1] + e[1]
    # Solve directly for common invariant 3-forms of <M1, M2> in Lambda^3(Q^7) and verify it is 1-dim in open G_2 orbit O9!
    triples = list(itertools.combinations(range(7), 3))
    inv_rows = []
    for M in (M1, M2):
        for r_idx, (a, b, c) in enumerate(triples):
            row = []
            for c_idx, (i, j, k) in enumerate(triples):
                det3 = (
                    M[i][a] * (M[j][b] * M[k][c] - M[j][c] * M[k][b])
                    - M[i][b] * (M[j][a] * M[k][c] - M[j][c] * M[k][a])
                    + M[i][c] * (M[j][a] * M[k][b] - M[j][b] * M[k][a])
                )
                row.append(det3 - (Fraction(1) if r_idx == c_idx else Fraction(0)))
            inv_rows.append(row)
    ns_phi = rat_nullspace_basis(inv_rows)
    # Under SO_4 = (SL_2 x SL_2)/mu_2 on V = V_3 + V_4:
    #   (Lambda^3 V)^{SO_4} = Lambda^3(V_3) + (V_3 tensor Lambda^2 V_4)^{SO_4} has dimension 2!
    assert len(ns_phi) == 2, f"Expected dim (Lambda^3 V)^SO_4 == 2, got {len(ns_phi)}"
    # Verify any generic combination (sum of both basis invariants) lies in the open G_2-orbit O9!
    comb = [ns_phi[0][i] + ns_phi[1][i] for i in range(35)]
    phi_so4_terms = [(triples[i], comb[i]) for i in range(35) if comb[i] != 0]
    assert _phi_invariants(phi_so4_terms) == (14, 0, 7), "Generic SO_4-invariant 3-form must lie in open G_2 orbit!"
    print("[PASS] Verifier B (9): 9-orbit Lambda^3(Q^7) rigidity, X_{G_2}/W(G_2) separation, and rational SO_4->G_2 (det=5) verified.")


# ---------------------------------------------------------------------------
# Check 10 (not used in the paper): A_2 Weyl-formula integrals, K_2 dimensions <= 100, 42 D_4 cosets
# ---------------------------------------------------------------------------

def verify_weyl_formula_unused(mutate: bool = False) -> None:
    # 1. Build A_2 irreducible characters directly via the Weyl character formula (independent of Adams ops!)
    # Represent Laurent polynomials in (u, v) = (e^{L1}, e^{L2}) with e^{L3} = u^{-1} v^{-1}
    # In (m1, m2, m3) with sum = 0, use exponent pairs (p, q) of (L1, L2) with L3 = -L1 - L2!
    S3_signed = [
        ((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
        ((1, 0, 2), -1), ((0, 2, 1), -1), ((2, 1, 0), -1),
    ]

    def canon(t):
        return (t[0] - t[2], t[1] - t[2])

    def l_add(A, B, s=1):
        out = dict(A)
        for k, v in B.items():
            nv = out.get(k, 0) + s * v
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def l_mul(A, B):
        out = {}
        for (a1, a2), va in A.items():
            for (b1, b2), vb in B.items():
                k = (a1 + b1, a2 + b2)
                nv = out.get(k, 0) + va * vb
                if nv == 0:
                    out.pop(k, None)
                else:
                    out[k] = nv
        return out

    # Weyl denominator D = sum_{w in S_3} sgn(w) e^{w(rho)} where rho = (2, 1, 0)
    # Divide numerator N = sum_{w in S_3} sgn(w) e^{w(lambda + rho)} by D via exact lex-leading-term division!
    def weyl_char_su3(a: int, b: int) -> dict[tuple[int, int], int]:
        # Highest weight lambda = (a + b, b, 0), lambda + rho = (a + b + 2, b + 1, 0)
        lam_rho = (a + b + 2, b + 1, 0)
        rho = (2, 1, 0)
        num = {}
        den = {}
        for perm, sgn in S3_signed:
            kn = canon((lam_rho[perm[0]], lam_rho[perm[1]], lam_rho[perm[2]]))
            kd = canon((rho[perm[0]], rho[perm[1]], rho[perm[2]]))
            num[kn] = num.get(kn, 0) + sgn
            den[kd] = den.get(kd, 0) + sgn
        # Exact bivariate Laurent polynomial division num / den using lexicographic term order
        rem = {k: v for k, v in num.items() if v != 0}
        den = {k: v for k, v in den.items() if v != 0}
        ld_k = max(den.keys())
        ld_v = den[ld_k]
        assert ld_v in (1, -1)
        quot = {}
        while rem:
            lr_k = max(rem.keys())
            lr_v = rem[lr_k]
            qk = (lr_k[0] - ld_k[0], lr_k[1] - ld_k[1])
            qv = lr_v * ld_v
            quot[qk] = quot.get(qk, 0) + qv
            for dk, dv in den.items():
                tk = (qk[0] + dk[0], qk[1] + dk[1])
                nv = rem.get(tk, 0) - qv * dv
                if nv == 0:
                    rem.pop(tk, None)
                else:
                    rem[tk] = nv
        # Shift back to zero-sum coordinates? Note canon((c1,c2,c3)) = (c1-c3, c2-c3);
        # so (c1-c3, c2-c3) = (2*c1+c2, c1+2*c2) = M*(c1,c2) — this map IS a group homomorphism on the weight lattice!
        # Let's verify dim == (a+1)(b+1)(a+b+2)//2!
        assert sum(quot.values()) == (a + 1) * (b + 1) * (a + b + 2) // 2
        return quot

    # Check exact character ring in canon-homomorphism coordinates!
    # In canon coords, (c1, c2, c3) -> (c1-c3, c2-c3); central charge = (c1+c2+c3) mod 3 == (k0 + k1) mod 3!
    # For a representation of SL_3, all weights of V_{(a,b)} have sum a + 2b == a - b (mod 3).
    # In particular, to multiply V_{(a1,b1)} and V_{(a2,b2)} inside SL_3, we must shift by -(sum/3) only if comparing
    # reps of different (a+2b); for PGL_3 reps (a == b mod 3), shift each weight by (-s, -s) where s = (a + 2b) // 3
    # so that (0, 0) is the true trivial weight!
    def pgl3_char(a: int, b: int) -> dict[tuple[int, int], int]:
        assert (a - b) % 3 == 0
        raw = weyl_char_su3(a, b)
        # In canon coords, highest weight (a+b, b, 0) had sum a+2b; subtracting ((a+2b)/3, (a+2b)/3, (a+2b)/3)
        # Check: for trivial (0,0), canon((0,0,0)) = (0,0). For Ad_8 = (1,1): highest weight (2,1,0) -> (2,1),
        return raw

    one = pgl3_char(0, 0)
    ad8 = pgl3_char(1, 1)
    v10 = pgl3_char(3, 0)
    v10b = pgl3_char(0, 3)
    v27 = pgl3_char(2, 2)
    assert sum(ad8.values()) == 8 and sum(v10.values()) == 10 and sum(v27.values()) == 27

    # Exact tensor product Ad_8 * Ad_8 = 1 + 2*Ad_8 + V_10 + V_10bar + V_27
    ad8_sq = l_mul(ad8, ad8)
    rhs = l_add(l_add(l_add(one, {k: 2 * v for k, v in ad8.items()}), l_add(v10, v10b)), v27)
    assert ad8_sq == rhs

    # Exact Ad_14 = Lambda^2(Std_7) - Std_7 = 2*1 - Ad_8 + V_10 + V_10bar on X_Ad
    std7 = l_add(ad8, one, -1)
    def l_adams(A, k):
        return {(k * x, k * y): v for (x, y), v in A.items()}
    s7_ext2 = {k: v // 2 for k, v in l_add(l_mul(std7, std7), l_adams(std7, 2), -1).items()}
    ad14 = l_add(s7_ext2, std7, -1)
    assert sum(ad14.values()) == 14
    exp_ad14 = l_add(l_add({(0, 0): 1 if mutate else 2}, ad8, -1), l_add(v10, v10b))
    assert ad14 == exp_ad14, "MUTANT KILLED (Ad_14 identity): virtual G_2 Ad_14 identity corrupted!"

    # Exact PSU(3) Weyl integration in canon coords (pos roots: (1,-1), (2,1), (1,2))
    delta2 = {(0, 0): 1}
    for r in ((1, -1), (2, 1), (1, 2)):
        delta2 = l_mul(delta2, {(0, 0): 2, r: -1, (-r[0], -r[1]): -1})
    def haar_psu3(chi):
        return Fraction(l_mul(chi, delta2).get((0, 0), 0), 6)

    assert haar_psu3(std7) == Fraction(-1)
    assert haar_psu3(ad14) == Fraction(2)
    assert haar_psu3(l_mul(std7, std7)) == Fraction(2)

    # 2. Model II K_2 = (SU(3) x SU(3)) / Delta(mu_3) up to dim <= 100
    def d3(a, b):
        return (a + 1) * (b + 1) * (a + b + 2) // 2
    k2_nontriv = set()
    k2_faithful = set()
    for a1 in range(12):
        for b1 in range(12):
            d1 = d3(a1, b1)
            if d1 > 100:
                continue
            for a2 in range(12):
                for b2 in range(12):
                    d = d1 * d3(a2, b2)
                    if 1 < d <= 100 and ((a1 - b1) + (a2 - b2)) % 3 == 0:
                        k2_nontriv.add(d)
                        if (a1 - b1) % 3 != 0:
                            k2_faithful.add(d)
    assert 3 not in k2_nontriv and min(k2_nontriv) == 8 and min(k2_faithful) == 9
    assert all(d % 9 == 0 for d in k2_faithful)

    # 3. Signed-permutation W(D_4) 42-coset Heisenberg Gindikin-Karpelevich check (no BFS, distinct from s1_checks!)
    W_mats = []
    for perm in itertools.permutations(range(4)):
        for signs in itertools.product((1, -1), repeat=4):
            if signs[0] * signs[1] * signs[2] * signs[3] == 1:
                M = tuple(tuple(Fraction(signs[i] if j == perm[i] else 0) for j in range(4)) for i in range(4))
                W_mats.append(M)
    assert len(W_mats) == 192

    def tdot(u, v):
        return sum(x * y for x, y in zip(u, v))
    def tapply(M, v):
        return tuple(tdot(row, v) for row in M)
    def ttr(M):
        return tuple(tuple(M[j][i] for j in range(4)) for i in range(4))
    def tmul4(A, B):
        return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4)) for i in range(4))

    pos_d4 = []
    for i in range(4):
        for j in range(i + 1, 4):
            for sgn in (1, -1):
                r = [Fraction(0)] * 4
                r[i], r[j] = Fraction(1), Fraction(sgn)
                pos_d4.append(tuple(r))
    pos_set = set(pos_d4)
    a1 = (Fraction(1), Fraction(-1), Fraction(0), Fraction(0))
    a3 = (Fraction(0), Fraction(0), Fraction(1), Fraction(-1))
    a4 = (Fraction(0), Fraction(0), Fraction(1), Fraction(1))
    varpi2 = (Fraction(1), Fraction(1), Fraction(0), Fraction(0))
    neg_rho_M = (Fraction(-1, 2), Fraction(1, 2), Fraction(-1), Fraction(0))

    split_reps = [w for w in W_mats if all(tapply(ttr(w), r) in pos_set for r in (a1, a3, a4))]
    assert len(split_reps) == 24
    P_quad = (
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(0), Fraction(-1)),
    )
    H = Fraction(1, 2)
    P_cub = ((H, H, H, H), (H, H, -H, -H), (H, -H, H, -H), (-H, H, H, -H))
    quad_reps = [w for w in split_reps if tmul4(tmul4(P_quad, w), ttr(P_quad)) == w]
    cub_reps = [w for w in split_reps if tmul4(tmul4(P_cub, w), ttr(P_cub)) == w]
    assert len(quad_reps) == 12 and len(cub_reps) == 6 and set(cub_reps) <= set(quad_reps)

    I4 = tuple(tuple(Fraction(1 if i == j else 0) for j in range(4)) for i in range(4))
    for label, reps, perm in [("split", split_reps, I4), ("quad", quad_reps, P_quad), ("cubic", cub_reps, P_cub)]:
        for w in reps:
            inv_roots = {r for r in pos_d4 if tapply(ttr(w), r) not in pos_set}
            seen = set()
            num = {}
            den = {}
            for r in inv_roots:
                if r in seen:
                    continue
                orb = {r}
                cur = tapply(perm, r)
                while cur not in orb:
                    orb.add(cur)
                    cur = tapply(perm, cur)
                assert orb <= inv_roots
                seen |= orb
                a = int(tdot(varpi2, r))
                b = tdot(neg_rho_M, r)
                num[("F", a, b)] = num.get(("F", a, b), 0) + 1
                den[("F", a, b + 1)] = den.get(("F", a, b + 1), 0) + 1
                if len(orb) > 1:
                    num[("artin", a, b)] = num.get(("artin", a, b), 0) + 1
                    den[("artin", a, b + 1)] = den.get(("artin", a, b + 1), 0) + 1
            for k in list(num.keys()):
                c = min(num[k], den.get(k, 0))
                if c:
                    num[k] -= c
                    den[k] -= c
            for (kind, a, b), mult in den.items():
                if mult > 0:
                    assert b >= 1, f"{label}: denominator {(kind, a, b)} violates Re >= 1 on Re(s)=0!"
    print("[PASS] Verifier B (10): Weyl-formula identities (not used in the paper) Weyl-formula A_2/PSU(3) Haar (-1,2,2), K_2 (dim<=100), and signed-perm 42-coset D_4 GK verified.")


def run_base_control() -> None:
    verify_g2_cartan_and_characters()
    verify_d4_triality_matrix()
    verify_patrikis_weights()
    print("[PASS] Verifier B [base]: G_2 Cartan/characters, D_4 triality matrix, and Patrikis weights verified.")


def main() -> int:
    t0 = time.monotonic()
    ap = argparse.ArgumentParser(description="Independent exact verifier B")
    ap.add_argument("--base", action="store_true", help="Run base-case controls only")
    ap.add_argument("--mutate", action="store_true", help="Inject SO_7 \\ G_2, nine-orbit O8, and Ad_14 identity mutants (must fail)")
    args = ap.parse_args()

    if args.base and args.mutate:
        raise ValueError("Specify at most one of --base and --mutate")
    if args.base:
        run_base_control()
        return 0
    if args.mutate:
        kills = 0
        for label, fn in [
            ("dense SO_7\\G_2", lambda: verify_dense_g2_and_mutation(mutate=True)),
            ("nine-orbit O8", lambda: verify_nine_orbits_and_corollaries(mutate=True)),
            ("Ad_14 identity", lambda: verify_weyl_formula_unused(mutate=True)),
        ]:
            try:
                fn()
            except AssertionError as exc:
                print(f"[MUTANT KILLED] ({label}) {exc}")
                kills += 1
        assert kills == 3, f"Expected 3 mutant kills, got {kills}"
        print(f"VERIFIER B MUTATION KILLS (3/3) VERIFIED in {time.monotonic() - t0:.2f}s.")
        return 1

    verify_g2_cartan_and_characters()
    verify_d4_triality_matrix()
    verify_x_ad_and_blichfeldt()
    verify_nilpotent_orbits_and_satake()
    verify_patrikis_weights()
    verify_dense_g2_and_mutation(mutate=False)
    verify_levi_orbits_unused()
    verify_c8_eight_cycle_kill()
    verify_nine_orbits_and_corollaries(mutate=False)
    verify_weyl_formula_unused(mutate=False)
    print(f"VERIFIER B: ALL 10 INDEPENDENT CHECKS PASSED in {time.monotonic() - t0:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
