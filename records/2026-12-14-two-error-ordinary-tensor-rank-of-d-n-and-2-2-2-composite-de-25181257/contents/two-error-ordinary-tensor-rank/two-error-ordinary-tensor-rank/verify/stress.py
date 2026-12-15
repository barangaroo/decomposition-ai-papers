#!/usr/bin/env python3
"""Independent recomputation, boundary checks, 17 live non-tautological mutations,
and -O refusal verification for verify.py.

Standard library only (Python 3.9+). Zero floating-point arithmetic.
Refuses to run under -O (assertions disabled).
"""

if not __debug__:
    raise RuntimeError("stress.py refuses to run with assertions disabled (-O).")

from fractions import Fraction
from itertools import combinations
import math
import os
import subprocess
import sys
import time

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

import verify as V


# ==============================================================================
# Independent Exact Linear Algebra Routines (Gram-Matrix & F_p Rank)
# ==============================================================================

def gram_rank_int(mat):
    """Independent rank of integer matrix M via exact Bareiss rank of Gram matrix M^T M
    (or M M^T, whichever is smaller), since over R/Q rank(M) == rank(M^T M) == rank(M M^T).
    """
    m = len(mat)
    n = len(mat[0])
    if m <= n:
        G = [[sum(mat[i][k] * mat[j][k] for k in range(n)) for j in range(m)] for i in range(m)]
    else:
        G = [[sum(mat[k][i] * mat[k][j] for k in range(m)) for j in range(n)] for i in range(n)]
    return V.rank_int(G)


def rank_mod_prime(mat, mod_p=1000003):
    """Independent Gaussian elimination rank over F_p (exact modular integer arithmetic)."""
    m = len(mat)
    n = len(mat[0])
    A = [[x % mod_p for x in row] for row in mat]
    r = 0
    for col in range(n):
        piv = -1
        for row in range(r, m):
            if A[row][col] != 0:
                piv = row
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = pow(A[r][col], mod_p - 2, mod_p)
        row_r = [(x * inv_p) % mod_p for x in A[r]]
        A[r] = row_r
        for row in range(r + 1, m):
            f = A[row][col]
            if f != 0:
                row_i = A[row]
                for j in range(col, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % mod_p
        r += 1
    return r


# ==============================================================================
# 1. Independent Recomputations & Boundary Controls
# ==============================================================================

def check_recomputations():
    # (R1) Independent exhaustive search on symmetric D_3(2) at b=3, q=2 (M=32, rho=2/5 > 1/3)
    # Verify that non-monomial rank-1 tensors STRICTLY beat 1/3 and satisfy the h=3 error lower bound!
    b, q = 3, 2
    D, Q, M = 1 << b, 1 << q, 1 << (b + q)
    best_cost = None
    best_ca = None
    for c in range(M):
        for alpha in range(M):
            w0 = c % M
            w1 = (c * alpha) % M
            w2 = (w1 * alpha) % M
            w3 = (w2 * alpha) % M
            e0 = V.centered_mod_int(D - w0, M)
            e1 = V.centered_mod_int(-w1, M)
            e2 = V.centered_mod_int(-w2, M)
            e3 = V.centered_mod_int(D - w3, M)
            cost = e0 * e0 + 3 * e1 * e1 + 3 * e2 * e2 + e3 * e3
            if best_cost is None or cost < best_cost:
                best_cost = cost
                best_ca = (c, alpha)
    # Best cost at b=3, q=2 is e0=+-1? Let us assert it is strictly below trivial D^2=64
    # AND satisfies the h=3 finite-precision error lower bound eps*sqrt(2)*(1 + 2*eps*sqrt(2)) >= 2^(q-b)!
    assert best_cost < D * D
    rsq_best = Fraction(best_cost, 2 * D * D)
    rhs = Fraction(1, 1 << (b - q))  # 1/2
    s = 2 * rsq_best
    assert (rhs - 2 * s <= 0) or (s >= (rhs - 2 * s) ** 2)

    # Also check impossibility of rank-1 on D_3(2) at b=q=3 (rho=1/2) for symmetric residues with eps <= 1/4:
    # eps <= 1/4 <=> cost <= 2 * D^2 / 16 = 8 (for D=8, M=64)
    min_sym_b3q3 = 10 ** 9
    for c in range(64):
        for alpha in range(64):
            w0 = c
            w1 = (c * alpha) % 64
            w2 = (w1 * alpha) % 64
            w3 = (w2 * alpha) % 64
            e0 = V.centered_mod_int(8 - w0, 64)
            e1 = V.centered_mod_int(-w1, 64)
            e2 = V.centered_mod_int(-w2, 64)
            e3 = V.centered_mod_int(8 - w3, 64)
            cost = e0 * e0 + 3 * e1 * e1 + 3 * e2 * e2 + e3 * e3
            if cost < min_sym_b3q3:
                min_sym_b3q3 = cost
    assert min_sym_b3q3 == 64  # exact threshold eps^2 = 64 / 128 = 1/2 (>> 1/16)

    # (R2) Independent Gram-matrix flattening-rank check on all four <2,2,2> witnesses (t=5)
    t = 5
    def wire_r1(exp_a):
        return ([Fraction(1), Fraction(1 << exp_a)], [Fraction(1), Fraction(1, 1 << exp_a)])

    def flattening_ranks_gram(b_exp, factors):
        D_loc = 1 << b_exp
        T = [[[0] * 4 for _ in range(4)] for _ in range(4)]
        for a in range(4):
            for c in range(4):
                for e in range(4):
                    val = sum(u[a] * v[c] * w[e] for u, v, w in factors) * D_loc
                    assert val.denominator == 1
                    T[a][c][e] = val.numerator
        M1 = [[T[a][c][e] for c in range(4) for e in range(4)] for a in range(4)]
        M2 = [[T[a][c][e] for a in range(4) for e in range(4)] for c in range(4)]
        M3 = [[T[a][c][e] for a in range(4) for c in range(4)] for e in range(4)]
        return (gram_rank_int(M1), gram_rank_int(M2), gram_rank_int(M3))

    # Build the four <2,2,2> factor lists independently and verify their exact flattening-rank triples:
    u12, v12 = wire_r1(4 * t)
    u23, v23 = wire_r1(2 * t)
    u31, v31 = wire_r1(t)
    f1 = [(
        [v31[i] * u12[j] for i in range(2) for j in range(2)],
        [v12[jp] * u23[k] for jp in range(2) for k in range(2)],
        [v23[kp] * u31[ip] for kp in range(2) for ip in range(2)],
    )]
    assert flattening_ranks_gram(7 * t, f1) == (1, 1, 1)

    u12, v12 = wire_r1(2 * t)
    u23, v23 = wire_r1(t)
    f2 = [
        ([(1 if i == idx else 0) * u12[j] for i in range(2) for j in range(2)],
         [v12[jp] * u23[k] for jp in range(2) for k in range(2)],
         [v23[kp] * (1 if ip == idx else 0) for kp in range(2) for ip in range(2)])
        for idx in range(2)
    ]
    fr2 = flattening_ranks_gram(3 * t, f2)
    assert fr2 == (2, 1, 2)  # Mode 2 sees two compressed wires (rank 1); Modes 1,3 see wire 31 (rank 2)!

    u12, v12 = wire_r1(t)
    f4 = [
        ([(1 if i == ii else 0) * u12[j] for i in range(2) for j in range(2)],
         [v12[jp] * (1 if k == ik else 0) for jp in range(2) for k in range(2)],
         [Fraction(1 if (kp == ik and ip == ii) else 0) for kp in range(2) for ip in range(2)])
        for ik in range(2) for ii in range(2)
    ]
    assert flattening_ranks_gram(t, f4) == (2, 2, 4)

    x = Fraction(1, 1 << t)
    invx = Fraction(1 << t)
    Z4 = [
        [Fraction(1), Fraction(0), Fraction(0), -(invx ** 3)],
        [-x, Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), -x, Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), -x, Fraction(1)],
    ]
    M1_a, M1_b = [Fraction(1), Fraction(0)], [-x, Fraction(1)]
    M2_a, M2_b = [Fraction(1), -(invx ** 2)], [Fraction(1), Fraction(0)]
    M3_a, M3_b = [Fraction(1), -(invx ** 2)], [Fraction(0), Fraction(1)]
    u1, u2, u3 = [], [], []
    for row in Z4:
        c2 = -(x * x) * row[2]
        c3 = -(x * x) * row[3]
        c1 = row[1] - c3
        u1.append(c1); u2.append(c2); u3.append(c3)
    f6 = [
        (uv,
         [bv[jp] * (1 if k == ik else 0) for jp in range(2) for k in range(2)],
         [(1 if kp == ik else 0) * av[ip] for kp in range(2) for ip in range(2)])
        for uv, av, bv in [(u1, M1_a, M1_b), (u2, M2_a, M2_b), (u3, M3_a, M3_b)]
        for ik in range(2)
    ]
    assert flattening_ranks_gram(t, f6) == (3, 4, 4)

    # (R3) Independent Gram-matrix AND F_p rank cross-check on Theorem 2 partial transposes
    pt_cross_checked = 0
    for B, p, a, radices in [
        (V.build_2a_matrix(1, 7, 5), 14, 5, [2, 7]),
        (V.build_2e_3_5_matrix(0, 7), 15, 7, [3, 5]),
        (V.build_3smooth_matrix(1, 2, 7), 18, 7, [2, 3, 3]),
        (V.build_3smooth_matrix(0, 3, 11), 27, 11, [3, 3, 3]),
        (V.build_2a_matrix(2, 7, 11), 28, 11, [2, 2, 7]),
    ]:
        for mask in range(1 << len(radices)):
            BT = V.partial_transpose_digits(B, radices, mask)
            assert gram_rank_int(BT) == a
            assert rank_mod_prime(BT, 1000003) == a
            pt_cross_checked += 1

    # (R4) Exhaustive total-unimodularity check on ALL square minors of tu_cyclic_V(k, r) for 2 <= r <= 8
    tu_minors_checked = 0
    for r in range(2, 9):
        for k in range(1, r):
            M_tu = V.tu_cyclic_V(k, r)
            for sz in range(1, k + 1):
                for rows in combinations(range(k), sz):
                    for cols in combinations(range(r), sz):
                        sub = [[M_tu[i][j] for j in cols] for i in rows]
                        d_val = V.det_int(sub)
                        assert d_val in (-1, 0, 1)
                        tu_minors_checked += 1

    # (R5) Independent Z[sqrt(-5)] norm gap & primitive Steinitz non-freeness verification
    # (a) Exhaustively verify no element of p2^{-1} \ O_K in box |a|,|b|<=15 has norm^2 < 3/2:
    # Element z = (a + b*sqrt(-5))/2 lies in p2^{-1} \ O_K iff a and b are BOTH ODD!
    for a_i in range(-31, 32, 2):
        for b_i in range(-31, 32, 2):
            assert a_i * a_i + 5 * b_i * b_i >= 6  # >= 6/4 = 3/2
    # (b) Verify 2 is NOT a norm a^2 + 5*b^2 in Z[sqrt(-5)] (proving p2 is non-principal):
    for a_i in range(-5, 6):
        for b_i in range(-5, 6):
            assert a_i * a_i + 5 * b_i * b_i != 2
    # (c) Verify exact Steinitz non-freeness of primitive witness at n=2, b=q=5:
    # Z_prim = [[1, eta], [g21, 1 + g22]] where eta = (1+sqrt(-5))/8 (v_{p2} = -5),
    # column 0 = (1, g21)^T, column 1 = (eta, 1 + g22)^T with col0 = (1/eta)*col1 (wait: rank 1!).
    # Wait: (1+sqrt(-5))/8 has norm 6/64 = 3/32; column 1 scaled by p2^5 = (32, 16*(1+sqrt(-5))) has:
    #   32 * eta = 4*(1+s), 16*(1+s)*eta = 2*(1+s)^2 = 4*(-2+s), while 32*1 = 32, 16*(1+s)*1 = 16*(1+s)!
    # In the primitive rank-1 witness from DVR+CRT at n=2, b=q=5:
    r_prim, rsq_prim = V.build_q5_dvr_crt_witness(2, 5, 5)
    assert r_prim == 1 and rsq_prim == Fraction(3, 64)

    # (R6) Independent determinant lower-bound verification for Ring-MPC (n=5, b=12, q=18)
    # At r_bad = 2 (< r* = 3): q*(n - r_bad) - b*r_bad = 18*3 - 12*2 = 30 > 0,
    # whereas (1 + eps)^5 < (1 + 1/63)^5 < 2 < 2^30!
    assert (Fraction(64, 63) ** 5) < (1 << (18 * 3 - 12 * 2))

    return best_ca, best_cost, pt_cross_checked, tu_minors_checked


# ==============================================================================
# 2. Seventeen Live Non-Tautological Mutation Tests (calling verify.py checkers)
# ==============================================================================

def expect_failure(label, fn):
    """Run fn() and assert that it raises AssertionError or ValueError."""
    try:
        fn()
    except (AssertionError, ValueError):
        return label
    raise RuntimeError(f"MUTATION SURVIVED (should have failed!): {label}")


def run_mutations():
    caught = []

    # M01: Perturb Chebyshev-Pell W[1] by +1 -> rejected by verify_cp_dh2_witness
    def m01():
        b, q, W, alpha, _ = V.chebyshev_pell_dh2(3, 5, 222, -223)
        W_bad = list(W)
        W_bad[1] += 1
        V.verify_cp_dh2_witness(3, b, q, W_bad, alpha)
    caught.append(expect_failure("M01_cp_cassini_corrupt", m01))

    # M02: Shift Chebyshev-Pell precision b->b-1, q->q+1 -> rejected by verify_cp_dh2_witness
    def m02():
        b, q, W, alpha, _ = V.chebyshev_pell_dh2(3, 5, 222, -223)
        V.verify_cp_dh2_witness(3, b - 1, q + 1, W, alpha, max_rsq=Fraction(1, 10000))
    caught.append(expect_failure("M02_cp_precision_shift", m02))

    # M03: Corrupt monomial D_3(2) factor u1[1] from 2^{-8} to 2^{-7} -> rejected by verify_monomial_dh2_factors
    def m03():
        q = 4
        b = 8
        D, Q = 1 << b, 1 << q
        u1_bad = [Fraction(1), Fraction(1, D // 2)]
        u_other = [Fraction(1), Fraction(Q)]
        expected = Fraction((1 + Fraction(1, 4 ** q)) ** 2 - 1, 2)
        V.verify_monomial_dh2_factors(3, b, q, u1_bad, u_other, expected_rsq=expected)
    caught.append(expect_failure("M03_monomial_factor_corrupt", m03))

    # M04: Corrupt one entry of <2,2,2> rank-2 witness factor by +1/2^{3t} -> rejected against exact formula
    def m04():
        t = 5
        u12, v12 = [Fraction(1), Fraction(1 << (2 * t))], [Fraction(1), Fraction(1, 1 << (2 * t))]
        u23, v23 = [Fraction(1), Fraction(1 << t)], [Fraction(1), Fraction(1, 1 << t)]
        f2 = []
        for idx in range(2):
            u = [(1 if i == idx else 0) * u12[j] for i in range(2) for j in range(2)]
            v = [v12[jp] * u23[k] for jp in range(2) for k in range(2)]
            w = [v23[kp] * (1 if ip == idx else 0) for kp in range(2) for ip in range(2)]
            f2.append((u, v, w))
        f2[0][0][0] += Fraction(1, 1 << (3 * t))
        rsq = V.verify_mm222_witness(3 * t, t, f2)
        exp_2 = Fraction(3 * Fraction(1, 4 ** t) + 2 * Fraction(1, 4 ** (2 * t)) + Fraction(1, 4 ** (3 * t)), 4)
        assert rsq == exp_2
    caught.append(expect_failure("M04_mm222_r2_entry_corrupt", m04))

    # M05: Corrupt <2,2,2> rank-6 witness denominator to 2^{-(t+1)} -> rejected by verify_mm222_witness
    def m05():
        t = 5
        f_bad = [([Fraction(1, 1 << (t + 1)), Fraction(0), Fraction(0), Fraction(0)],
                  [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
                  [Fraction(1), Fraction(0), Fraction(0), Fraction(0)])]
        V.verify_mm222_witness(t, 3 * t, f_bad)
    caught.append(expect_failure("M05_mm222_denom_violation", m05))

    # M06: Corrupt one entry of tu_cyclic_V(3, 7) -> rejected by verify_tu_cyclic_V
    def m06():
        M_bad = V.tu_cyclic_V(3, 7)
        M_bad[0][1] = 3
        V.verify_tu_cyclic_V(M_bad, 3, 7)
    caught.append(expect_failure("M06_tu_matrix_corrupt", m06))

    # M07: Corrupt one entry of Theorem 2A p=28, a=11 matrix from +-1 to 2 -> rejected by verify_composite_matrix
    def m07():
        B = V.build_2a_matrix(2, 7, 11)
        B[0][1] = 2
        V.verify_composite_matrix(B, 28, 11, [2, 2, 7], require_signed_01=True, check_all_pt=True)
    caught.append(expect_failure("M07_t2a_p28_entry_2", m07))

    # M08: Violate cyclic band condition on Theorem 2A p=14, a=5 matrix -> rejected by verify_composite_matrix
    def m08():
        B = V.build_2a_matrix(1, 7, 5)
        B[0][10] = 1  # (10 - 0) mod 14 = 10 > 14 - 5 = 9
        V.verify_composite_matrix(B, 14, 5, [2, 7], require_signed_01=True, check_all_pt=False)
    caught.append(expect_failure("M08_t2a_p14_band_violation", m08))

    # M09: Corrupt Theorem 2B p=27, a=11 off-diagonal entry inside band -> rejected by verify_composite_matrix
    def m09():
        B = V.build_3smooth_matrix(0, 3, 11)
        B[0][1] += 1
        V.verify_composite_matrix(B, 27, 11, [3, 3, 3], require_signed_01=False, check_all_pt=True)
    caught.append(expect_failure("M09_t2b_p27_rank_corrupt", m09))

    # M10: Feed non-unit-LC polynomial Q(X) = 1 + X + 2*X^2 to build_single_factor -> rejected
    def m10():
        V.build_single_factor(3, [1, 1, 2])
    caught.append(expect_failure("M10_nonmonic_Q_rejected", m10))

    # M11: Inject extra denominator prime 3 into Q(sqrt(-5)) element -> rejected by vp2_and_no_other_poles
    def m11():
        bad_elt = V.Q5(Fraction(1, 3), 0)
        bad_elt.vp2_and_no_other_poles()
    caught.append(expect_failure("M11_q5_extra_pole_3", m11))

    # Helper to construct a valid Z_free tuple (t, c, Z, w, v) for live mutation
    def make_valid_zfree(t_val):
        mod = 1 << (2 * t_val + 1)
        c_val = pow(3, -1, mod)
        if c_val % 3 == 0:
            c_val += mod
        den = 1 << (t_val + 1)
        u = [V.Q5(1, 1), V.Q5(c_val * den, 0)]
        v = [V.Q5(c_val * (1 << t_val), -c_val * (1 << t_val)), V.Q5(3, 0)]
        w = [V.Q5(3, 0), V.Q5(c_val * (1 << t_val), -c_val * (1 << t_val))]
        Z = [[(u[i] * v[j]) * V.Q5(Fraction(1, den), 0) for j in range(2)] for i in range(2)]
        return c_val, Z, w, v

    # M12: Perturb Z_free[0][0] by +2^t (dropping v_{p2} below q=2t+1) -> rejected by verify_zfree_witness
    def m12():
        c_val, Z, w, v = make_valid_zfree(4)
        Z[0][0] = Z[0][0] + V.Q5(1 << 4, 0)
        V.verify_zfree_witness(4, c_val, Z, w, v)
    caught.append(expect_failure("M12_zfree_valuation_drop", m12))

    # M13: Corrupt Z_free free-module generator w[0] from 3 to 1 -> rejected by verify_zfree_witness
    def m13():
        c_val, Z, w, v = make_valid_zfree(4)
        w[0] = V.Q5(1, 0)
        V.verify_zfree_witness(4, c_val, Z, w, v)
    caught.append(expect_failure("M13_zfree_generator_corrupt", m13))

    # M14: Pass canonical inverse c = 171 (3 | c!) at t = 4 -> rejected by verify_zfree_witness
    def m14():
        t_val = 4
        c_bad = pow(3, -1, 1 << (2 * t_val + 1))  # 171 = 3 * 57 -> 3 | c_bad!
        assert c_bad == 171 and c_bad % 3 == 0
        den = 1 << (t_val + 1)
        u = [V.Q5(1, 1), V.Q5(c_bad * den, 0)]
        v = [V.Q5(c_bad * (1 << t_val), -c_bad * (1 << t_val)), V.Q5(3, 0)]
        w = [V.Q5(3, 0), V.Q5(c_bad * (1 << t_val), -c_bad * (1 << t_val))]
        Z = [[(u[i] * v[j]) * V.Q5(Fraction(1, den), 0) for j in range(2)] for i in range(2)]
        V.verify_zfree_witness(t_val, c_bad, Z, w, v)
    caught.append(expect_failure("M14_zfree_3_divides_c_rejected", m14))

    # M15: Corrupt coprime rank-(n-1) witness W[0][0] by +1 -> rejected by verify_coprime_rank_n_minus_1_witness
    def m15():
        n, D, Q = 4, 2 ** 12, 3 ** 11
        c, W, _ = V.build_coprime_rank_n_minus_1(n, D, Q)
        W_bad = [list(row) for row in W]
        W_bad[0][0] += 1
        V.verify_coprime_rank_n_minus_1_witness(n, D, Q, c, W_bad)
    caught.append(expect_failure("M15_coprime_nullspace_corrupt", m15))

    # M16: Perturb Ring-MPC factor V[0][0] by +1 -> rejected by verify_ring_mpc_factors
    def m16():
        n, b, q = 5, 12, 18
        U, Vm, A, _, _ = V.build_sec31_uv(n, b, q)
        Vm_bad = [list(row) for row in Vm]
        Vm_bad[0][0] += 1
        V.verify_ring_mpc_factors(n, b, q, U, Vm_bad, A)
    caught.append(expect_failure("M16_ring_mpc_factor_corrupt", m16))

    # M17: Double single-fold modulo-ADC wrap entry Z[0][p-1] -> rejected by verify_single_fold_adc_witness
    def m17():
        Z, G, _, _, _ = V.build_single_fold_adc(4, 8, 2)
        Z_bad = [list(row) for row in Z]
        Z_bad[0][1] = Z_bad[0][1] * 2
        V.verify_single_fold_adc_witness(4, 8, 2, Z_bad, G)
    caught.append(expect_failure("M17_modulo_adc_double_fold", m17))

    return caught


# ==============================================================================
# 3. Subprocess -O Refusal Check on BOTH verify.py and stress.py
# ==============================================================================

def check_dash_O_refusal():
    for fname in ("verify.py", "stress.py"):
        fpath = os.path.join(_HERE, fname)
        res = subprocess.run(
            [sys.executable, "-B", "-I", "-O", fpath],
            capture_output=True,
            text=True,
            check=False,
        )
        assert res.returncode != 0, f"{fname} did NOT refuse -O!"
        combined = (res.stdout + res.stderr).lower()
        assert "refuses to run" in combined, f"Unexpected -O output for {fname}: {combined}"


def main():
    t0 = time.monotonic()
    best_ca, best_cost, pt_checked, tu_minors = check_recomputations()
    print(f"Recomputations: D_3(2) b=3,q=2 exhaustive min cost={best_cost} at (c,alpha)={best_ca}; b=q=3 min cost=64")
    print(f"  <2,2,2> Gram flattening ranks verified; {pt_checked} Theorem 2 PTs cross-checked by Gram & F_1000003")
    print(f"  {tu_minors} exhaustive square minors of tu_cyclic_V (2<=r<=8) in {{0,+-1}}; Z[sqrt(-5)] norm gap verified")

    caught = run_mutations()
    print(f"Mutations: {len(caught)}/{len(caught)} live non-tautological mutations rejected")

    check_dash_O_refusal()
    print("Refusal under -O: confirmed for both verify.py and stress.py")

    dt = time.monotonic() - t0
    print(f"ALL STRESS AND MUTATION CHECKS SUCCEEDED ({dt:.2f} s)")


if __name__ == "__main__":
    main()
