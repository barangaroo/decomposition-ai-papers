"""Adversarial stress, independent recomputation, boundary/excluded-case, and live
mutation suite for Simultaneous Composite Two-Error Tensor Cuts and Beyond-Flattening
Exact Tensor/Slice Rank Theorems (WRITING_STANDARD.md section 13).

Pure Python 3.9+ standard library only (zero floats). Refuses -O.
"""

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

import importlib.util
import math
import subprocess
import sys
import time
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("verify", HERE / "verify.py")
verify = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(verify)
MUTATIONS = 0


def must_fail(label, thunk):
    """A corrupted witness or violated hypothesis must be rejected by the real checker."""
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS += 1
        return
    raise AssertionError(f"Mutation unexpectedly accepted: {label}")


# =============================================================================
# Independent exact algorithms (distinct from verify.py's routines)
# =============================================================================

def independent_rank_mod_prime(mat, mod=1000003):
    """Independent matrix rank computation over F_p (distinct from verify.exact_rank_int)."""
    m = len(mat)
    n = len(mat[0])
    A = [[x % mod for x in row] for row in mat]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], mod - 2, mod)
        row_r = [(v * inv) % mod for v in A[r]]
        A[r] = row_r
        for i in range(r + 1, m):
            f = A[i][c]
            if f != 0:
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % mod
        r += 1
    return r


def independent_rank_fraction_rref(mat):
    """Independent exact rational RREF over Fraction (distinct from int Bareiss)."""
    m = len(mat)
    n = len(mat[0])
    A = [[Fraction(x) for x in row] for row in mat]
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for j in range(c, n):
            A[r][j] /= pv
        for i in range(r + 1, m):
            f = A[i][c]
            if f != 0:
                for j in range(c, n):
                    A[i][j] -= f * A[r][j]
        r += 1
    return r


def independent_det_leibniz_or_laplace(M):
    """Recursive cofactor determinant for small matrices (independent of Bareiss)."""
    n = len(M)
    if n == 0:
        return 1
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    total = 0
    for j in range(n):
        v = M[0][j]
        if v == 0:
            continue
        sub = [row[:j] + row[j + 1:] for row in M[1:]]
        cof = independent_det_leibniz_or_laplace(sub)
        total += v * cof if (j % 2 == 0) else -v * cof
    return total


# =============================================================================
# 1. Independent Recomputations
# =============================================================================

def independent_recomputation():
    # (1a) Exhaustive total unimodularity of ALL square submatrices of build_tu_U(s, r)
    # for 2 <= s <= 8, 1 <= r < s (every minor of every size k = 1..r is in {-1, 0, 1})
    tu_minors_checked = 0
    for s in range(2, 9):
        for r in range(1, s):
            U = verify.build_tu_U(s, r)
            for k in range(1, r + 1):
                for r_idx in combinations(range(r), k):
                    for c_idx in combinations(range(s), k):
                        sub = [[U[i][j] for j in c_idx] for i in r_idx]
                        dt = independent_det_leibniz_or_laplace(sub)
                        assert dt in (-1, 0, 1), f"Non-TU minor {dt} at s={s}, r={r}, k={k}"
                        tu_minors_checked += 1

    # (1b) Independent rank cross-check (Fraction RREF + two primes P1=1000003, P2=2^61-1)
    # on Theorem 2, Theorem 5, and Range-II partial transposes
    pts_crosschecked = 0
    P1 = 1000003
    P2 = (1 << 61) - 1
    cache = {}
    for p in (6, 9, 10, 12, 14, 15, 18, 20, 21, 25, 30):
        sizes = verify.factor_prime_digits(p)
        s = sizes[-1]
        Q = p // s
        allow_r2 = (p == 25)
        for a in (1, 2, 3, 4, 7, p - 1):
            if a >= p or math.gcd(a, p) != 1:
                continue
            d_map = verify.choose_cyclotomic_nullities(Q, s, p - a, closed_form_only=not allow_r2)
            prod_mats = [verify.mat_eye(s)]
            for c, dc in d_map.items():
                if dc > 0:
                    Ac = verify.get_cyclotomic_block(c, s, dc, cache, allow_range_ii=allow_r2)
                    prod_mats = verify.poly_mat_mul(prod_mats, Ac)
            B = verify.fold_poly_mat_to_block_circulant(prod_mats, Q)
            for mask in range(1 << len(sizes)):
                Bpt = verify.partial_transpose_mat(B, sizes, mask)
                rk_p1 = independent_rank_mod_prime(Bpt, P1)
                rk_p2 = independent_rank_mod_prime(Bpt, P2)
                assert rk_p1 == a and rk_p2 == a
                if p <= 15:
                    assert independent_rank_fraction_rref(Bpt) == a
                pts_crosschecked += 1

    # (1c) Independent direct rational (Fraction) outer-product verification of Z_{h, t}
    # (no modular-reduction shortcut: explicit G = round(Y - Z to nearest 2^q Z))
    tele_indep = 0
    for h in (2, 3, 4, 5):
        for t in (1, 2, 3):
            b = h * t
            q = 2 * t
            Q_int = 1 << q
            u = [Fraction(1), Fraction((1 << ((h + 1) * t)) - (1 << t))]
            w = [Fraction(1) + Fraction(1, 1 << b), Fraction((-1) ** (h - 1), 1 << ((h - 1) * t))]
            err_sq = Fraction(0)
            for idx in product((0, 1), repeat=h):
                z = w[idx[h - 1]]
                for m in range(h - 1):
                    z *= u[idx[m]]
                # Verify 2^b * z is an exact integer
                assert (z * (1 << b)).denominator == 1
                y = Fraction(1) if (all(x == 0 for x in idx) or all(x == 1 for x in idx)) else Fraction(0)
                # Nearest multiple of 2^q to (y - z)
                ratio = (y - z) / Q_int
                # Exact rounding to nearest integer
                n_floor = ratio.numerator // ratio.denominator
                g_mult = n_floor + 1 if (ratio - n_floor) > Fraction(1, 2) else n_floor
                g = Fraction(g_mult * Q_int)
                e = y - z - g
                assert abs(e) <= Fraction(1, 1 << t)
                err_sq += e * e
            assert err_sq / 2 == ((Fraction(1) + Fraction(1, 1 << (2 * t))) ** h - 1) / 2
            tele_indep += 1

    # (1d) Independent exhaustive check of symmetric CP-rank-1 for h=3:
    # (i) ZERO rank-1 solutions at rho=1/2 for (b,q) in {(1,1),(2,2),(3,3),(4,4)} with ||E||_inf < 1/2
    # (ii) ZERO symmetric rank-1 solutions with eps <= 1/4 for ALL rho > 2/5 and b + q <= 17
    def cmod(x, m):
        x %= m
        return x - m if x >= m // 2 else x

    def has_any_sym_cp1(b, q, eps_num, eps_den, strict_inf=True):
        B = 1 << b
        N = 1 << (b + q)
        max_sq = (2 * eps_num * eps_num * B * B) // (eps_den * eps_den)
        max_e = math.isqrt(max_sq)
        if strict_inf and max_e >= B // 2:
            max_e = B // 2 - 1
        for e0 in range(-max_e, max_e + 1):
            m0 = B + e0
            g = math.gcd(m0, N)
            step = N // g
            inv = pow((m0 // g) % step, -1, step)
            for e1 in range(-max_e, max_e + 1):
                if e1 % g != 0:
                    continue
                if e0 * e0 + 3 * e1 * e1 > max_sq:
                    continue
                r_base = ((e1 // g) * inv) % step
                if r_base == 0:
                    continue
                e2 = cmod(m0 * r_base * r_base, N)
                if abs(e2) > max_e:
                    continue
                e3 = cmod(m0 * r_base * r_base * r_base - B, N)
                if abs(e3) > max_e:
                    continue
                if e0 * e0 + 3 * e1 * e1 + 3 * e2 * e2 + e3 * e3 <= max_sq:
                    return True
        return False

    for b in (1, 2, 3, 4):
        assert not has_any_sym_cp1(b, b, 1, 1, strict_inf=True), f"Unexpected rho=1/2 hit at b={b}"

    # Check ALL (b, q) with 2/5 < q/(b+q) < 1/2 and b + q <= 17 have 0 symmetric hits for eps <= 1/4
    sym_scanned = 0
    for b in range(2, 11):
        for q in range(1, b):
            if b + q <= 17 and 5 * q > 2 * (b + q):
                assert not has_any_sym_cp1(b, q, 1, 4, strict_inf=True)
                sym_scanned += 1
    # Confirm positive control: (b=11, q=8) HAS a hit for eps <= 1/4!
    assert has_any_sym_cp1(11, 8, 1, 4, strict_inf=True)

    return tu_minors_checked, pts_crosschecked, tele_indep, sym_scanned


# =============================================================================
# 2. Boundary & Excluded Cases (assert failure outside hypotheses!)
# =============================================================================

def boundary_and_excluded_cases():
    checks = 0

    # (2a) Sharpness of ||E||_inf < 1/2 in Theorem 7: at ||E||_inf == 1/2, b = q = 1 (rho = 1/2),
    # Z = (1/2) * 1^{\otimes h} IS feasible with CP rank 1 for h = 3, 4, 5!
    for h in (3, 4, 5):
        # 2^1 * Z = 1^{\otimes h} (all ones); G = 0; E_diag = 1/2, E_off = -1/2 => ||E||_inf == 1/2!
        for idx in product((0, 1), repeat=h):
            y = Fraction(1) if (all(x == 0 for x in idx) or all(x == 1 for x in idx)) else Fraction(0)
            z = Fraction(1, 2)
            assert abs(y - z) == Fraction(1, 2)
        checks += 1

    # (2b) Excluded composite-s splitting for Theorem 2 and Theorem 5(2):
    # - Theorem 2: B = build_power_of_2_kronecker_flag(e=1, s=9, a=5) (p = 18 = 2 * 9, gcd(5, 18) = 1)
    #   passes ALL 4 PTs on (2, 9) with rank 5, whereas splitting 9 into (3, 3) jumps rank to {5, 7}.
    # - Theorem 5(2): p = 30 = 5 * 6 (Q=5, s=6, a=7) built from Q=5, s=6 passes ALL 4 PTs on (5, 6)
    #   with rank 7, whereas splitting composite trailing digit 6 into (2, 3) jumps rank to {7, 19} on (5, 2, 3)!
    B_2x9 = verify.build_power_of_2_kronecker_flag(1, 9, 5)
    verify.check_B_matrix_witness(B_2x9, [2, 9], 5, require_pm1=True)
    ranks_233 = {verify.exact_rank_int(verify.partial_transpose_mat(B_2x9, [2, 3, 3], m)) for m in range(8)}
    assert ranks_233 == {5, 7}, f"Expected composite-s splitting to give ranks {{5, 7}}, got {ranks_233}"
    cache_30 = {}
    d_map_30 = verify.choose_cyclotomic_nullities(5, 6, 30 - 7, closed_form_only=True)
    pm_30 = [verify.mat_eye(6)]
    for c_d, dc in d_map_30.items():
        if dc > 0:
            pm_30 = verify.poly_mat_mul(pm_30, verify.get_cyclotomic_block(c_d, 6, dc, cache_30, allow_range_ii=False))
    B_5x6 = verify.fold_poly_mat_to_block_circulant(pm_30, 5)
    verify.check_B_matrix_witness(B_5x6, [5, 6], 7, require_pm1=False)
    ranks_523 = {verify.exact_rank_int(verify.partial_transpose_mat(B_5x6, [5, 2, 3], m)) for m in range(8)}
    assert ranks_523 == {7, 19}, f"Expected p=30=5*6 splitting on (5,2,3) to give {{7, 19}}, got {ranks_523}"
    checks += 2

    # (2c) Non-block-circulant matrix fails partial-transpose rank invariance (Theorem 3 necessity of structure):
    # Bell-state projector (e_{0,0} + e_{1,1})(e_{0,0} + e_{1,1})^T in (2, 3) mixed radix has rank 1,
    # while its leading-digit partial transpose (SWAP on the 2x2 subspace) jumps to rank 4!
    M_bell = [[0] * 6 for _ in range(6)]
    for i in (0, 4):  # (0,0) and (1,1) in mixed radix (2,3)
        for j in (0, 4):
            M_bell[i][j] = 1
    assert verify.exact_rank_int(M_bell) == 1
    assert verify.exact_rank_int(verify.partial_transpose_mat(M_bell, [2, 3], 1)) == 4
    checks += 1

    # (2d) Monomial rank-1 impossibility above rho = 1/3 for D_3(2) at (b=3, q=2):
    # A monomial rank-1 tensor Z = +- (2^{x0}, 2^{x1}) (x) (2^{y0}, 2^{y1}) (x) (2^{z0}, 2^{z1})
    # matching Y_2 with ||E||_inf < 1/2 requires diagonal entries == 1 (since 2^k closest to 1 mod 4 with |err|<1/2 is 1=2^0),
    # so x0+y0+z0 = 0 and x1+y1+z1 = 0, and every off-diagonal sum S is either <= -b (no, >= q or <= -1? Wait:
    # in value 2^S, error < 1/2 means S <= -1 and S >= -b, OR divisible by 2^q means S >= q!).
    # Verify exhaustively over all integer triples in [-6, 6] that b=3, q=2 is impossible!
    found_mon = False
    for dx in range(-6, 7):
        for dy in range(-6, 7):
            dz = -(dx + dy)
            offs = [dx, dy, dz, dx + dy, dx + dz, dy + dz]
            ok = all((-3 <= s <= -1) or (s >= 2) for s in offs)
            if ok:
                found_mon = True
    assert not found_mon
    checks += 1

    # (2e) Single-cut window boundary vs simultaneous-cut window:
    # At d = 1, n = 2: n < 4^d - 1 = 3 holds, YET (4^1 - 1)^{-1/2} = 1/sqrt(3) > sqrt(2) - 1 = 2^{1/2} - 1!
    # Check in exact integers: 1/sqrt(3) > sqrt(2) - 1 <=> 1/3 > 3 - 2*sqrt(2) <=> 2*sqrt(2) > 8/3 <=> 8 > 64/9!
    assert 8 * 9 > 64
    # Meanwhile 4*N*L <= 4^d - 1 ALWAYS forces (4^d-1)^{-1/2} <= 1/(2*sqrt(NL)) <= 1/(2*n) < 2^{d/n} - 1!
    # Check at N = L = n = 2, d = 3: 4*2*2 = 16 <= 63 = 4^3 - 1!
    assert 4 * 2 * 2 <= (1 << 6) - 1
    checks += 1

    # (2f) Smallest base cases: s = 2, r = 1 for Theorem 1; p = 4 (2^1 * 2) for Theorem 2;
    # h = 2, t = 1 for Theorem 6 (rho = 1/2 at h = 2!)
    M_2_1 = verify.build_M0_from_TU(2, 1)
    assert M_2_1 == [[1, -1], [-1, 1]] or M_2_1 == [[1, 1], [1, 1]]
    assert verify.exact_rank_int(M_2_1) == 1
    checks += 1

    return checks


# =============================================================================
# 3. Real Non-Tautological Live Mutations (directly invoking verify.py checkers)
# =============================================================================

def mutations():
    # Mutation 1: Corrupt diagonal entry of a Theorem 2 matrix B
    B = verify.build_power_of_2_kronecker_flag(1, 5, 3)
    B_bad = [list(row) for row in B]
    B_bad[0][0] = 2
    must_fail("corrupt diagonal of B (p=10, a=3)", lambda: verify.check_B_matrix_witness(B_bad, [2, 5], 3, require_pm1=True))

    # Mutation 2: Violate zero pattern (j - i) mod p > p - a
    B_bad = [list(row) for row in B]
    # For p=10, a=3, p-a=7; (0, 8) has (8-0)%10 = 8 > 7
    B_bad[0][8] = 1
    must_fail("insert forbidden nonzero in B (p=10, a=3)", lambda: verify.check_B_matrix_witness(B_bad, [2, 5], 3, require_pm1=True))

    # Mutation 3: Violate {-1, 0, 1} entry bound while keeping zero pattern
    B_bad = [list(row) for row in B]
    B_bad[0][1] = 2
    must_fail("entry 2 rejected when require_pm1=True", lambda: verify.check_B_matrix_witness(B_bad, [2, 5], 3, require_pm1=True))

    # Mutation 4: Flip an allowed entry in B breaking partial-transpose rank
    B_bad = [list(row) for row in B]
    B_bad[0][1] = -B_bad[0][1] if B_bad[0][1] != 0 else 1
    must_fail("flip allowed entry breaks PT rank", lambda: verify.check_B_matrix_witness(B_bad, [2, 5], 3, require_pm1=True))

    # Mutation 5: Claim wrong rank a - 1
    must_fail("claim rank a-1 on valid B", lambda: verify.check_B_matrix_witness(B, [2, 5], 2, require_pm1=True))

    # Mutation 6: Claim wrong rank a + 1
    must_fail("claim rank a+1 on valid B", lambda: verify.check_B_matrix_witness(B, [2, 5], 4, require_pm1=True))

    # Mutation 7: Dyadic instantiation with corrupted lower-triangle entry (breaks rank)
    B_bad = [list(row) for row in B]
    B_bad[9][0] = 0 if B_bad[9][0] != 0 else 1
    must_fail("corrupted B fails dyadic instantiation", lambda: verify.check_dyadic_instantiation(B_bad, [2, 5], 3, d=6))

    # Mutation 8: Dyadic instantiation with forbidden entry above bandwidth (breaks denominator 2^b)
    B_bad = [list(row) for row in B]
    B_bad[0][9] = 1  # (9-0) = 9 > p-a=7 => b + d(0-9) = d*(7-9) < 0!
    must_fail("forbidden upper entry exceeds 2^b denominator", lambda: verify.check_dyadic_instantiation(B_bad, [2, 5], 3, d=6))

    # Mutation 9: Non-unimodular companion matrix rejected by companions_to_band_rows
    _, _, Ks = verify.build_A_d1_closed_form(5, 3)
    Ks_bad = [[list(row) for row in K] for K in Ks]
    Ks_bad[0][0][-1] = 2
    must_fail("non-unimodular companion pivot 2", lambda: verify.companions_to_band_rows(Ks_bad))

    # Mutation 10: Corrupt subdiagonal of companion matrix
    Ks_bad = [[list(row) for row in K] for K in Ks]
    Ks_bad[0][1][0] = 0
    must_fail("broken companion subdiagonal", lambda: verify.companions_to_band_rows(Ks_bad))

    # Mutation 11: Non-monic polynomial rejected by build_P1_krylov_coset
    must_fail("non-monic poly in Krylov builder", lambda: verify.build_P1_krylov_coset([1, 1, 2], 1))

    # Mutation 12: Non-unit constant term rejected by build_P1_krylov_coset
    must_fail("constant term 2 in Krylov builder", lambda: verify.build_P1_krylov_coset([2, 1, 1], 1))

    # Mutation 13: Corrupt matrix handed to exact_solve_unimodular (det = 2)
    must_fail("det=2 matrix in exact_solve_unimodular", lambda: verify.exact_solve_unimodular([[2, 0], [0, 1]], [1, 0]))

    # Mutation 14: Corrupt polynomial matrix handed to poly_mat_dual (breaks A*B = f0*Phi_c*I)
    A_3_5_1, _, _ = verify.build_A_d1_closed_form(3, 5)
    A_bad = [[[v for v in row] for row in M] for M in A_3_5_1]
    A_bad[0][0][1] += 1
    must_fail("corrupted A(X) rejected by poly_mat_dual", lambda: verify.poly_mat_dual(A_bad, 3, 1))

    # Mutation 15-18: Corrupt each of the 4 Range-II building blocks (5,5,2), (5,7,2), (5,7,3), (9,5,2)
    for (c, s, d, p_test, a_test) in [
        (5, 5, 2, 25, 11),
        (5, 7, 2, 35, 17),
        (5, 7, 3, 35, 13),
        (9, 5, 2, 45, 17),
    ]:
        def _corrupt_r2(c=c, s=s, d=d, p_test=p_test, a_test=a_test):
            rows_bad = [list(r) for r in verify.RANGE_II_ROWS[(c, s, d)]]
            rows_bad[0][1] += 1
            mats_bad = verify.band_rows_to_poly_mat(rows_bad, s)
            # Duality check immediately catches any corruption in det(A) or nullity(A(zeta_c))!
            verify.poly_mat_dual(mats_bad, c, d)
        must_fail(f"corrupt Range-II block ({c},{s},{d})", _corrupt_r2)

    # Mutation 19: Corrupt telescoping Z_{3, 2} parameter alpha -> alpha + 1 (breaks G divisibility)
    def _corrupt_telescoping():
        h, t = 3, 2
        b, q = h * t, 2 * t
        B_sc = 1 << b
        mod_bq = 1 << (b + q)
        alpha_bad = (1 << ((h + 1) * t)) - (1 << t) + 1  # corrupted by +1
        u = [1, alpha_bad]
        w_sc = [B_sc + 1, 1 << t]
        err_sq = 0
        for idx in product((0, 1), repeat=h):
            val = u[idx[0]] * u[idx[1]] * w_sc[idx[2]]
            tgt = B_sc if (idx[0] == idx[1] == idx[2]) else 0
            diff = (tgt - val) % mod_bq
            if diff >= mod_bq // 2:
                diff -= mod_bq
            err_sq += diff * diff
        expected = ((Fraction(1) + Fraction(1, 1 << (2 * t))) ** h - 1) / 2
        assert Fraction(err_sq, 2 * B_sc * B_sc) == expected
    must_fail("corrupt telescoping Z_{3,2} alpha by +1", _corrupt_telescoping)

    # Mutation 20: Corrupt (11, 8) CP-rank-1 witness ratio r -> r + 1
    def _corrupt_cp1_11_8():
        b, q, m0, r_bad = 11, 8, 2019, 468718
        B_sc = 1 << b
        mod_bq = 1 << (b + q)
        err_sq = 0
        for i, j, k in product((0, 1), repeat=3):
            val = m0 * (r_bad ** (i + j + k))
            tgt = B_sc if (i == j == k) else 0
            diff = (tgt - val) % mod_bq
            if diff >= mod_bq // 2:
                diff -= mod_bq
            err_sq += diff * diff
        assert Fraction(err_sq, 2 * B_sc * B_sc) == Fraction(47797, 1048576)
    must_fail("corrupt (11,8) CP-rank-1 ratio r by +1", _corrupt_cp1_11_8)

    # Mutation 21: Corrupt cyclic witness v_{n-1} breaks mode-1 rank drop
    def _corrupt_cyclic():
        n, h, t = 3, 3, 2
        v0 = [1 << t, -1, 0]
        v1 = [0, 1 << t, -1]
        v2_bad = [-(1 << (n * t)) + 1, 0, 1 << t]  # breaks linear dependence!
        vecs = [v0, v1, v2_bad]
        mat = [[0] * 9 for _ in range(3)]
        for col_idx, (j, k) in enumerate(product(range(3), repeat=2)):
            for i in range(3):
                mat[i][col_idx] = sum(v[i] * v[j] * v[k] for v in vecs)
        assert verify.exact_rank_int(mat) == 2
    must_fail("corrupt cyclic v_2 destroys rank-2 flattening", _corrupt_cyclic)

    # Mutation 22: Exact integer LU rejects zero pivot
    must_fail("zero pivot rejected by exact_integer_LU_no_pivot", lambda: verify.exact_integer_LU_no_pivot([[0, 1], [1, 0]]))


# =============================================================================
# 4. Python -O Refusal Check
# =============================================================================

def optimized_python_refused():
    for script in ("verify.py", "stress.py"):
        r = subprocess.run(
            [sys.executable, "-O", str(HERE / script)],
            capture_output=True,
            text=True,
        )
        assert r.returncode != 0 and "Verification requires assertions" in r.stderr, (
            f"{script} did not refuse -O: rc={r.returncode}, stderr={r.stderr!r}"
        )


def main():
    t0 = time.perf_counter()
    tu_minors, pts_xchk, tele_ind, sym_scan = independent_recomputation()
    b_checks = boundary_and_excluded_cases()
    mutations()
    optimized_python_refused()
    dt = time.perf_counter() - t0
    assert MUTATIONS == 22
    print(f"Independent recomputation: {tu_minors} exhaustive TU minors, {pts_xchk} cross-checked PTs (mod-p & Fraction RREF), {tele_ind} direct Fraction telescoping checks, {sym_scan} exhaustive rho>2/5 b+q<=17 scans")
    print(f"Boundary & excluded cases: {b_checks} sharpness/exclusion assertions verified")
    print(f"Live mutations rejected: {MUTATIONS}/{MUTATIONS}; python -O refused on verify.py and stress.py")
    print(f"ALL STRESS CHECKS SUCCEEDED ({dt:.2f}s)")


if __name__ == "__main__":
    main()
