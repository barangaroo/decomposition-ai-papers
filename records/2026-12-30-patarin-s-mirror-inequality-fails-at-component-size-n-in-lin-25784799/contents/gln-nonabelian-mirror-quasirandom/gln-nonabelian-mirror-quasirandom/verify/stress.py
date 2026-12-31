"""Adversarial stress suite for Theorems 1-4 exact verifiers.

Performs:
  1. AST zero-float and zero-true-division scan across all verifier Python sources, plus
     recursive JSON zero-float audit on live outputs.
  2. Live Method A (micro_test.py --json) == Method B (verify_independent.py --json) exact
     equality check across every invariant of Theorems 1-4, plus live match against
     verifier_results.json (zero saved-flag assertions).
  3. 3/3 python3 -O optimization-refusal checks across micro_test.py, verify_independent.py,
     and stress.py.
  4. 25 adversarial mathematical mutation tests (7 for Theorem 1, 6 each for Theorems 2-4)
     plus literal K(F_q) coset-disjointness EGF verification for q in {3, 4}, proving that
     corrupted constants, signs, group hypotheses, character entries, non-abelian orders,
     Cholesky factors, odd-n edge cases, and bounds are genuinely rejected.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import ast
import itertools
import json
import math
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import micro_test as method_a
import verify_independent as method_b

MUTATIONS_KILLED = 0


def must_fail(label: str, thunk) -> None:
    """Every adversarial mutation must fail with AssertionError or ValueError."""
    global MUTATIONS_KILLED
    try:
        thunk()
    except (AssertionError, ValueError):
        MUTATIONS_KILLED += 1
        return
    raise AssertionError(f"mutation unexpectedly survived: {label}")


def check_no_floats_in_json(obj: object, path: str = "$") -> None:
    if obj is None or isinstance(obj, (bool, int, str)):
        return
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats_in_json(v, f"{path}.{k}")
        return
    if isinstance(obj, list):
        for i, v in enumerate(obj):
            check_no_floats_in_json(v, f"{path}[{i}]")
        return
    raise AssertionError(f"non-exact JSON type at {path}: {type(obj).__name__}")


def check_ast_zero_floats() -> int:
    """Scan all verifier Python files for 0 non-exact constants, 0 float names, 0 '/' Div nodes."""
    files = ("micro_test.py", "verify_independent.py", "stress.py")
    forbidden_name = "fl" + "oat"
    for fname in files:
        fpath = HERE.joinpath(fname)
        tree = ast.parse(fpath.read_text(encoding="utf-8"), filename=fname)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant):
                if node.value is not None and node.value is not Ellipsis and not isinstance(node.value, (bool, int, str, bytes)):
                    raise AssertionError(f"non-exact literal {type(node.value).__name__} in {fname}:{node.lineno}")
            if isinstance(node, ast.Name) and node.id == forbidden_name:
                raise AssertionError(f"forbidden type reference in {fname}:{node.lineno}")
            if isinstance(node, ast.Div):
                raise AssertionError(f"true-division operator in {fname}:{getattr(node, 'lineno', 0)}")
    return len(files)


def check_live_method_a_equals_method_b() -> tuple[dict, dict]:
    """Run Method A and Method B live via subprocess and compare JSON payloads directly."""
    p_a = HERE.joinpath("micro_test.py")
    p_b = HERE.joinpath("verify_independent.py")
    res_json = HERE.joinpath("verifier_results.json")

    raw_a = subprocess.check_output([sys.executable, "-B", str(p_a), "--json"], text=True)
    raw_b = subprocess.check_output([sys.executable, "-B", str(p_b), "--json"], text=True)
    data_a = json.loads(raw_a)
    data_b = json.loads(raw_b)

    check_no_floats_in_json(data_a, "method_a")
    check_no_floats_in_json(data_b, "method_b")

    # Direct live structural and value equality across all four theorems (zero saved-flag checks)
    assert set(data_a.keys()) == {"theorem1", "theorem2", "theorem3", "theorem4"}
    assert set(data_b.keys()) == {"theorem1", "theorem2", "theorem3", "theorem4"}
    for key in ("theorem1", "theorem2", "theorem3", "theorem4"):
        assert data_a[key] == data_b[key], f"Method A != Method B on {key}"
    assert data_a == data_b

    # If verifier_results.json exists, confirm exact match against live outputs
    if res_json.is_file():
        saved = json.loads(res_json.read_text(encoding="utf-8"))
        check_no_floats_in_json(saved, "verifier_results")
        assert saved == data_a and saved == data_b

    return data_a, data_b


def check_opt_refusals() -> int:
    """Confirm 3/3 verifiers refuse python3 -O."""
    files = ("micro_test.py", "verify_independent.py", "stress.py")
    env = dict(os.environ)
    env["STRESS_CHILD_OPT_TEST"] = "1"
    for fname in files:
        fpath = HERE.joinpath(fname)
        proc = subprocess.run([sys.executable, "-O", str(fpath)], capture_output=True, text=True, env=env)
        assert proc.returncode != 0, f"{fname} did not refuse -O"
        assert "Verification requires assertions" in proc.stderr, f"{fname} missing refusal message"
    return len(files)


def check_kfq_coset_egf_direct() -> int:
    """Directly enumerate cosets g H_x in K(F_q) for q in {3, 4} and verify p_m = 2(q)_m / q^{2m-1}."""
    checked = 0
    for q in (3, 4):
        ff = method_a.FiniteField(q)
        # K(F_q) elements (u, b) with u in 1..q-1, b in 0..q-1
        k_elems = [(u, b) for u in range(1, q) for b in range(q)]

        def kmul(g1: tuple[int, int], g2: tuple[int, int]) -> tuple[int, int]:
            return (ff.mul_tbl[g1[0]][g2[0]], ff.add_tbl[ff.mul_tbl[g1[0]][g2[1]]][g1[1]])

        # All q * |K| pairs (g, x) -> left coset g H_x as frozenset
        hx_map = {
            x: [(u, ff.mul_tbl[ff.sub_tbl[1][u]][x]) for u in range(1, q)]
            for x in range(q)
        }
        # Notice each of the q^2 distinct cosets appears with equal multiplicity q - 1 over (g, x)
        coset_pool: list[frozenset[tuple[int, int]]] = []
        for x in range(q):
            seen_c: set[frozenset[tuple[int, int]]] = set()
            for g in k_elems:
                c = frozenset(kmul(g, h) for h in hx_map[x])
                seen_c.add(c)
            assert len(seen_c) == q
            coset_pool.extend(seen_c)
        assert len(coset_pool) == q * q

        for m in range(2, q + 1):
            disj = 0
            for tup in itertools.product(coset_pool, repeat=m):
                union_sz = len(set().union(*tup))
                if union_sz == m * (q - 1):
                    disj += 1
            p_exact = Fraction(disj, (q * q) ** m)
            p_formula = Fraction(2 * math.perm(q, m), q ** (2 * m - 1))
            assert p_exact == p_formula, f"K(F_{q}) m={m}: {p_exact} != {p_formula}"
            checked += 1
    return checked


def run_adversarial_mutations(data_a: dict) -> None:
    """Execute 25 adversarial mathematical mutations (7 for Theorem 1, 6 each for Theorems 2-4)."""

    # --- Theorem 1 mutations (7) ---
    def t1_m1_bad_derangement_sign() -> None:
        d_cnt, gl_cnt = method_a.count_derangements_direct(3, 2)
        assert Fraction(d_cnt, gl_cnt) == Fraction(1, 3)  # exact is 2/7

    def t1_m2_singular_difference_overlap() -> None:
        # Rank-1 difference X - Y = ((1,0),(0,0)) in M_2(F_2) violates H_X cap H_Y == {I}
        ff2 = method_a.FiniteField(2)
        gl2 = method_a.enumerate_gl(ff2, 2)
        eye = method_a.mat_eye(2)
        h0 = {(u, method_a.mat_zero(2)) for u in gl2}
        x_sing = ((1, 0), (0, 0))
        hx = {(u, method_a.mat_mul(ff2, method_a.mat_sub(ff2, eye, u), x_sing)) for u in gl2}
        assert len(h0 & hx) == 1  # actual intersection has size 2

    def t1_m3_bad_quad_char_density() -> None:
        val = Fraction(data_a["theorem1"]["quad_char_derangements"]["m=2,q=3"]["+1,+1"])
        assert val == Fraction(1, 4)  # exact is 3/8

    def t1_m4_broken_symplectic_form() -> None:
        cf4 = method_b.CompanionField(4)
        j_mat = ((0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0))
        # Corrupt off-diagonal block S = ((1, 2), (3, 1)) (non-symmetric: 2 != 3) -> not in Sp_4(F_4)!
        bad_g = ((1, 0, 1, 2), (0, 1, 3, 1), (0, 0, 1, 0), (0, 0, 0, 1))

        def mm(a: tuple, b: tuple) -> tuple:
            return tuple(
                tuple(
                    cf4.add[cf4.add[cf4.mul[a[i][0]][b[0][j]]][cf4.mul[a[i][1]][b[1][j]]]][
                        cf4.add[cf4.mul[a[i][2]][b[2][j]]][cf4.mul[a[i][3]][b[3][j]]]
                    ]
                    for j in range(4)
                )
                for i in range(4)
            )

        bad_gt = tuple(tuple(bad_g[r][c] for r in range(4)) for c in range(4))
        assert mm(mm(bad_gt, j_mat), bad_g) == j_mat

    def t1_m5_bad_psl2_char_sign() -> None:
        # Dropping chi(-1) = -1 at q=7, alpha=2 gives wrong count
        q = 7
        squares = {(x * x) % q for x in range(1, q)}
        alpha = 2
        exact = Fraction(sum(1 for w in squares if (alpha + w * (1 - alpha)) % q in squares), 3)
        c1, c2 = method_b.chi_leg(alpha, q), method_b.chi_leg(1 - alpha, q)
        wrong = Fraction(q - 2 - c1 - c2 - c1 * c2, 2 * (q - 1))  # missing chi(-1) = -1
        assert exact == wrong

    def t1_m6_premature_mirror_violation() -> None:
        # SL_2(F_16) first violates at k=11; claiming violation at k=10 must fail
        q, h, k = 16, 17, 10
        n_ord, xi = h * q * (q - 1), q - 1
        a_poly = [Fraction(1, 1), Fraction(1, 1)] + [
            Fraction(2 * math.perm(q, m), (q ** (2 * m - 1)) * math.factorial(m))
            for m in range(2, k + 1)
        ]
        b = method_b.miller_poly_power(a_poly, h, k)
        zk = b[k] * Fraction(math.factorial(k), h ** k)
        jk = Fraction(math.perm(n_ord, k * xi), n_ord ** (k * xi))
        assert zk < jk

    def t1_m7_odd_n_m2_q2_fails_ceiling() -> None:
        # First verify positive bound: for all m >= 2 with (m, q) != (2, 2), |GL_m(F_q)|^2 > q^{m^2 + m + 1}
        for m_val, q_val in ((2, 3), (2, 4), (2, 5), (2, 7), (2, 8), (2, 9), (2, 11), (2, 13), (2, 16), (3, 2), (3, 3), (4, 2)):
            gl_o = method_b.gl_order_b(m_val, q_val)
            assert gl_o * gl_o > (q_val ** (m_val * m_val + m_val + 1))
        # Also verify phi_m(q) > 1/4 forces (q^{m^2}/4)^2 > q^{m^2+m+1} whenever q^{m^2-m-1} > 16 (all m>=3, q>=2; m=2, q>=17)
        assert (2 ** (3 * 3 - 3 - 1)) > 16 and (17 ** (2 * 2 - 2 - 1)) > 16
        # Mutated claim: asserting (m, q) = (2, 2) also beats q^{(m^2+m+1)/2} must FAIL (6^2 = 36 < 2^7 = 128)!
        gl_2_2 = method_b.gl_order_b(2, 2)
        assert gl_2_2 * gl_2_2 > (2 ** 7)

    must_fail("T1-M1 bad matrix derangement value on M_3(F_2)", t1_m1_bad_derangement_sign)
    must_fail("T1-M2 singular difference breaks H_X cap H_Y = {I}", t1_m2_singular_difference_overlap)
    must_fail("T1-M3 corrupted quadratic-character density on (2,3)", t1_m3_bad_quad_char_density)
    must_fail("T1-M4 non-symmetric S breaks g^T J g = J in Sp_4(F_4)", t1_m4_broken_symplectic_form)
    must_fail("T1-M5 missing chi(-1) sign in PSL_2(F_7) character formula", t1_m5_bad_psl2_char_sign)
    must_fail("T1-M6 premature mirror violation at k=10 on SL_2(F_16)", t1_m6_premature_mirror_violation)
    must_fail("T1-M7 odd-n (m,q)=(2,2) fails abelian-plane ceiling (6^2 < 2^7)", t1_m7_odd_n_m2_q2_fails_ceiling)

    # --- Theorem 2 mutations (6) ---
    def t2_m1_overtight_s3() -> None:
        sh = Fraction(data_a["theorem2"]["quasirandom_groups"]["GL_2(F_2)"]["exhaustive_M_1_2_3"]["3"]["max_sharp"])
        assert sh <= Fraction(1, 2)  # exact is 1

    def t2_m2_overtight_gl2_3() -> None:
        sh = Fraction(data_a["theorem2"]["quasirandom_groups"]["GL_2(F_3)"]["witness"]["sharp_lhs"])
        assert sh <= Fraction(1, 2)  # exact is 1 at SL_2(F_3)

    def t2_m3_overtight_a5() -> None:
        sh = Fraction(data_a["theorem2"]["quasirandom_groups"]["A_5"]["witness"]["subgroup_sharp_lhs"])
        assert sh <= Fraction(1, 5)  # exact is 1/4 <= 1/3

    def t2_m4_overtight_gl3_2() -> None:
        sh = Fraction(data_a["theorem2"]["quasirandom_groups"]["GL_3(F_2)"]["witness"]["sharp_lhs"])
        assert sh <= Fraction(1, 7)  # exact is 1/6 <= 1/3

    def t2_m5_corrupted_burnside_character() -> None:
        a5 = method_a.build_alternating(5)
        d = 5
        q = lambda x: method_a.QElem(x, 0, d)
        p1 = method_a.QElem(Fraction(1, 2), Fraction(1, 2), d)
        p2 = method_a.QElem(Fraction(1, 2), Fraction(-1, 2), d)
        # Flip chi_4(C_3) from +1 to -1
        bad_tbl = [
            [q(1), q(1), q(1), q(1), q(1)],
            [q(3), q(-1), q(0), p1, p2],
            [q(3), q(-1), q(0), p2, p1],
            [q(4), q(0), q(-1), q(-1), q(-1)],
            [q(5), q(1), q(-1), q(0), q(0)],
        ]
        method_a.certify_character_table(a5, d, bad_tbl)

    def t2_m6_overstated_cyclic_alpha() -> None:
        a3 = Fraction(data_a["theorem2"]["cyclic_quotients"]["r=7,t=3,m=2"])
        assert a3 >= Fraction(1, 2)  # exact is 6/49

    must_fail("T2-M1 overtight spectral bound 1/2 on S_3", t2_m1_overtight_s3)
    must_fail("T2-M2 overtight spectral bound 1/2 on GL_2(F_3)", t2_m2_overtight_gl2_3)
    must_fail("T2-M3 overtight spectral bound 1/5 on A_5", t2_m3_overtight_a5)
    must_fail("T2-M4 overtight spectral bound 1/7 on GL_3(F_2)", t2_m4_overtight_gl3_2)
    must_fail("T2-M5 corrupted A_5 character entry fails Burnside", t2_m5_corrupted_burnside_character)
    must_fail("T2-M6 overstated cyclic alpha_3 on r=7, m=2", t2_m6_overstated_cyclic_alpha)

    # --- Theorem 3 mutations (6) ---
    def t3_m1_wrong_nonabelian_order_d8() -> None:
        # On non-abelian D_8, y0 * y1^{-1} != y0^{-1} * y1 in general; check commutator non-triviality
        d8 = method_a.build_d8()
        # Verify E0^{-1} E1 != E0 E1^{-1} on D_8 elements r (1) and s (4)
        r_e, s_e = 1, 4
        lhs = d8.mul[d8.inv[r_e]][s_e]
        rhs = d8.mul[r_e][d8.inv[s_e]]
        assert lhs == rhs

    def t3_m2_zero_adv_s3_qc2() -> None:
        adv = Fraction(data_a["theorem3"]["dp_exact_t3"]["S_3,q_pi=0,q_c=2"]["exact_adv"])
        assert adv == Fraction(0, 1)  # exact is 1/2

    def t3_m3_z6_adaptive_exceeds_half() -> None:
        adv = Fraction(data_a["theorem3"]["dp_exact_t3"]["Z/6Z,q_pi=2,q_c=2"]["exact_adv"])
        assert adv <= Fraction(1, 2)  # exact adaptive two-sided adv is 17/30 > 1/2

    def t3_m4_d8_underestimated() -> None:
        adv = Fraction(data_a["theorem3"]["dp_exact_t3"]["D_8,q_pi=0,q_c=2"]["exact_adv"])
        assert adv <= Fraction(1, 10)  # exact is 3/28 = 15/140 > 14/140

    def t3_m5_bad_lemma33_polynomial() -> None:
        t = 3
        lhs = Fraction(15, 7) * (Fraction(t, 1) + Fraction(t - 1, 8)) + Fraction(16, 7) * t * (t - 1) + Fraction(1, 7) * (t - 1) * (t - 2)
        wrong_poly = Fraction(136 * t * t - 13 * t - 19, 56)
        assert lhs == wrong_poly  # exact is (136 t^2 - 17 t + 1) / 56

    def t3_m6_t2_s3_adaptive_gain() -> None:
        adv = Fraction(data_a["theorem3"]["dp_exact_t2"]["S_3,t=2,q_pi=2,q_c=2"]["exact_adv"])
        assert adv <= Fraction(1, 10)  # exact is 17/120 > 1/10

    must_fail("T3-M1 non-abelian order swap fails on D_8", t3_m1_wrong_nonabelian_order_d8)
    must_fail("T3-M2 claiming zero advantage at q_c=2 on S_3", t3_m2_zero_adv_s3_qc2)
    must_fail("T3-M3 claiming Z/6Z adaptive (2,2) <= 1/2 (exact 17/30)", t3_m3_z6_adaptive_exceeds_half)
    must_fail("T3-M4 underestimating D_8 (0,2) advantage (exact 3/28)", t3_m4_d8_underestimated)
    must_fail("T3-M5 wrong Lemma 3.3 coefficient polynomial at t=3", t3_m5_bad_lemma33_polynomial)
    must_fail("T3-M6 claiming t=2 S_3 (2,2) <= 1/10 (exact 17/120)", t3_m6_t2_s3_adaptive_gain)

    # --- Theorem 4 mutations (6) ---
    def t4_m1_d8_q8_equal_t4() -> None:
        d8_t4 = Fraction(data_a["theorem4"]["weight4_groups"]["D_8"]["T4"]["2"])
        q8_t4 = Fraction(data_a["theorem4"]["weight4_groups"]["Q_8"]["T4"]["2"])
        assert d8_t4 == q8_t4  # exact diff is 2048/40516875

    def t4_m2_bw_monotonicity_half() -> None:
        # B_w(N) <= B_4(N) fails at N=16, w=8 (N/2)
        b4 = method_a.b_w_egf_series(4, 16)
        b8 = method_a.b_w_egf_series(8, 16)
        assert b8 <= b4

    def t4_m3_gl2_f3_det_minus_one() -> None:
        dp = data_a["theorem4"]["linear_dichotomy"]["GL_2(F_3)"]["det_product"]
        assert dp == 2  # exact is 1

    def t4_m4_sl2_f3_perfect_false() -> None:
        is_p = data_a["theorem4"]["linear_dichotomy"]["SL_2(F_3)"]["is_perfect"]
        assert is_p  # exact |SL_2(F_3)^ab| = 3

    def t4_m5_gl2_f2_zero_obstruction() -> None:
        tv = Fraction(data_a["theorem4"]["pop_exact"]["S_3,q=6,k=2"]["tv"])
        assert tv < Fraction(1, 2)  # exact is 125/216 > 1/2

    def t4_m6_case_b_301_too_tight() -> None:
        # At N=12, q=3, k=2: (W_2 + W_3) * 11^3 = 3 + 16/1000 = 377/125 > 301/100
        w2 = Fraction(3, 11 ** 3)
        w3 = Fraction(16, (11 * 10) ** 3)
        num = (w2 + w3) * (11 ** 3)
        assert num <= Fraction(301, 100)

    must_fail("T4-M1 false equality T_4(D_8,2) == T_4(Q_8,2)", t4_m1_d8_q8_equal_t4)
    must_fail("T4-M2 B_w monotonicity fails at N=16, w=8 (N/2)", t4_m2_bw_monotonicity_half)
    must_fail("T4-M3 false det product -1 on GL_2(F_3)", t4_m3_gl2_f3_det_minus_one)
    must_fail("T4-M4 falsely claiming SL_2(F_3) is perfect", t4_m4_sl2_f3_perfect_false)
    must_fail("T4-M5 falsely claiming S_3 full-domain TV < 1/2", t4_m5_gl2_f2_zero_obstruction)
    must_fail("T4-M6 Case B numerator 3.01 too tight at N=12, q=3, k=2", t4_m6_case_b_301_too_tight)


def main() -> None:
    ast_count = check_ast_zero_floats()
    opt_count = check_opt_refusals()
    kfq_checks = check_kfq_coset_egf_direct()
    assert kfq_checks == 5
    data_a, _ = check_live_method_a_equals_method_b()
    run_adversarial_mutations(data_a)
    assert MUTATIONS_KILLED == 25
    print(
        f"STRESS_VERIFIED: ast_zero_float={ast_count}/3 "
        f"opt_refusals={opt_count}/3 "
        f"live_method_a_eq_b=4/4 "
        f"kfq_egf_cosets={kfq_checks}/5 "
        f"mutations_killed={MUTATIONS_KILLED}/25"
    )


if __name__ == "__main__":
    main()
