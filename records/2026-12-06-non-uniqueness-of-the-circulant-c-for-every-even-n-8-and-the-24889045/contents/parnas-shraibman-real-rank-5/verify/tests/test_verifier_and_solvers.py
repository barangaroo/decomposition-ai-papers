"""Calibration tests (all examples in Parnas-Shraibman realrank.tex + Sperner D_n)
and negative mutation/tamper tests verifying every PASS comes from an assertion that can fail.
"""

import ast
import os
import random
import sys

VERIFY_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, VERIFY_DIR)

from exact_verifier import (
    VerificationError,
    apply_permutation,
    assert_basic,
    basicness_report,
    canonical_form,
    circulant_C2k,
    exact_det_bareiss,
    exact_real_rank,
    find_2sum_witness,
    find_isomorphism,
    has_2sum,
    is_basic,
    kernel,
    transpose,
    validate_binary_matrix,
    verify_binary_decomposition,
    verify_binary_rectangles,
    verify_boolean_decomposition,
    verify_boolean_rectangles,
    verify_isolation_set,
    verify_isomorphism,
)
from exact_solvers import (
    enumerate_all_isolation_sets,
    full_invariant_audit,
    solve_binary_rank,
    solve_binary_rank_bb,
    solve_binary_rank_sat,
    solve_boolean_rank,
    solve_boolean_rank_sat,
    solve_boolean_rank_setcover,
    solve_isolation,
    solve_isolation_maxclique,
    solve_isolation_row_backtrack,
)


def assert_raises(exc_type, fn, *args, **kwargs):
    try:
        fn(*args, **kwargs)
    except exc_type:
        return
    except Exception as e:
        raise AssertionError(f"Expected {exc_type.__name__}, got {type(e).__name__}: {e}")
    raise AssertionError(f"Expected {exc_type.__name__} to be raised, but call succeeded!")


def test_zero_float_policy():
    """Verify via AST that exact_verifier.py and exact_solvers.py contain ZERO floats or float libs."""
    banned_imports = {"numpy", "scipy", "math", "cmath", "statistics", "torch", "jax"}
    for fname in ["exact_verifier.py", "exact_solvers.py"]:
        path = os.path.join(VERIFY_DIR, fname)
        with open(path, "r") as f:
            tree = ast.parse(f.read(), filename=fname)
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, float):
                raise AssertionError(f"Float literal {node.value} found in {fname}!")
            if isinstance(node, ast.Name) and node.id == "float":
                raise AssertionError(f"Reference to float found in {fname}!")
            if isinstance(node, ast.Import):
                for alias in node.names:
                    if alias.name.split(".")[0] in banned_imports:
                        raise AssertionError(f"Banned float-library import {alias.name} in {fname}!")
            if isinstance(node, ast.ImportFrom) and node.module:
                if node.module.split(".")[0] in banned_imports:
                    raise AssertionError(f"Banned float-library import {node.module} in {fname}!")
    print("[PASS] Zero-float AST audit on exact_verifier.py & exact_solvers.py")


def test_paper_rank3_examples():
    """Calibrate against the 7 rank-3 3x3 representatives (Figure 2, realrank.tex lines 662-715)."""
    reps = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1]],  # A1
        [[1, 0, 0], [0, 1, 0], [0, 1, 1]],  # A2
        [[1, 0, 0], [0, 1, 0], [1, 1, 1]],  # A3
        [[1, 0, 0], [1, 1, 0], [0, 1, 1]],  # A4
        [[1, 0, 0], [1, 1, 0], [1, 1, 1]],  # A5
        [[1, 1, 0], [0, 1, 1], [1, 0, 1]],  # A6
        [[1, 1, 0], [0, 1, 1], [1, 1, 1]],  # A7
    ]
    canons = set()
    for idx, M in enumerate(reps, 1):
        assert_basic(M)
        audit = full_invariant_audit(M, dual_check=True)
        assert audit["R_real"] == 3, f"A{idx} real rank {audit['R_real']} != 3"
        assert audit["R_bin"] == 3, f"A{idx} R_bin {audit['R_bin']} != 3"
        if idx < 7:
            assert audit["R_bool"] == 3 and audit["i"] == 3, f"A{idx}: {audit}"
        else:
            assert audit["R_bool"] == 2 and audit["i"] == 2, f"A7: {audit}"
        canons.add(canonical_form(M, allow_transpose=True))
    assert len(canons) == 7, f"Expected 7 distinct canonical forms, got {len(canons)}"
    print("[PASS] Rank-3 calibration (A1..A7, including exceptional A7: R_bin=3, R_bool=i=2)")


def test_paper_rank4_size6_examples():
    """Calibrate against the 4 non-2-sum 6x6 rank-4 representatives (Figure 3, realrank.tex lines 1027-1060)."""
    A1 = [
        [1, 1, 0, 0, 1, 0],
        [0, 1, 1, 0, 1, 1],
        [0, 0, 1, 1, 0, 1],
        [1, 1, 0, 1, 0, 1],
        [0, 0, 1, 0, 1, 0],
        [1, 0, 1, 1, 1, 0],
    ]
    A2 = [
        [1, 1, 1, 0, 0, 1],
        [0, 1, 0, 1, 0, 1],
        [0, 0, 1, 0, 0, 1],
        [0, 0, 0, 1, 1, 0],
        [1, 0, 1, 0, 1, 0],
        [1, 1, 0, 1, 1, 0],
    ]
    A3 = [
        [1, 1, 1, 0, 0, 0],
        [0, 1, 1, 1, 0, 0],
        [0, 0, 1, 1, 1, 0],
        [0, 0, 0, 1, 1, 1],
        [1, 0, 0, 0, 1, 1],
        [0, 1, 0, 1, 0, 1],
    ]
    C6 = circulant_C2k(3)

    expected = [
        ("A1", A1, 4, 5, 5, 5),
        ("A2", A2, 4, 5, 5, 5),
        ("A3", A3, 4, 5, 6, 6),
        ("C6", C6, 4, 6, 6, 6),
    ]
    canons = set()
    for name, M, exp_real, exp_i, exp_bool, exp_bin in expected:
        assert_basic(M)
        assert not has_2sum(M), f"{name} unexpectedly has 2-sum!"
        audit = full_invariant_audit(M, dual_check=True)
        assert audit["R_real"] == exp_real, f"{name} R_real={audit['R_real']}"
        assert audit["i"] == exp_i, f"{name} i={audit['i']}"
        assert audit["R_bool"] == exp_bool, f"{name} R_bool={audit['R_bool']}"
        assert audit["R_bin"] == exp_bin, f"{name} R_bin={audit['R_bin']}"
        canons.add(canonical_form(M, allow_transpose=True))
    assert len(canons) == 4
    print("[PASS] Rank-4 6x6 non-2-sum calibration (A1, A2, A3, C6 all exact + dual-solver verified)")


def test_paper_circulants_and_8x7_and_fig1():
    """Calibrate C_4, C_6, C_8, C_10, Lemma real478 8x7s, Figure 1 11x11, and D_n."""
    for k in (2, 3, 4, 5):
        C = circulant_C2k(k)
        assert_basic(C)
        assert not has_2sum(C)
        # Dual check with pure B&B up to C_8 (32 ones); C_10 has 50 ones (still dual SAT + SetCover + RowBT)
        audit = full_invariant_audit(C, dual_check=True)
        assert audit["R_real"] == k + 1
        assert audit["i"] == 2 * k
        assert audit["R_bool"] == 2 * k
        assert audit["R_bin"] == 2 * k
        # Also verify enumerate_all_isolation_sets finds size 2k sets on C_4, C_6, C_8
        if k <= 4:
            iso_sets = enumerate_all_isolation_sets(C, 2 * k)
            assert len(iso_sets) >= 1

    # Two 8x7 rank-4 matrices from Lemma real478 (lines 1195-1220)
    M87_1 = [
        [0, 1, 1, 1, 0, 0, 1],
        [1, 0, 1, 1, 0, 1, 0],
        [1, 1, 0, 1, 1, 0, 0],
        [1, 1, 1, 1, 0, 0, 0],
        [0, 0, 1, 1, 0, 1, 1],
        [0, 1, 0, 1, 1, 0, 1],
        [1, 0, 0, 1, 1, 1, 0],
        [0, 0, 0, 1, 1, 1, 1],
    ]
    M87_2 = [
        [0, 1, 1, 1, 0, 1, 0],
        [1, 0, 1, 1, 1, 0, 0],
        [1, 1, 0, 1, 0, 0, 1],
        [1, 1, 1, 1, 1, 0, 1],
        [0, 1, 1, 0, 1, 0, 1],
        [1, 0, 0, 1, 0, 0, 0],
        [0, 0, 1, 0, 1, 0, 0],
        [0, 1, 0, 0, 0, 0, 1],
    ]
    for idx, M in enumerate([M87_1, M87_2], 1):
        assert_basic(M)
        assert has_2sum(M), f"M87_{idx} should have 2-sum"
        audit = full_invariant_audit(M, dual_check=True)
        assert audit["R_real"] == 4
        assert audit["R_bin"] <= 6

    # Figure 1: 11x11 matrix of real rank 6, R_bin=R_bool=i=10 (lines 578-592)
    Fig1 = [
        [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0],
        [0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0],
        [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1],
        [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0],
        [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1],
        [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1],
        [1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1],
        [1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0],
        [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1],
        [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ]
    assert_basic(Fig1)
    assert has_2sum(Fig1)
    audit_f1 = full_invariant_audit(Fig1, dual_check=True)
    assert audit_f1["R_real"] == 6
    assert audit_f1["i"] == 10
    assert audit_f1["R_bool"] == 10
    assert audit_f1["R_bin"] == 10

    # Derangement/complement-identity matrix D_n (realrank.tex line 218):
    # i(D_n)=3, R_real=R_bin=n, R_bool(D_n) = min{k: C(k, floor(k/2)) >= n}
    expected_rbool = {3: 3, 4: 4, 5: 4, 6: 4}
    for n, exp_b in expected_rbool.items():
        Dn = [[0 if i == j else 1 for j in range(n)] for i in range(n)]
        audit_d = full_invariant_audit(Dn, dual_check=True)
        assert audit_d["R_real"] == n
        assert audit_d["i"] == 3
        assert audit_d["R_bool"] == exp_b
        assert audit_d["R_bin"] == n

    print("[PASS] C_4..C_10, Lemma real478 8x7s, Fig 1 11x11, and Sperner D_3..D_6 all exact + dual verified")


def test_negative_mutation_tamper():
    """Negative mutation/tamper tests: EVERY check must actively FAIL on corrupted inputs/certificates."""
    # 1. Input validation tamper tests
    assert_raises(VerificationError, validate_binary_matrix, [])
    assert_raises(VerificationError, validate_binary_matrix, [[]])
    assert_raises(VerificationError, validate_binary_matrix, [[1, 0], [1]])  # ragged
    assert_raises(VerificationError, validate_binary_matrix, [[1.0, 0], [0, 1]])  # float
    assert_raises(VerificationError, validate_binary_matrix, [[True, 0], [0, 1]])  # bool
    assert_raises(VerificationError, validate_binary_matrix, [[2, 0], [0, 1]])  # value 2
    assert_raises(VerificationError, validate_binary_matrix, [[-1, 0], [0, 1]])  # value -1

    # 2. Basicness tamper tests
    assert_raises(VerificationError, assert_basic, [[0, 0], [1, 1]])  # zero row
    assert_raises(VerificationError, assert_basic, [[1, 0], [1, 0]])  # zero col
    assert_raises(VerificationError, assert_basic, [[1, 0], [1, 0], [0, 1]])  # dup row
    assert_raises(VerificationError, assert_basic, [[1, 1, 0], [0, 0, 1]])  # dup col

    # 3. Binary decomposition tamper tests on A7
    A7 = [[1, 1, 0], [0, 1, 1], [1, 1, 1]]
    # Valid Boolean rank-2 decomposition of A7 (overlaps on (2,1) -> integer sum is 2!)
    U_bool = [[1, 0], [0, 1], [1, 1]]
    V_bool = [[1, 1, 0], [0, 1, 1]]
    assert verify_boolean_decomposition(A7, U_bool, V_bool) == 2
    # Must FAIL as binary decomposition because (2,1) gets integer sum 2!
    assert_raises(VerificationError, verify_binary_decomposition, A7, U_bool, V_bool)

    # Valid binary rank-3 decomposition of A7
    k_bin, U_bin, V_bin = solve_binary_rank_sat(A7)
    assert k_bin == 3
    assert verify_binary_decomposition(A7, U_bin, V_bin) == 3
    # Tamper: flip a single bit in U_bin -> must FAIL
    U_tamper = [list(row) for row in U_bin]
    U_tamper[0][0] ^= 1
    assert_raises(VerificationError, verify_binary_decomposition, A7, U_tamper, V_bin)
    # Tamper: non-binary entry in U -> must FAIL
    U_badval = [list(row) for row in U_bin]
    U_badval[0][0] = 2
    assert_raises(VerificationError, verify_binary_decomposition, A7, U_badval, V_bin)
    # Tamper: drop a column of U and row of V (incomplete cover) -> must FAIL
    assert_raises(
        VerificationError,
        verify_binary_decomposition,
        A7,
        [row[:2] for row in U_bin],
        V_bin[:2],
    )

    # 4. Boolean decomposition tamper tests
    # Tamper: flip a 0-covering entry in V_bool so a 0 in A7 gets covered -> must FAIL
    V_tamper = [list(row) for row in V_bool]
    V_tamper[0][2] = 1  # now covers A7[0][2]=0!
    assert_raises(VerificationError, verify_boolean_decomposition, A7, U_bool, V_tamper)
    # Tamper: drop one rectangle -> uncovers 1s -> must FAIL
    assert_raises(
        VerificationError,
        verify_boolean_decomposition,
        A7,
        [[r[0]] for r in U_bool],
        [V_bool[0]],
    )

    # 5. Isolation set tamper tests
    # Valid size-2 isolation set in A7: (0,0) and (1,2) (A7[0][2]=0, A7[1][0]=0)
    assert verify_isolation_set(A7, [(0, 0), (1, 2)]) == 2
    # Tamper: add (2, 1) -> forms all-one 2x2 with (0,0) since A7[0][1]=1 and A7[2][0]=1 -> must FAIL!
    assert_raises(VerificationError, verify_isolation_set, A7, [(0, 0), (1, 2), (2, 1)])
    # Tamper: include a 0-entry (0, 2) -> must FAIL!
    assert_raises(VerificationError, verify_isolation_set, A7, [(0, 2)])
    # Tamper: duplicate row -> must FAIL!
    assert_raises(VerificationError, verify_isolation_set, A7, [(0, 0), (0, 1)])
    # Tamper: duplicate col -> must FAIL!
    assert_raises(VerificationError, verify_isolation_set, A7, [(0, 1), (1, 1)])
    # Tamper: out of bounds -> must FAIL!
    assert_raises(VerificationError, verify_isolation_set, A7, [(0, 3)])
    # Verify asymmetric 2x2 (one off-diag is 1, the other is 0) IS valid (A5 diagonal):
    A5 = [[1, 0, 0], [1, 1, 0], [1, 1, 1]]
    assert verify_isolation_set(A5, [(0, 0), (1, 1), (2, 2)]) == 3

    # 6. Canonicalization & isomorphism invariance + tamper tests
    rng = random.Random(20261206)
    C6 = circulant_C2k(3)
    C6_canon = canonical_form(C6, allow_transpose=True)
    for trial in range(10):
        rp = list(range(6))
        cp = list(range(6))
        rng.shuffle(rp)
        rng.shuffle(cp)
        tr = bool(trial % 2)
        M_perm = apply_permutation(C6, rp, cp, do_transpose=tr)
        assert canonical_form(M_perm, allow_transpose=True) == C6_canon
        w = find_isomorphism(C6, M_perm, allow_transpose=True)
        assert w is not None
        verify_isomorphism(C6, M_perm, w)
        # Tamper witness: swap two entries of row_perm -> must FAIL!
        bad_rp = list(w[1])
        bad_rp[0], bad_rp[1] = bad_rp[1], bad_rp[0]
        assert_raises(VerificationError, verify_isomorphism, C6, M_perm, (w[0], tuple(bad_rp), w[2]))

    # Mutate 1 entry in C6 -> must NOT be isomorphic to C6
    C6_mut = [list(r) for r in C6]
    C6_mut[0][5] = 1
    assert find_isomorphism(C6, C6_mut, allow_transpose=True) is None

    print("[PASS] All negative mutation/tamper tests raised VerificationError as required!")


if __name__ == "__main__":
    test_zero_float_policy()
    test_paper_rank3_examples()
    test_paper_rank4_size6_examples()
    test_paper_circulants_and_8x7_and_fig1()
    test_negative_mutation_tamper()
    print("\nALL CALIBRATION AND TAMPER TESTS PASSED.")
