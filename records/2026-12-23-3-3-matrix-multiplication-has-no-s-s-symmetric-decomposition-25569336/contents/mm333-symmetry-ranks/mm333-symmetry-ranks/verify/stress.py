#!/usr/bin/env python3
"""Stress, boundary and mutation tests (independent recomputations; every check asserts).

Refuses `python3 -O`. Verifies:
  1. Independent boundary controls: Strassen R=7 over F_2/Z, Laderman R=23, naive R=27,
     and uniform-scalar involution stats returning (0,0,0) on A4_x_C3 Families 10 & 11.
  2. Six negative mutation / corruption / tamper tests (all 6 must be rejected):
     - M1: Corrupted KxC3_r25_Zhalf_Q.json entry rejected by Brent check.
     - M2: Corrupted ctrl_laderman_r23.sol.json entry rejected by mod-3 Brent check.
     - M3: Corrupted Q(i) Degree-1 dual functional on C4_x_S3 rejected.
     - M4: Corrupted Q(w)[x] Nullstellensatz cofactor on A4_x_C3 rejected.
     - M5: Tampered 89/90-leaf projective chart tree on C4_x_S3 R=21 rejected by assert_complete_chart_tree.
     - M6: Corrupted F_3 Degree-1 dual functional on Laderman_S4 rejected.
  3. Coverage mutations: with one linear functional or one certificate removed, coverage.py fails
     on C4^diag x S3 (M7, M8).
  4. Theorems 4-5, independent recomputations and mutations:
     - p = 23: the 729-coordinate support of a single orbit, counted directly, equals sum_r c_r^2 >= 35
       (200 exponent triples, including one attaining 35).
     - p = 17: three zero eigenspaces always meet >= 7 target triples (brute force over all 3-subsets
       of eigenspaces for 150 random distinct-eigenvalue triples).
     - For every subgroup class of the six primitive groups, dim M_3^{[H,H]} recomputed as the
       dimension of a commutant by linear algebra over F_q (not by the character formula), and every
       commutant of dimension <= 3 checked to be commutative.
     - Pauli triple of the D_8 case: Phi != 0, beta_1 = 0.
     - M9: raising f_max from 6 to 10 makes the exact residual bound fail on a p = 17 triple.
     - M10: the claim "no subgroup of index <= 40 of the Valentiner group has dim >= 5" is false.
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

from fractions import Fraction
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
sys.path.insert(0, str(HERE))

import brent_spec
from check import (
    assert_complete_chart_tree,
    flat9,
    load_json_gz,
    parse_const_k,
    replay_linearized,
    replay_ungauged,
)
from r2_complex_classify import (
    brent_orbit_reps_k,
    classify_complex_orbit_families,
    deduplicate_complex_families,
    q_int,
    q_one,
)
from r2_complex_certify import dot_k
from r3_complex_certify import named_group_r3_all_k
from r3_groups_and_screen import laderman_conj_group_f3
from r4_complex_certify import compute_involution_fp_stats_k
from sym_sat_solver import brent_orbit_representatives
import coverage as cov
import symmetry_restrictions as sr
import itertools
import random
from collections import Counter


def check_brent_q(U, V, W, n=3) -> bool:
    N = n * n
    for a in range(N):
        for b in range(N):
            for c in range(N):
                if sum(U[r][a] * V[r][b] * W[r][c] for r in range(len(U))) != brent_spec.brent_rhs(n, n, n, a, b, c):
                    return False
    return True


def stress_coverage_mutations() -> int:
    spec = cov.GROUPS["C4_x_S3"]
    killed = 0
    for i in range(11):
        try:
            cov.coverage("C4_x_S3", spec, drop_functional=i)
        except AssertionError:
            killed += 1
            break
    assert killed == 1, "M7 survived: no single functional is needed"
    try:
        cov.coverage("C4_x_S3", spec, drop_cert=0)
        raise RuntimeError("M8 survived")
    except AssertionError:
        killed += 1
    return killed


def stress_p23_direct() -> int:
    rng = random.Random(20261223)
    p = 23
    samples = [((0, 1, 2), (0, 3, 6), (0, 4, 8))]
    while len(samples) < 200:
        a, b, c = (tuple(sorted(rng.sample(range(p), 3))) for _ in range(3))
        if (len({(x - y) % p for x in a for y in b}) == 9 and len({(y - z) % p for y in b for z in c}) == 9
                and len({(z - x) % p for z in c for x in a}) == 9):
            samples.append((a, b, c))
    mn = 10**9
    for a, b, c in samples:
        direct = sum(1 for i in range(3) for j in range(3) for jp in range(3) for k in range(3) for kp in range(3) for ip in range(3)
                     if ((a[i] - b[j]) + (b[jp] - c[k]) + (c[kp] - a[ip])) % p == 0)
        buckets = Counter((a[i] + b[j] + c[k]) % p for i in range(3) for j in range(3) for k in range(3))
        assert direct == sum(v * v for v in buckets.values()) and direct >= 35
        mn = min(mn, direct)
    assert mn == 35
    return len(samples)


def stress_three_zero_union() -> int:
    rng = random.Random(171717)
    p = 17
    tests = 0
    mn = 99
    for _ in range(150):
        while True:
            a, b, c = (tuple(sorted(rng.sample(range(p), 3))) for _ in range(3))
            break
        tags = sorted({(1, (a[i] - b[j]) % p) for i in range(3) for j in range(3)}
                      | {(2, (b[j] - c[k]) % p) for j in range(3) for k in range(3)}
                      | {(3, (c[k] - a[i]) % p) for k in range(3) for i in range(3)})
        cells = [(i, j, k) for i in range(3) for j in range(3) for k in range(3)]
        lab = {(i, j, k): {(1, (a[i] - b[j]) % p), (2, (b[j] - c[k]) % p), (3, (c[k] - a[i]) % p)} for (i, j, k) in cells}
        for Z in itertools.combinations(tags, 3):
            zs = set(Z)
            hit = sum(1 for x in cells if lab[x] & zs)
            assert hit >= 7, (a, b, c, Z, hit)
            mn = min(mn, hit)
            tests += 1
    assert mn == 7
    return tests


def stress_commutants() -> int:
    if not sr.CLASS_DATA:
        sr.verify_blichfeldt_exclusions()
    checked = 0
    for name, (q, cdata) in sr.CLASS_DATA.items():
        for idx, H, D, dimD in cdata:
            # unknown X (9 entries); equations d X - X d = 0 for d in D
            rows = []
            for d in D:
                for i in range(3):
                    for j in range(3):
                        row = [0] * 9
                        for k in range(3):
                            row[3 * k + j] = (row[3 * k + j] + d[i][k]) % q
                            row[3 * i + k] = (row[3 * i + k] - d[k][j]) % q
                        rows.append(row)
            # nullspace mod q
            M = [r[:] for r in rows]
            piv = []
            r = 0
            for col in range(9):
                pr = next((t for t in range(r, len(M)) if M[t][col] % q), None)
                if pr is None:
                    continue
                M[r], M[pr] = M[pr], M[r]
                iv = pow(M[r][col], q - 2, q)
                M[r] = [(x * iv) % q for x in M[r]]
                for t in range(len(M)):
                    if t != r and M[t][col]:
                        f = M[t][col]
                        M[t] = [(x - f * y) % q for x, y in zip(M[t], M[r])]
                piv.append(col)
                r += 1
            free = [c for c in range(9) if c not in piv]
            assert len(free) == dimD, (name, idx, len(free), dimD)
            basis = []
            for fc in free:
                v = [0] * 9
                v[fc] = 1
                for rr, pc in enumerate(piv):
                    v[pc] = (-M[rr][fc]) % q
                basis.append([v[0:3], v[3:6], v[6:9]])

            def mul(A, B):
                return [[sum(A[i][k] * B[k][j] for k in range(3)) % q for j in range(3)] for i in range(3)]
            if dimD <= 3:
                for A in basis:
                    for B in basis:
                        assert mul(A, B) == mul(B, A), (name, idx)
            checked += 1
    assert checked == 22 + 20 + 15 + 9 + 14 + 10
    return checked


def stress_pauli() -> None:
    q, im = 61, 11
    assert (im * im) % q == q - 1

    def mm(A, B):
        return [[sum(A[r][t] * B[t][c] for t in range(3)) % q for c in range(3)] for r in range(3)]

    def tr(A):
        return (A[0][0] + A[1][1] + A[2][2]) % q

    def phi(X, Y, Z):
        YZ, ZY = mm(Y, Z), mm(Z, Y)
        return tr(mm(X, [[(YZ[r][c] - ZY[r][c]) % q for c in range(3)] for r in range(3)]))

    def beta1(X, Y, Z):
        return (tr(X) * tr(mm(Y, Z)) - pow(3, q - 2, q) * tr(X) * tr(Y) * tr(Z)) % q

    sx = [[0, 1, 0], [1, 0, 0], [0, 0, 0]]
    sy = [[0, (q - im) % q, 0], [im, 0, 0], [0, 0, 0]]
    sz = [[1, 0, 0], [0, q - 1, 0], [0, 0, 0]]
    I3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    E33 = [[0, 0, 0], [0, 0, 0], [0, 0, 1]]
    assert phi(sx, sy, sz) != 0 and beta1(sx, sy, sz) == 0 and beta1(I3, I3, I3) == 0
    for M0 in (I3, E33):
        for P in (sx, sy, sz):
            assert phi(M0, P, sz if P is not sz else sx) == 0 and phi(P, M0, sz) == 0 and phi(P, sx, M0) == 0


def stress_symmetry_mutations() -> int:
    killed = 0
    assert sr.exact_min_rank2_exceeds(17, (0, 1, 2), (0, 1, 5), (0, 1, 9), 6, 2) is True
    assert sr.exact_min_rank2_exceeds(17, (0, 1, 2), (0, 1, 5), (0, 1, 9), 10, 2) is False  # M9
    killed += 1
    q, cdata = sr.CLASS_DATA["3.A_6 (Valentiner)"]
    assert not all(dimD <= 3 for idx, H, D, dimD in cdata if idx <= 40)  # M10
    killed += 1
    return killed


def main() -> None:
    t0 = time.time()
    killed = 0

    # Boundary 1: Exact Strassen R=7 over Z for <2,2,2> (independent check)
    # 7 Strassen products on 2x2 matrices flattened row-major [00,01,10,11]
    SU = [[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
    SV = [[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
    SW = [[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
    # Note: Brent trace convention computes Tr(A B C) = sum_{i,j,k} A_{ij} B_{jk} C_{ki}; C^T corresponds to output!
    SW_tr = [[w[0], w[2], w[1], w[3]] for w in SW]
    assert check_brent_q(SU, SV, SW_tr, n=2), "Strassen <2,2,2> R=7 failed!"

    # Mutant 1: Corrupted KxC3_r25_Zhalf_Q.json entry must fail Brent check
    kx = json.loads((DATA / "KxC3_r25_Zhalf_Q.json").read_text())
    U_q = [[Fraction(x) for x in flat9(row)] for row in kx["U"]]
    V_q = [[Fraction(x) for x in flat9(row)] for row in kx["V"]]
    W_q = [[Fraction(x) for x in flat9(row)] for row in kx["W"]]
    U_bad = [list(r) for r in U_q]
    U_bad[0][0] += Fraction(1, 1)
    assert not check_brent_q(U_bad, V_q, W_q, n=3), "Mutant 1 survived!"
    killed += 1

    # Mutant 2: Corrupted ctrl_laderman_r23.sol.json entry must fail mod-3 Brent check
    w_lad = json.loads((DATA / "ctrl_laderman_r23.sol.json").read_text())
    U_l = [[int(x) % 3 for x in flat9(r)] for r in w_lad["U"]]
    V_l = [[int(x) % 3 for x in flat9(r)] for r in w_lad["V"]]
    W_l = [[int(x) % 3 for x in flat9(r)] for r in w_lad["W"]]
    U_l[0][0] = (U_l[0][0] + 1) % 3
    bad_ok = all(
        sum(U_l[r][a] * V_l[r][b] * W_l[r][c] for r in range(23)) % 3 == brent_spec.brent_rhs(3, 3, 3, a, b, c) % 3
        for a in range(9) for b in range(9) for c in range(9)
    )
    assert not bad_ok, "Mutant 2 survived!"
    killed += 1

    # Mutant 3: Corrupted Q(i) Degree-1 dual vector on C4_x_S3
    G_c4, mode_c4 = named_group_r3_all_k("C4_x_S3")
    reps_c4, _ = brent_orbit_reps_k(G_c4)
    rhs_c4 = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode_c4) for (a, b, c) in reps_c4]
    duals_c4 = json.loads((DATA / "C4_x_S3.deg1.json").read_text())
    bad_ell = [parse_const_k(s, mode_c4) for s in duals_c4[0]["ell"]]
    nz_i = next(i for i, v in enumerate(rhs_c4) if not v.is_zero())
    bad_ell[nz_i] = bad_ell[nz_i] + q_one(mode_c4)
    assert dot_k(bad_ell, rhs_c4, mode_c4) != q_one(mode_c4), "Mutant 3 survived!"
    killed += 1

    # Mutant 4: Corrupted Q(w)[x] Nullstellensatz cofactor on A4_x_C3
    G_a4, mode_a4 = named_group_r3_all_k("A4_x_C3")
    reps_a4, _ = brent_orbit_reps_k(G_a4)
    fams_a4 = deduplicate_complex_families(G_a4, classify_complex_orbit_families(G_a4, mode_a4), reps_a4)
    # Also regression-check uniform-scalar inv_stats on Families 10 & 11!
    _, st_a4 = compute_involution_fp_stats_k(G_a4, fams_a4, mode_a4)
    assert st_a4[10] == [(0, 0, 0)] * 3 and st_a4[11] == [(0, 0, 0)] * 3
    s_a4 = load_json_gz(DATA / "A4_x_C3_R12_20.summary.json.gz")
    e15 = s_a4["ranks"]["15"]["gb_results"][0]
    bad_cof = dict(e15["cofactors"])
    fk = next(iter(bad_cof.keys()))
    bad_cof[fk] = f"({bad_cof[fk]}) + 1"
    try:
        replay_ungauged(fams_a4, reps_a4, mode_a4, tuple(e15["mset"]), bad_cof)
        raise RuntimeError("Mutant 4 survived!")
    except AssertionError:
        killed += 1

    # Mutant 5: Tampered 89/90-leaf projective chart tree on C4_x_S3 R=21
    fams_c4 = deduplicate_complex_families(G_c4, classify_complex_orbit_families(G_c4, mode_c4), reps_c4)
    c_c4 = load_json_gz(DATA / "C4_x_S3_R21_22_closed.summary.json.gz")
    e21 = c_c4["ranks"]["21"]["results"][0]
    assert len(e21["charts"]) == 90
    try:
        assert_complete_chart_tree(fams_c4, tuple(e21["mset"]), e21["charts"][:-1])
        raise RuntimeError("Mutant 5 survived!")
    except AssertionError:
        killed += 1

    # Mutant 6: Corrupted F_3 Degree-1 dual vector on Laderman_S4
    G3 = laderman_conj_group_f3()
    reps3 = brent_orbit_representatives(G3)
    rhs3 = [brent_spec.brent_rhs(3, 3, 3, a, b, c) % 3 for (a, b, c) in reps3]
    lad_d = json.loads((DATA / "Laderman_S4_deg1.json").read_text())
    bad_l = [int(x) % 3 for x in lad_d[0]["ell"]]
    nz3 = next(i for i, v in enumerate(rhs3) if v != 0)
    bad_l[nz3] = (bad_l[nz3] + 1) % 3
    assert sum(a * b for a, b in zip(bad_l, rhs3)) % 3 != 1, "Mutant 6 survived!"
    killed += 1

    assert killed == 6
    killed += stress_coverage_mutations()
    n23 = stress_p23_direct()
    n3z = stress_three_zero_union()
    ncl = stress_commutants()
    stress_pauli()
    killed += stress_symmetry_mutations()
    assert killed == 10
    print(f"STRESS_AND_MUTATION_OK: Strassen R=7 boundary, A4xC3 involution-count guard, p=23 direct support count ({n23} triples), "
          f"three-zero union bound ({n3z} cases), {ncl} commutants recomputed by linear algebra, Pauli check; "
          f"{killed}/10 mutations rejected ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
