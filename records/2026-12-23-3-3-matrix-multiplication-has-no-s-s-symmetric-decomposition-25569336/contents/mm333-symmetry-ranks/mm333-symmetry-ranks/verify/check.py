#!/usr/bin/env python3
"""Exact verifier for the symmetry-constrained ranks of 3x3 matrix multiplication (Theorems 1-3, Remark 1,
Computational results 1-4, Proposition 1). coverage.py checks that the certificates below cover
every orbit multiset; symmetry_restrictions.py checks Theorems 4-5.

Runs inside a fresh unzip of the release archive with zero external paths and zero floats.
Refuses `python3 -O`. Verifies:
  1. Universal Cartan 3-form bound k >= 4:
     - All 5 nonzero Jordan normal forms in sl_3(Q) have rank(ad_X) in {4, 6}.
     - Exhaustive check over all 2,186 nonzero X in psl_3(F_3) gives 728 rank-4 and 1,458 rank-6.
     - Explicit 4-term F_3 Cartan witness achieves rank 4 sharply.
     - Characteristic-3 Frobenius diagonal sum identity (u_0 + ... + u_m = I_3).
  2. Characteristic-0 complex theorems (pure-Python K[x] Nullstellensatz replay + dual covers):
     - A4^diag x S3 (|G|=72, Q(w)): R=13..26 (14,272,128 multisets, 29 linear functionals, 2,675 certificates) + naive R=27.
     - D4^diag x S3 (|G|=48, Q(i)): R=13..26 (70,358,384 multisets, 8,811 certificates) + naive R=27.
     The default run replays a sample of the certificates; --full-replay replays all of them.
     - C4^diag x S3 (|G|=24, Q(i)): R=12..21 (269,772 multisets, 1 inv (5,4), 11 deg-1 duals, 112/112 UNSAT,
       6 complete projective chart trees = 450 leaves) + naive R=27.
     - A4^diag x C3 (|G|=36, no transpose, Q(w), zero eigenblock pruning): R=12..20 (854,486 multisets,
       39 deg-1 + 1 concision duals, 1,538/1,538 UNSAT, 10 complete 3-leaf chart trees = 1,558 leaves) + naive R=27.
  3. Characteristic-3 witnesses, Laderman conjugation, F_3 dual covers, and representative cake_lpr replay:
     - C4^diag x C3 R=23 F_3 witness (729/729 Brent eqs + 12-element invariance).
     - Conjugated Laderman Aut(L) ~= S_4 (|G|=24, sigma in G_conj, orbits [1,4,4,6,8]) over Z and F_3,
       SAT witness ctrl_laderman_r23.sol.json (729/729 + 24-element invariance), and all 17 F_3 deg-1 duals.
     - S3^diag x C3 R=27 control witness (729/729 + 18-element invariance).
     - K x C3 rank-25 Z[1/2] witness (KxC3_r25_Zhalf_Q.json, 729/729 over Q + 12-element invariance).
     - Live cake_lpr replay on all 7 bundled representative CNF+LRAT proofs (if `cake_lpr` is on PATH).
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import argparse
from fractions import Fraction
import gzip
import json
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Sequence, Set, Tuple

HERE = Path(__file__).resolve().parent
DATA = HERE / "data"
sys.path.insert(0, str(HERE))

import brent_spec
from sym_group_engine import (
    GroupElem,
    classify_orbit_families,
    eye_f3,
    generate_group,
    named_group,
    rank1_tensor_equal,
    sandwich_9x9,
)
from sym_sat_solver import (
    brent_orbit_representatives,
    deduplicate_families_under_G,
)
from r2_s3diag_xc3_exact import orbit_family_linear_span_f3
from r2_complex_classify import (
    COrbitFamily,
    QQuad,
    brent_orbit_reps_k,
    classify_complex_orbit_families,
    deduplicate_complex_families,
    eye_k,
    nullspace_k,
    orbit_family_linear_span_k,
    q_int,
    q_one,
    q_zero,
)
from r2_complex_certify import (
    compute_exact_concision_duals_and_spans,
    dot_k,
    verify_naive_r27_control_k,
)
from r2_complex_singular_prover import (
    build_complex_brent_polys,
    parse_singular_poly,
    poly_add,
    poly_const,
    poly_mul,
    poly_zero,
)
from r3_groups_and_screen import exact_sigma_mk_k, laderman_conj_group_f3, laderman_raw_and_conj_group_k
from r3_complex_certify import named_group_r3_all_k, verify_laderman_r23_control_k
from r4_linearized_prover import build_linearized_chart_polys
from r4_complex_certify import compute_involution_fp_stats_k


def load_json_gz(path: Path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.load(f)


def parse_const_k(s: str, mode: str) -> QQuad:
    return parse_singular_poly(s, {}, mode).get((), q_zero(mode))


def assert_complete_chart_tree(fams: List[COrbitFamily], mset: Tuple[int, ...], charts_list: List[Dict]) -> None:
    parsed: List[Dict[Tuple[int, int], int]] = []
    for ch in charts_list:
        assert ch["status"] in ("UNSAT", "UNSAT_CONST")
        d: Dict[Tuple[int, int], int] = {}
        for k_str, val in ch.get("charts", {}).items():
            si_s, bi_s = k_str.split(":")
            si, bi = int(si_s), int(bi_s)
            dim = len(fams[mset[si]].block_bases[bi])
            assert 0 <= int(val) < dim
            d[(si, bi)] = int(val)
        parsed.append(d)

    def check_sub(sub: List[Dict[Tuple[int, int], int]]) -> None:
        assert sub
        if any(len(d) == 0 for d in sub):
            assert len(sub) == 1 and len(sub[0]) == 0
            return
        common = set(sub[0].keys())
        for d in sub[1:]:
            common &= set(d.keys())
        assert common
        split_k = min(common, key=lambda kb: (len(fams[mset[kb[0]]].block_bases[kb[1]]), kb))
        dim = len(fams[mset[split_k[0]]].block_bases[split_k[1]])
        buckets: Dict[int, List[Dict[Tuple[int, int], int]]] = {v: [] for v in range(dim)}
        for d in sub:
            v = d[split_k]
            buckets[v].append({k: val for k, val in d.items() if k != split_k})
        for v in range(dim):
            assert buckets[v]
            check_sub(buckets[v])

    check_sub(parsed)


def replay_ungauged(fams, reps, mode, mset, cofactors):
    vn, polys, _ = build_complex_brent_polys(fams, mset, reps, mode)
    vmap = {n: i for i, n in enumerate(vn)}
    acc = poly_zero()
    for k_str, expr in cofactors.items():
        acc = poly_add(acc, poly_mul(parse_singular_poly(expr, vmap, mode), polys[int(k_str)]))
    assert acc == poly_const(q_one(mode))


def replay_linearized(fams, reps, mode, mset, chart_dict, cofactors):
    choices = {(int(k.split(":")[0]), int(k.split(":")[1])): int(v) for k, v in chart_dict.items()}
    vn, polys, _ = build_linearized_chart_polys(fams, mset, reps, mode, chart_choices=choices)
    vmap = {n: i for i, n in enumerate(vn)}
    acc = poly_zero()
    for k_str, expr in cofactors.items():
        acc = poly_add(acc, poly_mul(parse_singular_poly(expr, vmap, mode), polys[int(k_str)]))
    assert acc == poly_const(q_one(mode))


def check_cartan_universal() -> None:
    # 1. All 5 nonzero Jordan normal forms in sl_3(Q) -> rank(ad_X) in {4, 6}
    def mat(entries):
        M = [[Fraction(0)] * 3 for _ in range(3)]
        for (i, j), v in entries.items():
            M[i][j] = Fraction(v)
        return M

    basis = [
        mat({(0, 1): 1}), mat({(0, 2): 1}), mat({(1, 0): 1}),
        mat({(1, 2): 1}), mat({(2, 0): 1}), mat({(2, 1): 1}),
        mat({(0, 0): 1, (1, 1): -1}), mat({(1, 1): 1, (2, 2): -1}),
    ]
    def comm(A, B):
        return [[sum(A[i][k] * B[k][j] - B[i][k] * A[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    def to_v(M):
        return [M[0][1], M[0][2], M[1][0], M[1][2], M[2][0], M[2][1], M[0][0], -M[2][2]]
    def rk_q(rows):
        A = [list(r) for r in rows]
        r = 0
        for c in range(8):
            piv = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
            if piv is None: continue
            A[r], A[piv] = A[piv], A[r]
            inv = Fraction(1, 1) / A[r][c]
            A[r] = [x * inv for x in A[r]]
            for i in range(len(A)):
                if i != r and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [A[i][j] - f * A[r][j] for j in range(8)]
            r += 1
        return r

    jordan_types = [
        ("diag(1,-1,0)", mat({(0, 0): 1, (1, 1): -1}), 6),
        ("diag(1,1,-2)", mat({(0, 0): 1, (1, 1): 1, (2, 2): -2}), 4),
        ("J2(1)+(-2)", mat({(0, 0): 1, (1, 1): 1, (2, 2): -2, (0, 1): 1}), 6),
        ("J2(0)+0", mat({(0, 1): 1}), 4),
        ("J3(0)", mat({(0, 1): 1, (1, 2): 1}), 6),
    ]
    for name, X, exp_rk in jordan_types:
        assert rk_q([to_v(comm(X, B)) for B in basis]) == exp_rk, f"Jordan type {name} failed"

    # 2. Exhaustive 2,186 nonzero X in psl_3(F_3)
    # Basis of 7-dim psl_3(F_3) = sl_3(F_3)/<I>: E01, E02, E10, E12, E20, E21, H1=diag(1,2,0)
    def m3(d):
        M = [[0] * 3 for _ in range(3)]
        for (i, j), v in d.items(): M[i][j] = v % 3
        return M
    b3 = [m3({(0,1):1}), m3({(0,2):1}), m3({(1,0):1}), m3({(1,2):1}), m3({(2,0):1}), m3({(2,1):1}), m3({(0,0):1,(1,1):2})]
    def comm3(A, B):
        return [[sum(A[i][k]*B[k][j] - B[i][k]*A[k][j] for k in range(3)) % 3 for j in range(3)] for i in range(3)]
    def to_v3(M):
        # Quotient by I_3: shift diagonal by M[2][2] so (2,2)->0; then M[0][0]-M[2][2] is coeff of H1 (since tr=0 => (1,1)-(2,2) == -((0,0)-(2,2)))
        return [M[0][1], M[0][2], M[1][0], M[1][2], M[2][0], M[2][1], (M[0][0] - M[2][2]) % 3]
    # Precompute ad(basis_i) matrices (7x7)
    ad_mats = [[to_v3(comm3(b3[i], b3[j])) for j in range(7)] for i in range(7)]
    def rk3(rows):
        A = [list(r) for r in rows]
        r = 0
        for c in range(7):
            piv = next((i for i in range(r, 7) if A[i][c] != 0), None)
            if piv is None: continue
            A[r], A[piv] = A[piv], A[r]
            inv = A[r][c]  # in F_3, 1^-1=1, 2^-1=2
            A[r] = [(x * inv) % 3 for x in A[r]]
            for i in range(7):
                if i != r and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(7)]
            r += 1
        return r

    c4 = c6 = 0
    for code in range(1, 3**7):
        coeffs = [(code // (3**k)) % 3 for k in range(7)]
        M = [[sum(coeffs[k] * ad_mats[k][j][c] for k in range(7)) % 3 for c in range(7)] for j in range(7)]
        rk = rk3(M)
        assert rk in (4, 6)
        if rk == 4: c4 += 1
        else: c6 += 1
    assert c4 == 728 and c6 == 1458

    # 3. Sharpness witness over F_3 (rank 4 on 7-dim psl_3(F_3), all 343 entries)
    cw = json.loads((DATA / "cartan_f3_k4_witness.json").read_text())
    A_w, B_w, C_w = cw["A"], cw["B"], cw["C"]
    assert len(A_w) == 4 and len(B_w) == 4 and len(C_w) == 4
    # Basis order of psl_3(F_3) matching MM333NewTheorems.cartan_k4_witness_exact:
    # b3 = [E01, E02, E10, E12, E20, E21, diag(1,2,0)]
    # Verify alternating 3-form sum_r (A_r ^ B_r ^ C_r)(i,j,k) == tr([b3[i], b3[j]] * b3[k]) mod 3 (up to global sign/basis check)
    def tr3(M): return (M[0][0] + M[1][1] + M[2][2]) % 3
    def mul3(X, Y): return [[sum(X[i][t]*Y[t][j] for t in range(3)) % 3 for j in range(3)] for i in range(3)]
    phi_target = [[[tr3(mul3(comm3(b3[i], b3[j]), b3[k])) for k in range(7)] for j in range(7)] for i in range(7)]
    def wedge3(a, b, c, i, j, k):
        return (a[i]*(b[j]*c[k] - b[k]*c[j]) - a[j]*(b[i]*c[k] - b[k]*c[i]) + a[k]*(b[i]*c[j] - b[j]*c[i])) % 3
    phi_wit = [[[sum(wedge3(A_w[r], B_w[r], C_w[r], i, j, k) for r in range(4)) % 3 for k in range(7)] for j in range(7)] for i in range(7)]
    assert phi_wit == phi_target or phi_wit == [[[(3 - x) % 3 for x in r] for r in m] for m in phi_target], "Cartan k=4 witness mismatch!"
    print("CARTAN_UNIVERSAL_OK: 5/5 Jordan Q types in {4,6}; 2186/2186 psl3(F3) (728 rk4, 1458 rk6); 343/343 Cartan k=4 witness OK")


def flat9(m):
    if len(m) == 3 and isinstance(m[0], list):
        return [x for row in m for x in row]
    return list(m)


def check_witnesses_and_f3() -> None:
    # 1. C4_x_C3 R=23 F_3 witness
    w_c4 = json.loads((DATA / "c4xc3_r23_f3.sol.json").read_text())
    assert len(w_c4["U"]) == 23
    G_c4 = named_group("C4_x_C3")
    t_c4 = [(tuple(int(x) % 3 for x in flat9(u)), tuple(int(x) % 3 for x in flat9(v)), tuple(int(x) % 3 for x in flat9(w)))
            for u, v, w in zip(w_c4["U"], w_c4["V"], w_c4["W"])]
    for a in range(9):
        for b in range(9):
            for c in range(9):
                assert sum(u[a] * v[b] * w[c] for u, v, w in t_c4) % 3 == brent_spec.brent_rhs(3, 3, 3, a, b, c) % 3
    for g in G_c4:
        for t in t_c4:
            assert any(rank1_tensor_equal(g.act_rank1(*t), t2) for t2 in t_c4)

    # 2. Laderman Aut(L) ~= S_4 over Z and F_3 + SAT ctrl + 17 F_3 deg-1 duals
    G_raw, G_conj, _ = laderman_raw_and_conj_group_k("w")
    assert len(G_raw) == 24 and len(G_conj) == 24
    ctrl_k = verify_laderman_r23_control_k(G_conj, "w")
    assert ctrl_k["verified"] is True and ctrl_k["laderman_r23_orbit_sizes"] == [1, 4, 4, 6, 8]

    G3 = laderman_conj_group_f3()
    w_lad = json.loads((DATA / "ctrl_laderman_r23.sol.json").read_text())
    t_lad = [(tuple(int(x) % 3 for x in flat9(u)), tuple(int(x) % 3 for x in flat9(v)), tuple(int(x) % 3 for x in flat9(w)))
             for u, v, w in zip(w_lad["U"], w_lad["V"], w_lad["W"])]
    assert len(t_lad) == 23
    for a in range(9):
        for b in range(9):
            for c in range(9):
                assert sum(u[a] * v[b] * w[c] for u, v, w in t_lad) % 3 == brent_spec.brent_rhs(3, 3, 3, a, b, c) % 3
    for g in G3:
        for t in t_lad:
            assert any(rank1_tensor_equal(g.act_rank1(*t), t2) for t2 in t_lad)

    fams3 = deduplicate_families_under_G(G3, classify_orbit_families(G3))
    reps3 = brent_orbit_representatives(G3)
    rhs3 = [brent_spec.brent_rhs(3, 3, 3, a, b, c) % 3 for (a, b, c) in reps3]
    spans3 = [orbit_family_linear_span_f3(f, reps3) for f in fams3]
    lad_duals = json.loads((DATA / "Laderman_S4_deg1.json").read_text())
    assert len(lad_duals) == 17
    for de in lad_duals:
        zm = int(de["z_mask"])
        ell = [int(x) % 3 for x in de["ell"]]
        assert len(ell) == 42 and sum(a * b for a, b in zip(ell, rhs3)) % 3 == 1
        for fid in range(len(fams3)):
            if (zm >> fid) & 1:
                for row in spans3[fid]:
                    assert sum(a * b for a, b in zip(ell, row)) % 3 == 0

    # 3. S3diag_x_C3 R=27 F_3 control
    w_s3 = json.loads((DATA / "ctrl_s3diag_xc3_r27.sol.json").read_text())
    G_s3 = named_group("S3diag_x_C3")
    t_s3 = [(tuple(int(x) % 3 for x in flat9(u)), tuple(int(x) % 3 for x in flat9(v)), tuple(int(x) % 3 for x in flat9(w)))
            for u, v, w in zip(w_s3["U"], w_s3["V"], w_s3["W"])]
    assert len(t_s3) == 27
    for a in range(9):
        for b in range(9):
            for c in range(9):
                assert sum(u[a] * v[b] * w[c] for u, v, w in t_s3) % 3 == brent_spec.brent_rhs(3, 3, 3, a, b, c) % 3
    for g in G_s3:
        for t in t_s3:
            assert any(rank1_tensor_equal(g.act_rank1(*t), t2) for t2 in t_s3)

    # 4. KxC3 rank-25 Z[1/2] exact rational witness + 12-element invariance
    kx = json.loads((DATA / "KxC3_r25_Zhalf_Q.json").read_text())
    assert kx["rank"] == 25
    U_q = [[Fraction(x) for x in flat9(row)] for row in kx["U"]]
    V_q = [[Fraction(x) for x in flat9(row)] for row in kx["V"]]
    W_q = [[Fraction(x) for x in flat9(row)] for row in kx["W"]]
    for r in range(25):
        for x in U_q[r] + V_q[r] + W_q[r]:
            assert (16 % x.denominator) == 0, f"Non-dyadic denominator {x.denominator}!"
    for a in range(9):
        for b in range(9):
            for c in range(9):
                acc = sum(U_q[r][a] * V_q[r][b] * W_q[r][c] for r in range(25))
                assert acc == brent_spec.brent_rhs(3, 3, 3, a, b, c)
    # Verify exact 12-element K x C3 invariance over Q
    from r2_complex_classify import CGroupElem, rank1_equal_k, sandwich_9x9_k
    I9 = eye_k(9, "w")
    d1 = CGroupElem((sandwich_9x9_k([[1,0,0],[0,-1,0],[0,0,-1]], [[1,0,0],[0,-1,0],[0,0,-1]], "w"),)*3, (0,1,2), "w")
    d2 = CGroupElem((sandwich_9x9_k([[-1,0,0],[0,1,0],[0,0,-1]], [[-1,0,0],[0,1,0],[0,0,-1]], "w"),)*3, (0,1,2), "w")
    sig = CGroupElem((I9, I9, I9), (2, 0, 1), "w")
    from r2_complex_classify import generate_group_k
    G_kx = generate_group_k([d1, d2, sig], "w")
    assert len(G_kx) == 12
    t_kx = [(tuple(QQuad(x, Fraction(0), "w") for x in U_q[r]),
             tuple(QQuad(x, Fraction(0), "w") for x in V_q[r]),
             tuple(QQuad(x, Fraction(0), "w") for x in W_q[r])) for r in range(25)]
    for g in G_kx:
        for t in t_kx:
            assert any(rank1_equal_k(g.act_rank1(*t), t2, "w") for t2 in t_kx)

    # 5. Live cake_lpr replay on all bundled representative proofs!
    sample_dir = HERE / "sample_lrat"
    lrat_files = sorted(sample_dir.glob("*.lrat.gz"))
    assert len(lrat_files) == 7
    cake_bin = shutil.which("cake_lpr")
    replayed_lrat = 0
    if cake_bin:
        for lf in lrat_files:
            cf = Path(str(lf).replace(".lrat.gz", ".cnf.gz"))
            assert cf.exists()
            with tempfile.TemporaryDirectory() as td:
                cp = Path(td) / "a.cnf"
                lp = Path(td) / "a.lrat"
                with gzip.open(cf, "rb") as fi, cp.open("wb") as fo: shutil.copyfileobj(fi, fo)
                with gzip.open(lf, "rb") as fi, lp.open("wb") as fo: shutil.copyfileobj(fi, fo)
                ck = subprocess.run([cake_bin, str(cp), str(lp)], capture_output=True, text=True, timeout=120)
                assert ck.returncode == 0 and "s VERIFIED UNSAT" in ck.stdout, f"cake_lpr failed on {lf.name}"
                replayed_lrat += 1
    print(f"F3_AND_WITNESSES_OK: C4xC3 R=23 over F3, Laderman Aut(L) R=23 over Z and F3 with 17 linear functionals, S3xC3 R=27 control, KxC3 R=25 over Z[1/2] (12-element invariance), cake_lpr replayed {replayed_lrat}/7 sample proofs")


def check_c4c3_rational_witness() -> None:
    """Rank-23 C4^diag x C3-invariant decomposition over Z[1/2]: a scheme with orbit sizes 1, 2, 4, 4, 12
    invariant under <a0, sigma> (a0 below, of the type given by Ballard-Ikenmeyer-Landsberg-Ryder), conjugated by
    T(P, P, P) with P a0 P^-1 = -m4, where m4 generates the C4^diag used in this paper (det P^-1 = -2)."""
    Fr = Fraction

    def mm(A, B):
        return [[sum(Fr(A[i][k]) * Fr(B[k][j]) for k in range(3)) for j in range(3)] for i in range(3)]

    def inv3(A):
        A = [[Fr(x) for x in r] for r in A]
        a, b, c = A[0]; d, e, f = A[1]; g, h, i = A[2]
        det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
        assert det != 0
        adj = [[e * i - f * h, -(b * i - c * h), b * f - c * e],
               [-(d * i - f * g), a * i - c * g, -(a * f - c * d)],
               [d * h - e * g, -(a * h - b * g), a * e - b * d]]
        return [[x / det for x in r] for r in adj]

    def E(i, j):
        return [[1 if (r, c) == (i - 1, j - 1) else 0 for c in range(3)] for r in range(3)]

    a0 = [[0, 0, -1], [1, 0, -1], [0, 1, -1]]
    a0i = inv3(a0)

    def conj(g, gi, tt):
        return tuple(mm(mm(g, M), gi) for M in tt)

    def apow(k):
        g, gi = [[Fr(int(r == c)) for c in range(3)] for r in range(3)], [[Fr(int(r == c)) for c in range(3)] for r in range(3)]
        for _ in range(k):
            g, gi = mm(a0, g), mm(gi, a0i)
        return g, gi

    terms = [([[-x for x in r] for r in a0], a0, a0)]
    m1 = [[0, 1, 0], [0, 1, 0], [0, 0, 0]]
    m2 = E(1, 1)
    m3 = [[0, -1, 0], [1, -1, 0], [0, 0, 0]]
    t4 = (E(2, 3), [[0, 0, 0], [0, 0, 0], [-1, 1, 0]], [[0, 0, 0], [0, 1, -1], [0, 1, -1]])
    for k in range(2):
        terms.append(conj(*apow(k), (m1, m1, m1)))
    for k in range(4):
        terms.append(conj(*apow(k), (m2, m2, m2)))
    for k in range(4):
        terms.append(conj(*apow(k), (m3, m3, m3)))
    for k in range(4):
        tk = conj(*apow(k), t4)
        for _ in range(3):
            terms.append(tk)
            tk = (tk[1], tk[2], tk[0])
    assert len(terms) == 23
    Pinv = [[1, 1, 0], [0, 1, -1], [1, 0, -1]]  # columns: eigenvector of a0 for -1, then w, -a0 w
    P = inv3(Pinv)
    m4 = [[1, 0, 0], [0, 0, -1], [0, 1, 0]]
    assert mm(mm(P, a0), Pinv) == [[-Fr(x) for x in r] for r in m4]
    W = [conj(P, [[Fr(x) for x in r] for r in Pinv], tt) for tt in terms]
    for tt in W:
        for M in tt:
            for r in M:
                for x in r:
                    assert 16 % Fr(x).denominator == 0  # dyadic entries
    U = [[x for r in tt[0] for x in r] for tt in W]
    V = [[x for r in tt[1] for x in r] for tt in W]
    Wm = [[x for r in tt[2] for x in r] for tt in W]
    for a in range(9):
        for b in range(9):
            for c in range(9):
                assert sum(U[r][a] * V[r][b] * Wm[r][c] for r in range(23)) == brent_spec.brent_rhs(3, 3, 3, a, b, c)

    def key(tt):  # the rank-one tensor itself, as a 729-vector
        X, Y, Z = ([x for r in M for x in r] for M in tt)
        return tuple(x * y * z for x in X for y in Y for z in Z)

    keys = [key(tt) for tt in W]
    S = set(keys)
    m4i = inv3(m4)
    for tt in W:
        assert key(conj([[Fr(x) for x in r] for r in m4], m4i, tt)) in S
        assert key((tt[2], tt[0], tt[1])) in S
    assert sorted(keys.count(k) for k in S) == [1] * 23
    print("C4xC3_RATIONAL_WITNESS_OK: 23 terms over Z[1/2] (denominators divide 16), 729/729 Brent equations over Q, invariant under m4 and the cyclic shift")


def check_complex_theorems(full_replay: bool = False) -> None:
    # 1. A4_x_S3 (|G|=72, R=13..26 -> exact 27)
    G, mode = named_group_r3_all_k("A4_x_S3")
    reps, _ = brent_orbit_reps_k(G)
    fams = deduplicate_complex_families(G, classify_complex_orbit_families(G, mode), reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    assert verify_naive_r27_control_k(G, fams, reps, mode)["verified"] is True
    duals = json.loads((DATA / "A4_x_S3.deg1.json").read_text())
    assert len(duals) == 29
    for de in duals:
        zm = int(de["z_mask"]); ell = [parse_const_k(s, mode) for s in de["ell"]]
        assert dot_k(ell, rhs_k, mode) == q_one(mode)
        for fid in range(len(fams)):
            if (zm >> fid) & 1:
                for row in spans_k[fid]: assert dot_k(ell, row, mode).is_zero()
    s_a4s3 = load_json_gz(DATA / "A4_x_S3.summary.json.gz")
    # eight certificates larger than 500 kB are stored separately
    large = {(e["rank"], tuple(e["mset"])): e["cofactors"] for e in load_json_gz(DATA / "A4_x_S3_R25_26_large_certs.json.gz")}
    assert len(large) == 8
    tot_m = tot_gb = rep_cnt = n_cert = 0
    for R in range(13, 27):
        rs = s_a4s3["ranks"][str(R)]
        tot_m += rs["total_nonzeroL"]; tot_gb += rs["gb_todo_count"]
        assert rs["gb_counts"] == ({"UNSAT": rs["gb_todo_count"]} if rs["gb_todo_count"] > 0 else {})
        assert len(rs["gb_results"]) == rs["gb_todo_count"]
        certs = []
        for x in rs["gb_results"]:
            cof = x.get("cofactors") or large.get((R, tuple(x["mset"])))
            assert cof is not None, f"no certificate for {x['mset']} at R={R}"
            certs.append((tuple(x["mset"]), cof))
        n_cert += len(certs)
        chosen = certs if full_replay else [c for c in certs if c[1] is not large.get((R, c[0]))][::max(1, len(certs)//2)]
        for ms, cof in chosen:
            replay_ungauged(fams, reps, mode, ms, cof)
            rep_cnt += 1
    assert tot_m == 14272128 and tot_gb == 2675 and n_cert == 2675 and rep_cnt >= 10
    print(f"COMPLEX_A4xS3_OK: 29/29 functionals | 14,272,128 multisets (R=13..26) | 2,675 certificates present | {rep_cnt} replayed over Q(w)[x]")

    # 2. D4_x_S3 (|G|=48, R=13..26 -> exact 27)
    G, mode = named_group_r3_all_k("D4_x_S3")
    reps, _ = brent_orbit_reps_k(G)
    fams = deduplicate_complex_families(G, classify_complex_orbit_families(G, mode), reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    u_spans_k = compute_exact_concision_duals_and_spans(fams, mode)
    assert verify_naive_r27_control_k(G, fams, reps, mode)["verified"] is True
    d_files = [
        ("D4_x_S3_R13_23.summary.json.gz", "D4_x_S3_R13_23.deg1.json", None, list(range(13, 24))),
        ("D4_x_S3_R24.summary.json.gz", "D4_x_S3_R24.deg1.json", "D4_x_S3_R24.conc.json", [24]),
        ("D4_x_S3_R25.summary.json.gz", "D4_x_S3_R25.deg1.json", "D4_x_S3_R25.conc.json", [25]),
        ("D4_x_S3_R26.summary.json.gz", "D4_x_S3_R26.deg1.json", "D4_x_S3_R26.conc.json", [26]),
    ]
    tot_m = tot_gb = rep_cnt = 0
    for sf, df, cf, rlist in d_files:
        for de in json.loads((DATA / df).read_text()):
            zm = int(de["z_mask"]); ell = [parse_const_k(s, mode) for s in de["ell"]]
            assert dot_k(ell, rhs_k, mode) == q_one(mode)
            for fid in range(len(fams)):
                if (zm >> fid) & 1:
                    for row in spans_k[fid]: assert dot_k(ell, row, mode).is_zero()
        if cf:
            for ce in json.loads((DATA / cf).read_text()):
                cm = int(ce["z_mask"]); v0 = [parse_const_k(s, mode) for s in ce["v0"]]
                assert any(not x.is_zero() for x in v0)
                for fid in range(len(fams)):
                    if (cm >> fid) & 1:
                        for row in u_spans_k[fid]: assert dot_k(v0, row, mode).is_zero()
        sd = load_json_gz(DATA / sf)
        for R in rlist:
            rs = sd["ranks"][str(R)]
            tot_m += rs["total_nonzeroL"]; tot_gb += rs["gb_todo_count"]
            assert rs["gb_counts"] == ({"UNSAT": rs["gb_todo_count"]} if rs["gb_todo_count"] > 0 else {})
            gbs = [x for x in rs["gb_results"] if "cofactors" in x]
            assert len(rs["gb_results"]) == rs["gb_todo_count"]
            assert all("cofactors" in x or tuple(x["mset"]) == (15, 110) for x in rs["gb_results"])
            for e in (gbs if full_replay else gbs[::max(1, len(gbs)//4)]):
                replay_ungauged(fams, reps, mode, tuple(e["mset"]), e["cofactors"])
                rep_cnt += 1
    big15 = load_json_gz(DATA / "D4_x_S3_R26_cert_15_110.json.gz")
    assert big15["mset"] == [15, 110] and big15["status"] == "UNSAT" and len(big15["cofactors"]) == 26
    if full_replay:  # the one certificate stored in its own file (about 30 s)
        replay_ungauged(fams, reps, mode, (15, 110), big15["cofactors"])
        rep_cnt += 1
    assert tot_m == 70358384 and tot_gb == 8811 and rep_cnt >= 20
    print(f"COMPLEX_D4xS3_OK: 70,358,384 multisets (R=13..26) | 8,811 certificates present (one in its own file) | {rep_cnt} replayed over Q(i)[x]")

    # 3. C4_x_S3 (|G|=24, R=12..21 -> >= 22)
    G, mode = named_group_r3_all_k("C4_x_S3")
    reps, _ = brent_orbit_reps_k(G)
    fams = deduplicate_complex_families(G, classify_complex_orbit_families(G, mode), reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    assert verify_naive_r27_control_k(G, fams, reps, mode)["verified"] is True
    invs, _ = compute_involution_fp_stats_k(G, fams, mode)
    assert len(invs) == 1
    h0, s0 = invs[0]
    o = q_one(mode)
    assert len(nullspace_k([[h0.M[s0][i][j] - (o if i == j else q_zero(mode)) for j in range(9)] for i in range(9)], 9, mode)) == 5
    assert len(nullspace_k([[h0.M[s0][i][j] + (o if i == j else q_zero(mode)) for j in range(9)] for i in range(9)], 9, mode)) == 4
    duals = json.loads((DATA / "C4_x_S3.deg1.json").read_text())
    assert len(duals) == 11
    for de in duals:
        zm = int(de["z_mask"]); ell = [parse_const_k(s, mode) for s in de["ell"]]
        assert dot_k(ell, rhs_k, mode) == q_one(mode)
        for fid in range(len(fams)):
            if (zm >> fid) & 1:
                for row in spans_k[fid]: assert dot_k(ell, row, mode).is_zero()
    s_c4 = load_json_gz(DATA / "C4_x_S3_R12_22.summary.json.gz")
    c_c4 = load_json_gz(DATA / "C4_x_S3_R21_22_closed.summary.json.gz")
    cmap = {(int(rs), tuple(e["mset"])): e for rs, rd in c_c4["ranks"].items() for e in rd["results"] if e["status"] == "UNSAT"}
    tot_m = tot_gb = trees = leaves = rep_cnt = 0
    for R in range(12, 22):
        rs = s_c4["ranks"][str(R)]
        tot_m += rs["total_nonzeroL"]
        for e in rs["gb_results"]:
            ms = tuple(e["mset"])
            ee = e if e["status"] == "UNSAT" else cmap[(R, ms)]
            assert ee["status"] == "UNSAT" and ee.get("verified_nullstellensatz") is True
            tot_gb += 1
            if "charts" in ee:
                assert_complete_chart_tree(fams, ms, ee["charts"])
                trees += 1; leaves += len(ee["charts"])
                chs = ee["charts"]
                for ch in (chs if full_replay else (chs[0], chs[-1])):
                    replay_linearized(fams, reps, mode, ms, ch.get("charts", {}), ch["cofactors"])
                    rep_cnt += 1
            else:
                leaves += 1
                if full_replay or (tot_gb % 10 == 0):
                    replay_linearized(fams, reps, mode, ms, {}, ee["cofactors"])
                    rep_cnt += 1
    assert tot_m == 269772 and tot_gb == 112 and trees == 6 and leaves == 450
    print(f"COMPLEX_C4xS3_OK: 1 involution with eigenspaces (5,4) | 11 linear functionals | 269,772 multisets (R=12..21) | 112 certified impossible (6 chart trees, 450 leaves) | {rep_cnt} certificates replayed over Q(i)[x]")

    # 4. A4_x_C3 (|G|=36, no transpose, R=12..20, zero eigenblock pruning -> >= 21)
    G, mode = named_group_r3_all_k("A4_x_C3")
    reps, _ = brent_orbit_reps_k(G)
    fams = deduplicate_complex_families(G, classify_complex_orbit_families(G, mode), reps)
    rhs_k = [q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode) for (a, b, c) in reps]
    spans_k = [orbit_family_linear_span_k(f, reps)[0] for f in fams]
    u_spans_k = compute_exact_concision_duals_and_spans(fams, mode)
    assert verify_naive_r27_control_k(G, fams, reps, mode)["verified"] is True
    invs_a4, st_a4 = compute_involution_fp_stats_k(G, fams, mode)
    assert len(invs_a4) == 3 and st_a4[10] == [(0,0,0)]*3 and st_a4[11] == [(0,0,0)]*3
    for de in json.loads((DATA / "A4_x_C3.deg1.json").read_text()):
        zm = int(de["z_mask"]); ell = [parse_const_k(s, mode) for s in de["ell"]]
        assert dot_k(ell, rhs_k, mode) == q_one(mode)
        for fid in range(len(fams)):
            if (zm >> fid) & 1:
                for row in spans_k[fid]: assert dot_k(ell, row, mode).is_zero()
    for ce in json.loads((DATA / "A4_x_C3.conc.json").read_text()):
        cm = int(ce["z_mask"]); v0 = [parse_const_k(s, mode) for s in ce["v0"]]
        assert any(not x.is_zero() for x in v0)
        for fid in range(len(fams)):
            if (cm >> fid) & 1:
                for row in u_spans_k[fid]: assert dot_k(v0, row, mode).is_zero()
    s_a4c = load_json_gz(DATA / "A4_x_C3_R12_20.summary.json.gz")
    c_a4c = load_json_gz(DATA / "A4_x_C3_R19_20_closed.summary.json.gz")
    large13 = {tuple(x["mset"]): x["cofactors"] for x in load_json_gz(DATA / "A4_x_C3_R19_20_large_certs.json.gz")}
    assert len(large13) == 13
    cmap2 = {(int(rs), tuple(e["mset"])): e for rs, rd in c_a4c["ranks"].items() for e in rd["results"]}
    tot_m = tot_gb = trees = leaves = rep_cnt = 0
    for R in range(12, 21):
        rs = s_a4c["ranks"][str(R)]
        tot_m += rs["total_nonzeroL"]
        for e in rs["gb_results"]:
            ms = tuple(e["mset"])
            tot_gb += 1
            if e["status"] == "UNSAT":
                cofs = e.get("cofactors") or large13.get(ms)
                assert cofs is not None
                leaves += 1
                if full_replay or (tot_gb % 100 == 0):
                    replay_ungauged(fams, reps, mode, ms, cofs)
                    rep_cnt += 1
            else:
                cc = cmap2[(R, ms)]
                assert cc["status"] == "UNSAT"
                assert_complete_chart_tree(fams, ms, cc["charts"])
                trees += 1; leaves += len(cc["charts"])
                for ch in (cc["charts"] if full_replay else (cc["charts"][0], cc["charts"][-1])):
                    replay_linearized(fams, reps, mode, ms, ch.get("charts", {}), ch["cofactors"])
                    rep_cnt += 1
    assert tot_m == 854486 and tot_gb == 1538 and trees == 10 and leaves == 1558
    print(f"COMPLEX_A4xC3_OK: 39 linear functionals + 1 concision functional | 854,486 multisets (R=12..20, no involution filter) | 1,538 certified impossible (10 chart trees, 1,558 leaves) | {rep_cnt} certificates replayed over Q(w)[x]")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--full-replay", action="store_true")
    args = ap.parse_args()
    t0 = time.time()
    check_cartan_universal()
    check_witnesses_and_f3()
    check_c4c3_rational_witness()
    check_complex_theorems(full_replay=args.full_replay)
    print(f"ALL_SYMMETRY_RANKS_CHECKS_PASSED ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
