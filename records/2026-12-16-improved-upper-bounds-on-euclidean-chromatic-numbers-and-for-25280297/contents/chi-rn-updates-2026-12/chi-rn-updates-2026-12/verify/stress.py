#!/usr/bin/env python3
"""Stress and mutation test suite (WRITING_STANDARD.md §13).

Tests:
  1. Independent recomputation: compiles and runs the independent C99 verifier
     (verify_indep.c) and checks agreement with check.py; independently verifies
     all 24 Kuhn simplices of A4* and Ryan Ding's rational partition bound for Lemma C.
  2. Boundary and excluded cases: verifies spectral threshold q = 28/100 fails
     LDL on A4*, and tau^2 = 71/100 fails the d=9 Lemma C interval inequality.
  3. Mutations: corrupts certificates in 26 distinct ways across all 5 files and
     asserts rejection by check.py (20 mutations) and end-to-end by verify_indep.c
     (6 mutations), including mutating ell and (ell, Lw) against the stated theorems.
  4. Optimized Python refusal: confirms `python3 -O check.py` exits nonzero.
"""
import copy
import itertools
import json
import os
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

CERTS_DIR = HERE.parent / "certs"
MUTATIONS = 0


def must_fail(label, thunk):
    global MUTATIONS
    try:
        thunk()
    except (AssertionError, ValueError, KeyError, ZeroDivisionError):
        MUTATIONS += 1
        return
    raise AssertionError(f"mutation accepted by check.py: {label}")


def must_fail_c(label, bin_path, mutate_fn):
    """Run compiled C verifier on a temporary copy of certs with mutate_fn applied; assert nonzero exit."""
    global MUTATIONS
    with tempfile.TemporaryDirectory() as td:
        tcerts = Path(td) / "certs"
        shutil.copytree(CERTS_DIR, tcerts)
        mutate_fn(tcerts)
        r = subprocess.run([str(bin_path), str(tcerts)], capture_output=True, text=True)
        assert r.returncode != 0, f"mutation accepted by verify_indep.c: {label}"
        MUTATIONS += 1


def compile_c_verifier(tmp_dir):
    bin_path = Path(tmp_dir) / "verify_indep_stress"
    cc = shutil.which("cc") or shutil.which("clang") or shutil.which("gcc")
    assert cc is not None, "C compiler not found"
    r = subprocess.run(
        [cc, "-O3", "-std=c99", "-Wall", "-Wextra", "-Werror", str(HERE / "verify_indep.c"), "-o", str(bin_path)],
        capture_output=True,
        text=True,
    )
    assert r.returncode == 0, f"C compile failed: {r.stderr}"
    return bin_path


def independent_recomputation(c_bin):
    # 1a. Run C99 verifier independently and compare headline lines
    r = subprocess.run([str(c_bin), str(CERTS_DIR)], capture_output=True, text=True)
    assert r.returncode == 0, f"C verifier failed: {r.stderr}"
    out = r.stdout
    assert "E8 Delaunay verified (2 orbits, 2055 classes, Rd2=1, Rs2=8/9, vol=8!)" in out
    assert "chi(R^9, [1, 2]) <= 327680 verified (window=129 pairs)" in out
    assert "chi(R^12) <= 367416 verified (window=381 pairs)" in out
    assert "chi(R^10, [1, 3/2]) <= 331776 verified (43 orbits, 112746 classes, window=159 pairs)" in out
    assert "chi(R^10, [1, 2]) <= 1638400 verified (261 orbits, 233652 classes, window=180 pairs)" in out

    # 1b. Independent check of all 24 Kuhn simplices of A4*:
    #     For every permutation pi of {0,1,2,3}, check Delta_pi has identical Gram M_U,
    #     circumradius^2 = 2/5, and all 10 pairwise vertex differences lie in the 15 nonempty subsets.
    U_basis = [[Fraction(4, 5) if i == j else Fraction(-1, 5) for j in range(5)] for i in range(4)]
    sub15_set = {frozenset(i for i in range(4) if (m >> i) & 1) for m in range(1, 16)}
    ref_MU = None
    kuhn_count = 0
    for pi in itertools.permutations(range(4)):
        kuhn_count += 1
        verts = [[Fraction(0)] * 5]
        subsets = [frozenset()]
        cur = [Fraction(0)] * 5
        cur_s = set()
        for idx in pi:
            cur = [cur[m] + U_basis[idx][m] for m in range(5)]
            cur_s = cur_s | {idx}
            verts.append(cur)
            subsets.append(frozenset(cur_s))
        # Every pairwise difference j > i is a nonempty subset in sub15_set
        for i in range(5):
            for j in range(i + 1, 5):
                diff_s = subsets[j] - subsets[i]
                assert subsets[i] < subsets[j] and diff_s in sub15_set
        z = [sum(verts[k][m] for k in range(5)) / 5 for m in range(5)]
        for k in range(5):
            assert sum((verts[k][m] - z[m]) ** 2 for m in range(5)) == Fraction(2, 5)
        MU = [[sum((verts[i][m] - z[m]) * (verts[j][m] - z[m]) for m in range(5)) for j in range(5)] for i in range(5)]
        if ref_MU is None:
            ref_MU = MU
        else:
            assert MU == ref_MU
    assert kuhn_count == 24

    # 1c. Independent check of Ryan Ding's rational partition bound (SPEC14.md Lemma C)
    #     for d=9, ell=2 (delta = 1/2, tau^2 = 69/100) with K = 100 exact rational intervals.
    def g_e8(r):
        return max(Fraction(1) - r * r, Fraction(8, 9))

    def phi_exact(A, B, t2):
        if B - A + t2 < 0:
            return A
        if B - A - t2 > 0:
            return B
        return A + (B - A + t2) ** 2 / (4 * t2)

    delta = Fraction(1, 2)
    tau2 = Fraction(69, 100)
    K = 100
    part_max = max(
        phi_exact(g_e8(Fraction(k, K) * delta), g_e8(delta - Fraction(k + 1, K) * delta), tau2)
        for k in range(K)
    )
    assert 4 * part_max < Fraction(18, 4), f"Partition Lemma C bound {4*part_max} >= 9/2"
    # Also confirm closed form <= partition upper bound
    c9 = json.loads((CERTS_DIR / "cert_d9_ell2_k327680.json").read_text())
    U9 = check.to_frac(c9["U_4R2"])
    assert U9 <= 4 * part_max


def boundary_cases():
    # 2a. Spectral threshold on A4*: (5 - sqrt(5))/10 approx 0.2763932
    #     Exact algebraic check: 27/100 < (5 - sqrt(5))/10 < 28/100
    #     <=> 23 > 10*sqrt(5) > 22  <=>  529 > 500 > 484.
    assert 23 * 23 > 500 > 22 * 22
    #     Confirm q = 28/100 FAILS exact_ldl on H_4 (proving the threshold is real)
    V5 = [[Fraction(1) - Fraction(k, 5) if m < k else -Fraction(k, 5) for m in range(5)] for k in range(5)]
    z5 = [sum(V5[k][m] for k in range(5)) / 5 for m in range(5)]
    M_U = [[sum((V5[i][m] - z5[m]) * (V5[j][m] - z5[m]) for m in range(5)) for j in range(5)] for i in range(5)]
    q_bad = Fraction(28, 100)
    H_bad = [
        [(M_U[a][b] - M_U[a][4] - M_U[4][b] + M_U[4][4]) - q_bad * (Fraction(2) if a == b else Fraction(1)) for b in range(4)]
        for a in range(4)
    ]
    failed = False
    try:
        check.exact_ldl(H_bad)
    except AssertionError:
        failed = True
    assert failed, "Expected q = 28/100 to fail positive-definiteness on A4*"

    # 2b. Excluded parameter check on d=9 Lemma C: tau^2 = 71/100 pushes 4*R^2 above 9/2 = 18/4
    t2_bad = Fraction(71, 100)
    U_bad = 4 * (Fraction(8, 9) + (t2_bad + Fraction(1, 9)) ** 2 / (4 * t2_bad))
    assert U_bad > Fraction(18, 4), "Expected tau^2 = 71/100 to exceed 9/2"


def mutations(c_bin):
    e8 = json.loads((CERTS_DIR / "cert_e8_delaunay.json").read_text())
    c9 = json.loads((CERTS_DIR / "cert_d9_ell2_k327680.json").read_text())
    c12 = json.loads((CERTS_DIR / "cert_d12_k367416.json").read_text())
    c10a = json.loads((CERTS_DIR / "cert_d10_ell1p5_k331776.json").read_text())
    c10b = json.loads((CERTS_DIR / "cert_d10_ell2_k1638400.json").read_text())
    Rd2, Rs2 = Fraction(1), Fraction(8, 9)

    # --- E8 Delaunay mutations ---
    m = copy.deepcopy(e8); m["orbits"][0]["r2"] = [101, 100]
    must_fail("E8 inflated r2", lambda: check.verify_e8_lemma_b(m))

    m = copy.deepcopy(e8); m["orbits"][0]["pts"].pop()
    must_fail("E8 dropped deep-cell vertex", lambda: check.verify_e8_lemma_b(m))

    m = copy.deepcopy(e8); m["gens"][0][0][0] += 1
    must_fail("E8 corrupted generator", lambda: check.verify_e8_lemma_b(m))

    m = copy.deepcopy(e8); m["orbits"][0]["simplices"].pop()
    must_fail("E8 dropped triangulation simplex", lambda: check.verify_e8_lemma_b(m))

    # --- d=9 Lemma C mutations ---
    m = copy.deepcopy(c9); m["delta2"] = [26, 100]
    must_fail("d9 inflated delta2", lambda: check.verify_cert_d9_ell2(m, Rd2, Rs2))

    m = copy.deepcopy(c9); m["U_4R2"] = [4, 1]
    must_fail("d9 lowered U_4R2 below Lemma C", lambda: check.verify_cert_d9_ell2(m, Rd2, Rs2))

    m = copy.deepcopy(c9); m["dcerts"].pop()
    must_fail("d9 dropped window dual cert", lambda: check.verify_cert_d9_ell2(m, Rd2, Rs2))

    m = copy.deepcopy(c9); m["dcerts"][0]["lams"][0][0] = -abs(m["dcerts"][0]["lams"][0][0])
    must_fail("d9 negative dual multiplier", lambda: check.verify_cert_d9_ell2(m, Rd2, Rs2))

    m = copy.deepcopy(c9); m["W_cutoff"] = [39, 1]
    must_fail("d9 lowered cutoff W below (sqrt Lw + sqrt U)^2", lambda: check.verify_cert_d9_ell2(m, Rd2, Rs2))

    m = copy.deepcopy(c9); m["S_cols"][8][8] = 4
    must_fail("d9 altered sublattice det", lambda: check.verify_cert_d9_ell2(m, Rd2, Rs2))

    m = copy.deepcopy(c9); m["ell"] = [1, 1]; m["Lw"] = [9, 1]
    must_fail("d9 downgraded ell=1 and Lw=9", lambda: check.verify_cert_d9_ell2(m, Rd2, Rs2))

    # --- d=12 Simplex5 mutations ---
    m = copy.deepcopy(c12); m["q_spectral"] = [28, 100]
    must_fail("d12 spectral q = 28/100 above eigenvalue", lambda: check.verify_cert_d12(m, Rd2, Rs2))

    m = copy.deepcopy(c12); m["C_R8"][0][0][0] += 1
    must_fail("d12 perturbed C_R8 inconsistent with G", lambda: check.verify_cert_d12(m, Rd2, Rs2))

    m = copy.deepcopy(c12); m["delta2"] = [350, 2500]
    must_fail("d12 inflated delta2", lambda: check.verify_cert_d12(m, Rd2, Rs2))

    m = copy.deepcopy(c12); m["dcerts"].pop()
    must_fail("d12 dropped dual cert", lambda: check.verify_cert_d12(m, Rd2, Rs2))

    # --- d=10 Delaunay mutations ---
    m = copy.deepcopy(c10a); m["delaunay"]["orbits"].pop(); m["delaunay"]["n_orbits"] -= 1
    must_fail("d10 ell=3/2 dropped Delaunay orbit", lambda: check.verify_cert_d10_delaunay(m, 331776, Fraction(3, 2), Fraction(32, 3)))

    m = copy.deepcopy(c10a); m["delaunay"]["orbits"][0]["osz"] += 1
    must_fail("d10 ell=3/2 corrupted orbit size", lambda: check.verify_cert_d10_delaunay(m, 331776, Fraction(3, 2), Fraction(32, 3)))

    m = copy.deepcopy(c10a)
    non_simp_idx = next(i for i, o in enumerate(m["delaunay"]["orbits"]) if "simplices" in o)
    m["delaunay"]["orbits"][non_simp_idx]["simplices"].pop()
    must_fail("d10 ell=3/2 dropped triangulation simplex", lambda: check.verify_cert_d10_delaunay(m, 331776, Fraction(3, 2), Fraction(32, 3)))

    m = copy.deepcopy(c10b); m["Lw"] = [17, 1]
    must_fail("d10 ell=2 weakened Lw < 4*U", lambda: check.verify_cert_d10_delaunay(m, 1638400, Fraction(2), Fraction(18)))

    m = copy.deepcopy(c10b); m["ell"] = [1, 1]
    must_fail("d10 ell=2 downgraded ell=1", lambda: check.verify_cert_d10_delaunay(m, 1638400, Fraction(2), Fraction(18)))

    # --- End-to-end mutations against the independent C99 verifier ---
    def mut_c_drop_orbit(tcerts):
        p = tcerts / "cert_d10_ell1p5_k331776.json"
        d = json.loads(p.read_text())
        d["delaunay"]["orbits"].pop()
        p.write_text(json.dumps(d))
    must_fail_c("C verifier: dropped Delaunay orbit", c_bin, mut_c_drop_orbit)

    def mut_c_bad_gen(tcerts):
        p = tcerts / "cert_d10_ell2_k1638400.json"
        d = json.loads(p.read_text())
        d["delaunay"]["gens"][0][0][1] += 1
        p.write_text(json.dumps(d))
    must_fail_c("C verifier: non-isometry generator", c_bin, mut_c_bad_gen)

    def mut_c_drop_dcert(tcerts):
        p = tcerts / "cert_d12_k367416.json"
        d = json.loads(p.read_text())
        d["dcerts"].pop()
        p.write_text(json.dumps(d))
    must_fail_c("C verifier: dropped d12 dual cert", c_bin, mut_c_drop_dcert)

    def mut_c_neg_lam(tcerts):
        p = tcerts / "cert_d9_ell2_k327680.json"
        d = json.loads(p.read_text())
        d["dcerts"][0]["lams"][0][0] = -abs(d["dcerts"][0]["lams"][0][0])
        p.write_text(json.dumps(d))
    must_fail_c("C verifier: negative d9 dual multiplier", c_bin, mut_c_neg_lam)

    def mut_c_d9_downgrade_ell_lw(tcerts):
        p = tcerts / "cert_d9_ell2_k327680.json"
        d = json.loads(p.read_text())
        d["ell"] = [1, 1]
        d["Lw"] = [9, 1]
        p.write_text(json.dumps(d))
    must_fail_c("C verifier: d9 downgraded ell=1 and Lw=9", c_bin, mut_c_d9_downgrade_ell_lw)

    def mut_c_d10_downgrade_ell(tcerts):
        p = tcerts / "cert_d10_ell1p5_k331776.json"
        d = json.loads(p.read_text())
        d["ell"] = [1, 1]
        p.write_text(json.dumps(d))
    must_fail_c("C verifier: d10 ell=3/2 downgraded ell=1", c_bin, mut_c_d10_downgrade_ell)


def optimized_python_refused():
    r = subprocess.run([sys.executable, "-O", str(HERE / "check.py")], capture_output=True, text=True)
    assert r.returncode != 0 and "Verification requires assertions" in r.stderr


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as td:
        c_bin = compile_c_verifier(td)
        independent_recomputation(c_bin)
        boundary_cases()
        mutations(c_bin)
        optimized_python_refused()
    assert MUTATIONS == 26, f"Expected 26 mutations rejected, got {MUTATIONS}"
    print(f"stress checks done: independent recomputation, boundary checks, -O refusal, and {MUTATIONS} mutations rejected")
