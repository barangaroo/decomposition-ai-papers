#!/usr/bin/env python3
"""
Unified Zero-Float Exact-Rational Verification Suite for all proved computer-assisted
theorems of the accompanying paper:
  1. Theorem A: All closed oriented hyperbolic 3-manifolds satisfy lambda_1^(0) < 5874/125 = 46.992
  2. Theorem B: All closed oriented hyperbolic 3-orbifolds satisfy lambda_1^(0) < 1626/5 = 325.2
  3. Proposition C' (identity (3.2)): Closed-form N=2 3D O(b_1) crossing proof of lambda_1^(0) <= 4 b_1 / (b_1 - 3)
  4. Theorem D: Exact Sturm-certified 3D O(b_1) multi-harmonic-1-form bounds for b_1 >= 2, 3, 4, 5, 6, 7, 8, 10

Uses ONLY Python standard library (`fractions`, `math`, `json`, `glob`, `os`, `sys`, `time`).
Every PASS is backed by exact Fraction/integer assertions and adversarial mutation tests.
"""
import glob
import json
import os
import sys
import time

BOOT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, BOOT_DIR)

import verify_stf_3d_theorems as v_stf
import verify_analytic_b1_closed_form as v_ana
import verify_3d_b1_theorems as v_b1

def main():
    t_all = time.time()
    print("=" * 78)
    print("UNIFIED ZERO-FLOAT EXACT-RATIONAL VERIFICATION SUITE (PURE PYTHON STDLIB)")
    print("=" * 78)

    # 1. Theorems A & B (Selberg Trace Formula)
    stf_files = [
        os.path.join(BOOT_DIR, "..", "data", "certs_stf3d", "theorem_3manifolds_46_992.json"),
        os.path.join(BOOT_DIR, "..", "data", "certs_stf3d", "theorem_3orbifolds_325_2.json"),
    ]
    for path in stf_files:
        t0 = time.time()
        print(f"\n--- [STF] {os.path.basename(path)} ---")
        with open(path) as f:
            cert = json.load(f)
        v_stf.check_stated_constants(cert, os.path.basename(path))
        print(f"  V_min = {cert['V_min'][0]}/{cert['V_min'][1]}, lam_star = {cert['lam_star'][0]}/{cert['lam_star'][1]} (equal to the stated constants)")
        assert v_stf.verify_certificate_dict(cert, verbose=True)
        v_stf.run_mutation_tests(cert)
        print(f"  Elapsed: {time.time() - t0:.2f}s")

    # 2. Theorem C (Closed-form N=2 bivariate Q[b, x] bootstrap identity)
    t0 = time.time()
    print("\n--- [CLOSED-FORM N=2] 4 b_1 / (b_1 - 3) ---")
    v_ana.main()
    print(f"  Elapsed: {time.time() - t0:.2f}s")

    # 3. Theorem D (High-order O(b_1) multi-harmonic-1-form Sturm certificates)
    v_b1.verify_ob_contraction_identities()
    print("\n[SELF-TEST] O(b_1) contraction identities verified exactly over Q for b=2,3,4!")
    b1_files = sorted(
        glob.glob(os.path.join(BOOT_DIR, "..", "data", "certs_3d_b1", "exact_b*_J0_N*.json")),
        key=lambda p: int(os.path.basename(p).split("_")[1][1:])
    )
    assert len(b1_files) >= 5, f"Expected exact 3D O(b_1) certs, found {len(b1_files)}"
    for path in b1_files:
        t0 = time.time()
        print(f"\n--- [3D O(b_1)] {os.path.basename(path)} ---")
        with open(path) as f:
            cert = json.load(f)
        assert v_b1.verify_b1_certificate(cert, verbose=True)
        v_b1.run_mutation_tests(cert)
        print(f"  Elapsed: {time.time() - t0:.2f}s")

    print("\n" + "=" * 78)
    print(f"ALL {len(stf_files) + 1 + len(b1_files)} EXACT-RATIONAL CHECKS + MUTATION TESTS PASSED ({time.time() - t_all:.2f}s total)!")
    print("=" * 78)

if __name__ == "__main__":
    main()
