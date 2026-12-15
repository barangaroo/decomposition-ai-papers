#!/usr/bin/env python3
"""
EXPLICIT ADVERSARIAL TAMPER / MUTATION TEST SUITE.

Constructs 17 targeted mathematical forgeries/mutations across ALL verification layers
(including all referee-identified exploits M1-M6 and the Theorem 3 Nullstellensatz identity)
and runs BOTH independent zero-float verifiers:
  - Verifier #1: verify_exact_python.py (Python flint/sympy/Fraction)
  - Verifier #2: ./verify_exact_cpp     (Clean-room C++17, zero floats)

EVERY SINGLE MUTATION MUST BE REJECTED (exit code != 0) BY BOTH VERIFIERS!
(And cleans up all temporary tampered files after finishing.)
"""
import copy
import json
import os
import shutil
import subprocess
import sys
from fractions import Fraction

DIR = os.path.dirname(os.path.abspath(__file__))
PY_EXE = sys.executable
PY_VER = os.path.join(DIR, "verify_exact_python.py")
CPP_VER = os.path.join(DIR, "verify_exact_cpp")
TMP_DIR = os.path.join(DIR, "_tamper_tmp")


def load_cert(fname):
    with open(os.path.join(DIR, fname), "r") as f:
        return json.load(f)


def save_tmp(name, obj):
    os.makedirs(TMP_DIR, exist_ok=True)
    p = os.path.join(TMP_DIR, f"{name}.json")
    with open(p, "w") as f:
        json.dump(obj, f)
    return p


def build_mutations():
    muts = []

    # T1: Corrupt P_48 constant term by +1 (breaks number-field proof on S^6 1092-pt 7-design)
    c = load_cert("cert_p13_s6_7design.json")
    c["P48_e1_coeffs_asc"][0] = str(int(c["P48_e1_coeffs_asc"][0]) + 1)
    muts.append(("T1_P48_const_plus1", save_tmp("T1", c), "Corrupt P_48(e1) constant term by +1"))

    # T2: Corrupt e2_in_K[0] by +1 (breaks D^2=disc & harmonic vanishing in deg-144 field L)
    c = load_cert("cert_p13_s6_7design.json")
    f0 = Fraction(c["e2_in_K_coeffs_asc"][0]) + Fraction(1)
    c["e2_in_K_coeffs_asc"][0] = f"{f0.numerator}/{f0.denominator}"
    muts.append(("T2_e2_in_K_corrupt", save_tmp("T2", c), "Corrupt e2(e1) in Q[e1]/(P_48) by +1"))

    # T3: Corrupt harmonic polynomial I_6_1 leading coeff by +1 (breaks kernel identity & Krawczyk)
    c = load_cert("cert_p17_s8_7design.json")
    c["harmonic_polys_FixJ"][1]["terms"][0][0] = str(int(c["harmonic_polys_FixJ"][1]["terms"][0][0]) + 1)
    muts.append(("T3_p17_I6_coeff_plus1", save_tmp("T3", c), "Corrupt I_{6,1} leading coeff by +1 on S^8"))

    # T4: Shift Krawczyk center x0[0] by +1/10^30 (outside 10^{-45} contraction box on S^8)
    c = load_cert("cert_p17_s8_7design.json")
    x0 = Fraction(c["krawczyk_orbits"][0]["center"][0]) + Fraction(1, 10**30)
    c["krawczyk_orbits"][0]["center"][0] = f"{x0.numerator}/{x0.denominator}"
    muts.append(("T4_p17_center_shift_1e-30", save_tmp("T4", c), "Shift Krawczyk center x0[0] by 10^-30 on S^8"))

    # T5: Shrink Krawczyk radius r to 1/10^80 < delta (~10^-60) on S^6 2-orbit 9-design
    c = load_cert("cert_p13_s6_2orbit_9design.json")
    c["krawczyk_pairs"][0]["radius"] = f"1/{10**80}"
    muts.append(("T5_s6_9des_radius_shrink", save_tmp("T5", c), "Shrink Krawczyk radius to 10^-80 < delta"))

    # T6: Orbit collision forgery (set second seed v := u in S^6 2-orbit 9-design!)
    c = load_cert("cert_p13_s6_2orbit_9design.json")
    u_c = c["krawczyk_pairs"][0]["center"][:4]
    c["krawczyk_pairs"][0]["center"] = u_c + u_c
    muts.append(("T6_s6_9des_orbit_collision", save_tmp("T6", c), "Duplicate seed v := u (orbit collision + breaks 9-design)"))

    # T7: Inflate strength claim from 7 -> 9 on S^6 1,092-pt 7-design (without killing H_8^G!)
    c = load_cert("cert_p13_s6_7design.json")
    c["strength"] = 9
    muts.append(("T7_s6_1092_fake_strength9", save_tmp("T7", c), "Inflate strength 7 -> 9 on S^6 1,092-pt 7-design"))

    # T8: KILLER FORGERY on p=5: replace I_6_1 with fake polynomial (x0^6 - x1^6) AND supply a 100% VALID
    #     Krawczyk root x* = (1/sqrt(2), 1/sqrt(2)) (passes Krawczyk contraction AND P_6 = t^6 - 1? Keep
    #     P_6 = t - 1? Even simpler: keep minpoly_t1 = t^2 - 1? No, pass Krawczyk at (1/sqrt(2), 1/sqrt(2))!)
    #     Actually, to ensure it reaches Layer 2/4 cleanly (even if we remove minpoly_t1 check or make P_6 match?
    #     Let's do T8 on p=13 OR p=5! On p=5, if we replace harmonic_polys_FixJ[0] with a fake deg-6 poly
    #     x0^6 - x1^6 and put a valid Krawczyk box for (1/sqrt(2), 1/sqrt(2)), Python Layer 2 fails on P_6
    #     AND C++ Layer 2 fails on Reproducing Kernel! To test BOTH Layer 4 (Python) and Layer 2 (C++) directly
    #     WITHOUT failing Krawczyk, let's build T8 on cert_p17_s8_7design.json? Even easier: on p=5, set
    #     P_6 -> wait: Python checks P_6 has degree 6. So instead forge cert_p17_s8_7design (no Layer 2 P_48!):
    #     Replace ALL 4 harmonic polys on S^8 with simple fake polynomials:
    #       F1 = x1^4 - x0^4, F2 = x2^6 - x0^6, F3 = x3^6 - x0^6, F4 = x4^6 - x0^6
    #     which have an EXACT nonsingular root x* = (1/sqrt(5), 1/sqrt(5), 1/sqrt(5), 1/sqrt(5), 1/sqrt(5))!
    #     Build an EXACT VALID Krawczyk certificate for x* so Layer 3 (Python) and Layer 4 (C++) PASS 100%,
    #     proving that Python Layer 4 (all-monomial check) and C++ Layer 2 (reproducing kernel) CATCH THE FORGERY!
    import mpmath as mp
    mp.mp.dps = 80
    s = mp.mpf(1) / mp.sqrt(5)
    # Exact Jacobian at x* = (s, s, s, s, s):
    #   F1 = x1^4 - x0^4      => [-4s^3,  4s^3, 0, 0, 0]
    #   F2 = x2^6 - x0^6      => [-6s^5,  0, 6s^5, 0, 0]
    #   F3 = x3^6 - x0^6      => [-6s^5,  0, 0, 6s^5, 0]
    #   F4 = x4^6 - x0^6      => [-6s^5,  0, 0, 0, 6s^5]
    #   F5 = sum x_i^2 - 1    => [ 2s,    2s, 2s, 2s, 2s]
    J = mp.matrix([
        [-4*s**3, 4*s**3, 0, 0, 0],
        [-6*s**5, 0, 6*s**5, 0, 0],
        [-6*s**5, 0, 0, 6*s**5, 0],
        [-6*s**5, 0, 0, 0, 6*s**5],
        [2*s, 2*s, 2*s, 2*s, 2*s],
    ])
    Y = J ** -1
    sc60 = 10 ** 60
    sc25 = 10 ** 25
    c_str = f"{int(mp.nint(s * sc60))}/{sc60}"
    Y_str = [[f"{int(mp.nint(Y[i, j] * sc25))}/{sc25}" for j in range(5)] for i in range(5)]
    c_fake = {
        "name": "T8_FAKE_POLYS_VALID_KRAWCZYK_S8",
        "p": 17, "d": 9, "m": 4, "strength": 7, "num_orbits": 1, "orbit_size": 2448, "total_points": 2448,
        "antipodal_lines": 1224,
        "harmonic_polys_FixJ": [
            {"deg": 4, "terms": [["-1", [4,0,0,0,0]], ["1", [0,4,0,0,0]]]},
            {"deg": 6, "terms": [["-1", [6,0,0,0,0]], ["1", [0,0,6,0,0]]]},
            {"deg": 6, "terms": [["-1", [6,0,0,0,0]], ["1", [0,0,0,6,0]]]},
            {"deg": 6, "terms": [["-1", [6,0,0,0,0]], ["1", [0,0,0,0,6]]]},
        ],
        "krawczyk_orbits": [{
            "n_vars": 5,
            "radius": f"1/{10**45}",
            "center": [c_str] * 5,
            "Y_inv_jac": Y_str,
        }],
    }
    muts.append(("T8_fake_poly_valid_krawczyk", save_tmp("T8", c_fake),
                 "Forged fake polys + VALID Krawczyk root (passes Krawczyk, MUST fail kernel & monomial checks!)"))

    # M1: Replace all 12 orbits on S^8 with 12 identical copies of Orbit #0 (tests pairwise distinctness!)
    c = load_cert("cert_p17_s8_7design.json")
    c["krawczyk_orbits"] = [copy.deepcopy(c["krawczyk_orbits"][0]) for _ in range(12)]
    muts.append(("M1_duplicate_12_orbits_s8", save_tmp("M1", c),
                 "Replace all 12 orbits on S^8 with 12 identical copies of Orbit #0"))

    # M1b: Replace Pair #1 on S^6 9-design with a d(2)-shifted copy of Pair #0 (tests 2-orbit set distinctness!)
    # On p=13 Fix(J), d(2) sends (x0, x1, x2, x3) -> (-x0, -x2, -x3, -x1) (wait: legendre(2,13)=-1, g=2 maps j -> j-1 mod 3:
    # check: a=2 => ai=7, 7*1=7~6(slot 2), 7*2=14~1(slot 0), 7*4=28~2(slot 1), so slot 0->2, 1->0, 2->1 -> (x0,x1,x2,x3)->(-x0,-x2,-x3,-x1)!)
    # Even simpler: swap (u, v) -> (v, u) on Pair #0 -> IDENTICAL 2-orbit design passing Krawczyk 100%!
    c = load_cert("cert_p13_s6_2orbit_9design.json")
    p0 = copy.deepcopy(c["krawczyk_pairs"][0])
    p0["center"] = p0["center"][4:] + p0["center"][:4]
    # Permute rows/cols of Y_inv_jac for (u,v)->(v,u): rows [0..5, 7, 6], cols [4..7, 0..3]
    Y0 = p0["Y_inv_jac"]
    row_perm = [0, 1, 2, 3, 4, 5, 7, 6]
    col_perm = [4, 5, 6, 7, 0, 1, 2, 3]
    p0["Y_inv_jac"] = [[Y0[col_perm[i]][row_perm[j]] for j in range(8)] for i in range(8)]
    c["krawczyk_pairs"][1] = p0
    muts.append(("M1b_duplicate_swapped_pair_s6_9des", save_tmp("M1b", c),
                 "Replace Pair #1 with (v, u)-swapped copy of Pair #0 (same 2-orbit 9-design)"))

    # M2: Forge total_points on S^8 7-design (2448 -> 9999)
    c = load_cert("cert_p17_s8_7design.json")
    c["total_points"] = 9999
    muts.append(("M2_forge_total_points", save_tmp("M2", c),
                 "Forge total_points metadata 2448 -> 9999 on S^8"))

    # M2b: Forge dimension d on S^8 7-design (9 -> 7)
    c = load_cert("cert_p17_s8_7design.json")
    c["d"] = 7
    muts.append(("M2b_forge_dimension_d", save_tmp("M2b", c),
                 "Forge dimension d metadata 9 -> 7 on S^8"))

    # M3: Zero out Q_24 polynomial in p=13 S^6 7-design
    c = load_cert("cert_p13_s6_7design.json")
    c["Q24_usym_coeffs_asc"] = ["0"] * 25
    muts.append(("M3_zero_Q24_poly", save_tmp("M3", c),
                 "Replace Q_24(u_sym) with identically zero polynomial"))

    # M4: Non-homogeneous I_4 exploit: add 100*x0^3*(4 - sum x_i) to I_4 on S^8 (vanishes on simplex grid Delta_{5,4}!)
    c = load_cert("cert_p17_s8_7design.json")
    c["harmonic_polys_FixJ"][0]["terms"].append(["400", [3, 0, 0, 0, 0]])
    c["harmonic_polys_FixJ"][0]["terms"].append(["-100", [4, 0, 0, 0, 0]])
    c["harmonic_polys_FixJ"][0]["terms"].append(["-100", [3, 1, 0, 0, 0]])
    c["harmonic_polys_FixJ"][0]["terms"].append(["-100", [3, 0, 1, 0, 0]])
    c["harmonic_polys_FixJ"][0]["terms"].append(["-100", [3, 0, 0, 1, 0]])
    c["harmonic_polys_FixJ"][0]["terms"].append(["-100", [3, 0, 0, 0, 1]])
    muts.append(("M4_nonhomogeneous_I4_simplex_exploit", save_tmp("M4", c),
                 "Add non-homogeneous 100*x0^3*(4 - sum x_i) to I_4 on S^8 (vanishes on Delta_{5,4})"))

    # M5: Pure C_{t+1} > 0 failure: claim strength 5 on the 60-pt S^2 9-design (passes K_2=K_4=0, P_6, Krawczyk, sep; C_6 == 0!)
    c = load_cert("cert_p5_s2_9design.json")
    c["strength"] = 5
    muts.append(("M5_pure_C_tplus1_zero_strength5_on_9des", save_tmp("M5", c),
                 "Underclaim strength=5 on S^2 9-design (all layers pass except exact-strength C_6 > 0)"))

    # M6: Strip mandatory P_48 number-field certificate from p=13 S^6 7-design
    c = load_cert("cert_p13_s6_7design.json")
    del c["P48_e1_coeffs_asc"]
    muts.append(("M6_strip_P48_certificate", save_tmp("M6", c),
                 "Delete mandatory P48_e1_coeffs_asc from p=13 S^6 7-design"))

    # M7: Corrupt Nullstellensatz x_0=0 emptiness certificate M_int by +1 on p=13 S^6 7-design
    c = load_cert("cert_p13_s6_7design.json")
    c["nullstellensatz_x0_zero"]["M_int"] = str(int(c["nullstellensatz_x0_zero"]["M_int"]) + 1)
    muts.append(("M7_corrupt_nullstellensatz_x0", save_tmp("M7", c),
                 "Corrupt Nullstellensatz x_0=0 emptiness integer M_int by +1"))

    return muts


def main():
    muts = build_mutations()
    all_caught = True
    print("================================================================================")
    print(f"RUNNING {len(muts)}-TEST ADVERSARIAL TAMPER SUITE AGAINST BOTH ZERO-FLOAT VERIFIERS")
    print("================================================================================")
    for tag, path, desc in muts:
        p1 = subprocess.run([PY_EXE, PY_VER, path], capture_output=True, text=True)
        p2 = subprocess.run([CPP_VER, path], capture_output=True, text=True)
        py_ok = (p1.returncode != 0)
        cpp_ok = (p2.returncode != 0)
        # Extract last non-empty stderr/stdout line as rejection reason
        py_msg = (p1.stderr.strip().splitlines() or p1.stdout.strip().splitlines() or ["?"])[-1]
        cpp_msg = (p2.stderr.strip().splitlines() or p2.stdout.strip().splitlines() or ["?"])[-1]
        status = "CAUGHT BY BOTH" if (py_ok and cpp_ok) else "FAILED TO CATCH!"
        print(f"\n[{status}] {tag}: {desc}")
        print(f"  Python Verifier #1 rc={p1.returncode}: {py_msg[:110]}")
        print(f"  C++17  Verifier #2 rc={p2.returncode}: {cpp_msg[:110]}")
        if not (py_ok and cpp_ok):
            all_caught = False

    shutil.rmtree(TMP_DIR, ignore_errors=True)
    print("\n================================================================================")
    if all_caught:
        print(f"TAMPER SUITE SUMMARY: {len(muts)}/{len(muts)} MUTATIONS REJECTED BY BOTH VERIFIERS!")
        sys.exit(0)
    else:
        print("TAMPER SUITE FAILED: AT LEAST ONE MUTATION ESCAPED!")
        sys.exit(1)


if __name__ == "__main__":
    main()
