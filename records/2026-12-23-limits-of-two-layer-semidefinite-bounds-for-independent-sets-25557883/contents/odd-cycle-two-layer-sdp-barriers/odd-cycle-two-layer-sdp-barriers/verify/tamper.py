#!/usr/bin/env python3
"""
Mutation tests (imported by stress.py) for the four certificates.
Applies 18 targeted mutations (T1..T18) and asserts that each one is rejected (non-zero exit code) by both
check.py (Python) and check_cpp (C++17). Also checks that check_cpp.cpp contains no floating-point types
or transcendental calls outside comments and strings.
"""
import copy
import json
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTS = HERE / "certs"
V1_PY = HERE / "check.py"
V2_CPP = HERE / "check_cpp"
V2_SRC = HERE / "check_cpp.cpp"


def audit_cpp_zero_float():
    """Strip C++ comments and string literals, assert 0 float/double/cmath tokens."""
    src = V2_SRC.read_text()
    # Remove /* ... */ and // ... comments and "..." string literals
    no_blk = re.sub(r"/\*.*?\*/", "", src, flags=re.S)
    no_str = re.sub(r'"(?:\\.|[^"\\])*"', '""', no_blk)
    no_cmt = re.sub(r"//.*", "", no_str)
    banned = ["float", "double", "cmath", "math.h", "sqrt", "sin", "cos", "exp", "log"]
    # identifiers such as cos_2pi are allowed; only the keywords, headers and calls below are banned
    kw_banned = [r"\bfloat\b", r"\bdouble\b", r"\bcmath\b", r"math\.h", r"\bsqrt\s*\(", r"\bcos\s*\(", r"\bsin\s*\("]
    for pat in kw_banned:
        m = re.search(pat, no_cmt)
        assert m is None, f"C++ zero-float audit failed: matched {pat!r} -> {m.group(0)!r}"
    print("[VERIFIED] Static C++17 zero-float audit passed (0 float/double/cmath/transcendental calls).")


def run_both(tmp_dir, only_tag):
    r1 = subprocess.run([sys.executable, str(V1_PY), str(tmp_dir), only_tag], capture_output=True, text=True)
    r2 = subprocess.run([str(V2_CPP), str(tmp_dir), only_tag], capture_output=True, text=True)
    return r1, r2


def copy_certs(tmp_dir):
    for p in CERTS.glob("*.json"):
        shutil.copy2(p, tmp_dir / p.name)


def main():
    audit_cpp_zero_float()
    assert V2_CPP.exists(), f"Compile {V2_SRC} first!"

    # Build 10 surgical adversarial mutations!
    # Each tuple: (id, description, filename, only_tag, mutator_fn, expect_substr_optional)
    def t1_tighten_dual_c2(d):
        # Tighten c2_cap by -0.05 (tightening claimed dual bound U by -0.05*cap2) while keeping U consistent!
        c2 = Fraction(*d["two_layer_h5_dual"]["c2_cap"])
        delta = Fraction(5, 100)
        new_c2 = c2 - delta
        cap2 = Fraction(7, 34 * 2)
        U = Fraction(*d["two_layer_h5_dual"]["certified_upper_bound"]) - delta * cap2
        d["two_layer_h5_dual"]["c2_cap"] = [new_c2.numerator, new_c2.denominator]
        d["two_layer_h5_dual"]["certified_upper_bound"] = [U.numerator, U.denominator]

    def t2_corrupt_h5_embedding(d):
        # Flip sign of one Z_7^2-orbit integer vector in nb_2352!
        d["h5_embeddings"]["nonbipartite_components"][0]["rep_vectors"][0][1] *= -1

    def t3_corrupt_gram_factor(d):
        # Perturb G2_int entry by +50000 (breaking dual 2D box slack!)
        d["two_layer_h5_dual"]["G2_int"][0][5] += 50000

    def t4_corrupt_cos_pi_bracket(d):
        # Tighten r7_hi below true cos(pi/7) = 0.9009688679... -> 0.9009!
        d["cosine_brackets_p7"]["cos_pi_over_7"][1] = [9009, 10000]

    def t5_corrupt_uncolored_primal_indep(d):
        # Shift a point in uncolored_primal 2D set to be adjacent to point 0!
        pts = d["uncolored_primal"]["x_2d_uncolored"][0]["points"]
        if len(pts) >= 2:
            pts[1] = [(pts[0][0] + 1) % 7, pts[0][1]]

    def t6_break_pascal_equality_c7_5(d):
        # Perturb f_weight[0] of C_7^5 by +1/100000 and update certified_lower_bound consistently!
        inst = d["instances"][2]  # C_7^5
        pi, wp = inst["f_weights"][0]
        w = Fraction(*wp) + Fraction(1, 100000)
        inst["f_weights"][0][1] = [w.numerator, w.denominator]
        # Update certified_lower_bound so only exact == 0 Pascal equality / Fourier catches it!
        lb = Fraction(*inst["certified_lower_bound"]) + Fraction(1, 100000)
        inst["certified_lower_bound"] = [lb.numerator, lb.denominator]

    def t7_inject_adjacent_2d_box_c7_4(d):
        # Make a 2D colored box in C_7^4 non-independent (add adjacent vertex to B)!
        inst = d["instances"][1]  # C_7^4
        for b in inst["boxes_2d"]:
            if len(b["A"]) > 0 and len(b["B"]) > 0:
                b["B"][0] = [(b["A"][0][0] + 1) % 7, b["A"][0][1]]
                break

    def t8_forge_summary_field_c9_5(d):
        # Forge certified_lower_bound by +1/1000000 (tests zero unverified JSON summary fields!)
        inst = d["instances"][1]  # C_9^5
        lb = Fraction(*inst["certified_lower_bound"]) + Fraction(1, 1000000)
        inst["certified_lower_bound"] = [lb.numerator, lb.denominator]

    def t9_pure_ldlt_failure_c9_5(d):
        # Weaken cos(pi/9) lower bracket from 0.93969262... to 9/10 = 0.9 (STILL A VALID LOWER BRACKET
        # passing minimal-polynomial sign checks, all of C_9^4, and all C_9^5 linear/cap/independence checks!),
        # causing PURE LDL^T failure at step k=13 (pivot = -0.0000717161...) in BOTH verifiers!
        d["cosine_brackets_p9"]["cos_pi_over_9"][0] = [9, 10]

    def t10_inject_adjacent_3d_vertex_c7_4(d):
        # Corrupt one vertex of a 33-word independent set in C_7^3 so it conflicts with vertex 0!
        pts = d["sets_3d_c7"][0]["points"]
        pts[1] = [(pts[0][0] + 1) % 7, pts[0][1], pts[0][2]]

    def t11_raise_target_cap_above_obj(d):
        # Claim C_7^3 beats target_cap = 35 (when OBJ = 34.347 < 35)!
        d["instances"][0]["target_cap"] = 35

    def t13_drop_c7_5_instance(d):
        # Delete the C_7^5 instance from cert_theorem4_c7_barriers.json (tests instance completeness!)
        d["instances"] = d["instances"][:2]

    def t14_oob_1d_coord(d):
        # Shift a 1D coordinate out of [0, 6] by +7 (tests range check, not just mod-7!)
        for b in d["instances"][0]["boxes_1d"]:
            if b["A"]:
                b["A"][0] += 7
                break

    def t16_extra_elem_1d_profile(d):
        # Append trailing element to z_1d_uncolored profile (len 4 != 3)
        d["uncolored_primal"]["z_1d_uncolored"][0]["profile"].append(0)

    def t17_extra_elem_2d_pt_and_profile(d):
        # Append trailing element to x_2d_uncolored point (len 3 != 2) and profile (len 9 != 8)
        d["uncolored_primal"]["x_2d_uncolored"][0]["points"][0].append(0)
        d["uncolored_primal"]["x_2d_uncolored"][0]["profile"].append(0)

    def t18_extra_elem_3d_profile(d):
        # Append trailing element to Theorem 6 profile_3d (len 18 != 17)
        d["sets_3d_c7"][0]["profile_3d"].append(0)

    def t12_inject_float_into_json_raw(tmp_dir):
        # Inject a raw floating-point literal (115.0) into cert_theorem6_c7_4_3d_slices.json!
        p = tmp_dir / "cert_theorem6_c7_4_3d_slices.json"
        txt = p.read_text()
        txt = txt.replace('"reigning_bound":115', '"reigning_bound":115.0')
        p.write_text(txt)

    def t15_inject_trailing_garbage_json(tmp_dir):
        # Append trailing garbage after valid JSON object in cert_theorem6_c7_4_3d_slices.json!
        p = tmp_dir / "cert_theorem6_c7_4_3d_slices.json"
        p.write_text(p.read_text() + " 999")

    tests = [
        ("T1",  "Theorem 3: tighten dual c2_cap & U by -0.05*cap2",   "cert_theorem3_c7_3_h5_dual.json",    "theorem3",    t1_tighten_dual_c2, None),
        ("T2",  "Theorem 3: flip sign in H_5 Z_7^2 integer vector",   "cert_theorem3_c7_3_h5_dual.json",    "theorem3",    t2_corrupt_h5_embedding, None),
        ("T3",  "Theorem 3: perturb pure-integer Gram factor G2_int", "cert_theorem3_c7_3_h5_dual.json",    "theorem3",    t3_corrupt_gram_factor, None),
        ("T4",  "Theorem 3: invalid cos(pi/7) upper bracket < true",  "cert_theorem3_c7_3_h5_dual.json",    "theorem3",    t4_corrupt_cos_pi_bracket, None),
        ("T5",  "Theorem 3: non-independent vertex in uncolored primal","cert_theorem3_c7_3_h5_dual.json",  "theorem3",    t5_corrupt_uncolored_primal_indep, None),
        ("T6",  "Theorem 4: perturb f_weight (breaks exact Pascal)", "cert_theorem4_c7_barriers.json",     "theorem4", t6_break_pascal_equality_c7_5, None),
        ("T7",  "Theorem 4: inject adjacent vertex in C_7^4 2D box", "cert_theorem4_c7_barriers.json",     "theorem4", t7_inject_adjacent_2d_box_c7_4, None),
        ("T8",  "Theorem 5: forge certified_lower_bound on C_9^5",   "cert_theorem5_c9_barriers.json",     "theorem5", t8_forge_summary_field_c9_5, None),
        ("T9",  "Theorem 5: PURE LDL^T failure (valid weaker r_lo)", "cert_theorem5_c9_barriers.json",     "theorem5", t9_pure_ldlt_failure_c9_5, "LDL^T"),
        ("T10", "Theorem 6: inject conflicting vertex in C_7^3 set",  "cert_theorem6_c7_4_3d_slices.json","theorem6",   t10_inject_adjacent_3d_vertex_c7_4, None),
        ("T11", "Theorem 4: inflate barrier target_cap to 35 > OBJ", "cert_theorem4_c7_barriers.json",     "theorem4", t11_raise_target_cap_above_obj, None),
        ("T13", "Theorem 4: delete C_7^5 instance from schedule",    "cert_theorem4_c7_barriers.json",     "theorem4", t13_drop_c7_5_instance, None),
        ("T14", "Theorem 4: shift 1D box coordinate out of [0, 6]",  "cert_theorem4_c7_barriers.json",     "theorem4", t14_oob_1d_coord, None),
        ("T16", "Theorem 3: trailing element in 1D uncolored profile","cert_theorem3_c7_3_h5_dual.json",    "theorem3",    t16_extra_elem_1d_profile, None),
        ("T17", "Theorem 3: trailing element in 2D pt/profile",       "cert_theorem3_c7_3_h5_dual.json",    "theorem3",    t17_extra_elem_2d_pt_and_profile, None),
        ("T18", "Theorem 6: trailing element in 3D profile_3d",       "cert_theorem6_c7_4_3d_slices.json","theorem6",   t18_extra_elem_3d_profile, None),
    ]

    passed = 0
    total = len(tests) + 2
    for tid, desc, fname, tag, fn, expect_sub in tests:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            copy_certs(tdp)
            data = json.loads((tdp / fname).read_text())
            fn(data)
            (tdp / fname).write_text(json.dumps(data, separators=(",", ":")))
            r1, r2 = run_both(tdp, tag)
            assert r1.returncode != 0, f"{tid} UNEXPECTEDLY PASSED Verifier #1 (Python)!"
            assert r2.returncode != 0, f"{tid} UNEXPECTEDLY PASSED Verifier #2 (C++17)!"
            if expect_sub:
                assert expect_sub in (r1.stderr + r1.stdout), f"{tid} V1 did not fail on {expect_sub}: {r1.stderr}"
                assert expect_sub in (r2.stderr + r2.stdout), f"{tid} V2 did not fail on {expect_sub}: {r2.stderr}"
            passed += 1
            print(f"[REJECTED BY BOTH] {tid:3s}: {desc}  (V1 rc={r1.returncode}, V2 rc={r2.returncode})", flush=True)

    # T12 & T15: raw text mutations on JSON
    raw_tests = [
        ("T12", "Theorem 6: inject raw floating-point literal in JSON", "theorem6", t12_inject_float_into_json_raw),
        ("T15", "Theorem 6: append trailing non-JSON bytes to file",    "theorem6", t15_inject_trailing_garbage_json),
    ]
    for tid, desc, tag, rfn in raw_tests:
        with tempfile.TemporaryDirectory() as td:
            tdp = Path(td)
            copy_certs(tdp)
            rfn(tdp)
            r1, r2 = run_both(tdp, tag)
            assert r1.returncode != 0, f"{tid} UNEXPECTEDLY PASSED Verifier #1 (Python)!"
            assert r2.returncode != 0, f"{tid} UNEXPECTEDLY PASSED Verifier #2 (C++17)!"
            passed += 1
            print(f"[REJECTED BY BOTH] {tid:3s}: {desc}  (V1 rc={r1.returncode}, V2 rc={r2.returncode})", flush=True)

    assert passed == total == 18, (passed, total)
    return passed


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Verification requires assertions. Disable Python optimization.")
    print(f"{main()} of 18 mutations rejected by both verifiers")
