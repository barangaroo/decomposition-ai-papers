#!/usr/bin/env python3
"""
Adversarial Tamper & Mutation Test Suite for the BCC / E_8 / Leech verifiers.
Every mutated certificate MUST be REJECTED (nonzero exit code) by BOTH:
  - Verifier 1 (verify_py.py — Python stdlib zero-float)
  - Verifier 2 (verify_cpp  — clean-room C++17 BigInt/BigRat zero-float)
"""

import copy
import json
import os
import shutil
import subprocess
import sys


def run_verifier(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True)
    return p.returncode, (p.stdout + p.stderr).strip()


def main():
    base = os.path.dirname(os.path.abspath(__file__))
    cert_src = os.path.join(base, "certs", "certificates.json")
    py_ver = os.path.join(base, "verify_py.py")
    cpp_ver = os.path.join(base, "verify_cpp")
    tmp_dir = os.path.join(base, "tmp_tamper")
    os.makedirs(tmp_dir, exist_ok=True)

    with open(cert_src, "r") as f:
        orig = json.load(f)

    rc_py, out_py = run_verifier([sys.executable, py_ver, cert_src])
    rc_cpp, out_cpp = run_verifier([cpp_ver, cert_src])
    assert rc_py == 0, f"Honest cert failed Python verifier: {out_py}"
    assert rc_cpp == 0, f"Honest cert failed C++ verifier: {out_cpp}"
    print("[tamper] Honest control: exited 0 on BOTH Python and C++ verifiers.")

    # 14 distinct adversarial mutations covering every theorem & previously untested JSON fields:
    mutations = [
        ("T01_bcc_kkt_det_zero",             lambda c: c["bcc"].__setitem__("kkt_14x14_det", "0/1")),
        ("T02_bcc_deg18_zeroed",             lambda c: c["bcc"]["sample_N_bcc"].__setitem__("18", "0/1")),
        ("T03_bcc_cutoff_lowered",           lambda c: c["bcc"].__setitem__("laplace_cutoff_N0", 292)),
        ("T04_e8_deg10_claimed_nonzero",     lambda c: c["e8"]["spectrum_N_e8"].__setitem__("10", "1/1000")),
        ("T05_e8_tail_bound_corrupted",      lambda c: c["e8"].__setitem__("tail_bound_at_22", "1/200")),
        ("T06_e8_h4_rank_v2160_faked",       lambda c: c["e8"].__setitem__("h4_rank_v2160", 84)),
        ("T07_e8_h4_rank_v240_faked",        lambda c: c["e8"].__setitem__("h4_rank_v240", 85)),
        ("T08_e8_psi4_witness_flipped_pos",  lambda c: c["e8"].__setitem__("psi4_star_max_frame_min", "1/8")),
        ("T09_e8_alcove_K8_idx1_corrupted",  lambda c: c["e8"]["L8_alcove_K8"].__setitem__(1, "39809/2187")),
        ("T10_e8_gamma_tightened_false",     lambda c: c["e8"].__setitem__("L8_gamma_pow8", "151/13")),
        ("T11_leech_golay_weight8_mutated",  lambda c: c["leech"]["golay_weight_enum"].__setitem__("8", 760)),
        ("T12_leech_S_unit_idx0_mutated",    lambda c: c["leech"]["S_unit_2_to_10"].__setitem__(0, 32761)),
        ("T13_leech_sos_g2_tightened_by_1",  lambda c: c["leech"].__setitem__("sos_g_at_2", "979109")),
        ("T14_leech_bernstein_idx0_mutated", lambda c: c["leech"]["bernstein_positive_coeffs"].__setitem__(0, "489554/1")),
    ]

    try:
        for name, mutate in mutations:
            bad = copy.deepcopy(orig)
            mutate(bad)
            bad_path = os.path.join(tmp_dir, f"{name}.json")
            with open(bad_path, "w") as f:
                json.dump(bad, f, indent=2)
            rc_p, _ = run_verifier([sys.executable, py_ver, bad_path])
            rc_c, _ = run_verifier([cpp_ver, bad_path])
            assert rc_p != 0, f"TAMPER LEAK: {name} PASSED Python verifier!"
            assert rc_c != 0, f"TAMPER LEAK: {name} PASSED C++ verifier!"
            print(f"[tamper] {name:34s}: REJECTED by Python (rc={rc_p}) AND C++ (rc={rc_c})")
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    print(f"[tamper] ALL {len(mutations)}/{len(mutations)} ADVERSARIAL TAMPER TESTS REJECTED BY BOTH VERIFIERS!")


if __name__ == "__main__":
    main()
