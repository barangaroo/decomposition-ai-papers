#!/usr/bin/env python3
"""
Mandatory 5-Case (plus extended sub-cases) Tamper Test Suite for Row 89c Verifiers.

Runs every tamper case against BOTH Verifier 1 (verify_89c_py.py) AND Verifier 2 (verify_89c_cpp)
and requires BOTH verifiers to FAIL (non-zero exit code and STATUS=FAIL) on every tamper case,
while confirming BOTH PASS on the untampered baseline certificate(s).

Mandatory 5 tamper categories:
  Case 1: Out-of-range entry (> denom and < 0)
  Case 2: Invalid block-symmetry claim (1 entry of q perturbed inside a claimed block orbit),
          invalid block partition, non-power-of-2 m for cayley_xor, asymmetric matrix W
  Case 3: Valid perturbation raising c_6 above claimed bound
  Case 4: Metadata mismatch (m mismatch, denom mismatch) + strict JSON violations
          (duplicate JSON keys, boolean value, floating-point literal)
  Case 5: -1 ULP sub-float64 tightened bound (tightened below exact rational value by < 10^-20,
          strictly indistinguishable in IEEE-754 float64!) + exact equality under strict '<'

Usage:
  python3 run_tamper_tests.py [candidate1.json candidate2.json ...]
"""

import copy
import json
import os
import subprocess
import sys
import tempfile

VERIFY_DIR = os.path.dirname(os.path.abspath(__file__))
V1_PATH = os.path.join(VERIFY_DIR, "verify_89c_py.py")
V2_PATH = os.path.join(VERIFY_DIR, "verify_89c_cpp")


def run_verifier(cmd, cert_path):
    cp = subprocess.run(cmd + ["--json", cert_path], capture_output=True, text=True, check=False)
    status = None
    err = None
    parsed = None
    try:
        parsed = json.loads(cp.stdout)
        status = parsed.get("status")
        err = parsed.get("error")
    except Exception:
        status = "PARSE_ERR"
        err = (cp.stdout + " " + cp.stderr).strip()
    return cp.returncode, status, err, parsed


def assert_both_fail(tmpdir, name, raw_json_text):
    path = os.path.join(tmpdir, f"{name}.json")
    with open(path, "w", encoding="utf-8") as f:
        f.write(raw_json_text)
    rc1, st1, err1, p1 = run_verifier([sys.executable, V1_PATH], path)
    rc2, st2, err2, p2 = run_verifier([V2_PATH], path)
    ok1 = (rc1 != 0 and st1 == "FAIL")
    ok2 = (rc2 != 0 and st2 == "FAIL")
    if not (ok1 and ok2):
        raise AssertionError(
            f"TAMPER ESCAPED [{name}]!\n"
            f"  V1: rc={rc1} status={st1} err={err1} parsed={p1}\n"
            f"  V2: rc={rc2} status={st2} err={err2} parsed={p2}"
        )
    msg1 = err1 or f"ineq_2m14={p1.get('ineq_factor_2m14')}, ineq_ub={p1.get('ineq_upper_bound')}"
    msg2 = err2 or f"ineq_2m14={p2.get('ineq_factor_2m14')}, ineq_ub={p2.get('ineq_upper_bound')}"
    print(f"  [PASS-REJECTED] {name}\n    V1: {msg1}\n    V2: {msg2}")


def assert_both_pass(tmpdir, name, raw_json_text):
    path = os.path.join(tmpdir, f"{name}.json")
    with open(path, "w", encoding="utf-8") as f:
        f.write(raw_json_text)
    rc1, st1, err1, p1 = run_verifier([sys.executable, V1_PATH], path)
    rc2, st2, err2, p2 = run_verifier([V2_PATH], path)
    if rc1 != 0 or st1 != "PASS" or rc2 != 0 or st2 != "PASS":
        raise AssertionError(
            f"BASELINE FAILED [{name}]!\n"
            f"  V1: rc={rc1} status={st1} err={err1}\n"
            f"  V2: rc={rc2} status={st2} err={err2}"
        )
    return p1, p2


def sub_float64_tighter_decimal(num, den, dp=25):
    """Return an exact decimal string strictly less than num/den by at most 10^-dp
    (far smaller than IEEE-754 float64 ULP ~ 10^-16 at scale ~1 or ~10^-20 at scale 4.5e-5).
    Specifically: take floor((num * 10^dp) / den); if exact (rem == 0), subtract 1.
    """
    scale = 10 ** dp
    q, rem = divmod(num * scale, den)
    if rem == 0:
        if q == 0:
            raise ValueError("Cannot tighten zero value below 0")
        q -= 1
    int_p, frac_p = divmod(q, scale)
    return f"{int_p}.{frac_p:0{dp}d}"


def run_suite_on_certificate(base_cert, suite_label, tmpdir):
    print(f"\n--- Tamper Suite on [{suite_label}] ---")
    # 0. Verify untampered baseline passes BOTH V1 and V2
    p1, p2 = assert_both_pass(tmpdir, f"{suite_label}_baseline", json.dumps(base_cert))
    assert p1["N_total"] == p2["N_total"] and p1["M_denom"] == p2["M_denom"]
    N_tot = int(p1["N_total"])
    M_den = int(p1["M_denom"])
    print(
        f"  [BASELINE PASS] V1==V2 exact ({p1['elapsed_ms']}ms / {p2['elapsed_ms']}ms) | "
        f"2^14*c6 = {p1['c6_x2p14_30dp_trunc'][:22]}..."
    )

    rep = base_cert["representation"]
    denom = base_cert["denom"]
    m = base_cert["m"]

    # Case 1a: Out-of-range > denom
    c1a = copy.deepcopy(base_cert)
    if rep == "cayley_xor":
        c1a["q"][0] = denom + 1
    else:
        c1a["W"][0][0] = denom + 1
    assert_both_fail(tmpdir, f"{suite_label}_case1a_gt_denom", json.dumps(c1a))

    # Case 1b: Out-of-range < 0
    c1b = copy.deepcopy(base_cert)
    if rep == "cayley_xor":
        c1b["q"][0] = -1
    else:
        c1b["W"][0][0] = -1
    assert_both_fail(tmpdir, f"{suite_label}_case1b_negative", json.dumps(c1b))

    # Case 2: Invalid block-symmetry / structure
    if rep == "cayley_xor" and base_cert.get("verified_bit_blocks"):
        # Find a block of size >= 2 and break symmetry at a single non-canonical z
        blk_ge2 = next((b for b in base_cert["verified_bit_blocks"] if len(b) >= 2), None)
        if blk_ge2 is not None:
            sb = sorted(blk_ge2)
            z_break = 1 << sb[1]  # weight 1 in this block, canonical is (1 << sb[0])
            c2a = copy.deepcopy(base_cert)
            orig = c2a["q"][z_break]
            c2a["q"][z_break] = (orig - 1) if orig > 0 else 1
            assert_both_fail(tmpdir, f"{suite_label}_case2a_broken_block_sym", json.dumps(c2a))

        # Case 2b: Invalid block partition (duplicate bit index)
        n = m.bit_length() - 1
        if n >= 2:
            c2b = copy.deepcopy(base_cert)
            c2b["verified_bit_blocks"] = [[0, 0]] + [[i] for i in range(2, n)]
            assert_both_fail(tmpdir, f"{suite_label}_case2b_invalid_partition", json.dumps(c2b))

    if rep == "cayley_xor":
        # Case 2c: Non-power-of-2 m
        c2c = copy.deepcopy(base_cert)
        c2c["m"] = 6
        c2c["q"] = [0, 1, 0, 1, 0, 1]
        c2c.pop("verified_bit_blocks", None)
        c2c.pop("n", None)
        assert_both_fail(tmpdir, f"{suite_label}_case2c_non_pow2_m", json.dumps(c2c))
    else:
        # Case 2d: Asymmetric matrix W
        if m >= 2:
            c2d = copy.deepcopy(base_cert)
            c2d["W"][0][1] = denom
            c2d["W"][1][0] = 0
            assert_both_fail(tmpdir, f"{suite_label}_case2d_asymmetric_W", json.dumps(c2d))

    # Case 3: Valid perturbation raising c_6 above claimed bound.
    # For large sparse Cayley graphons (e.g. m=1024), setting all entries to denom destroys
    # sparsity (s=1024 on every orbit). Instead, snap all fractional entries (0 < v < denom)
    # to denom (or if none exist and m > 32, set q[0] = denom / q[m-1] = denom), which is
    # 100% valid, preserves ANY verified_bit_blocks symmetry AND sparsity, while raising c_6
    # above the claimed upper bound. Fall back to all-denom for small m.
    c3 = copy.deepcopy(base_cert)
    if rep == "cayley_xor":
        has_frac = any(0 < v < denom for v in c3["q"])
        if has_frac and m > 32:
            c3["q"] = [denom if (0 < v < denom) else v for v in c3["q"]]
        else:
            c3["q"] = [denom] * m
    else:
        c3["W"] = [[denom] * m for _ in range(m)]
    assert_both_fail(tmpdir, f"{suite_label}_case3_valid_perturb_raises_c6", json.dumps(c3))

    # Case 4a: Metadata mismatch (m wrong)
    c4a = copy.deepcopy(base_cert)
    c4a["m"] = m * 2 if rep == "cayley_xor" else m + 1
    assert_both_fail(tmpdir, f"{suite_label}_case4a_m_mismatch", json.dumps(c4a))

    # Case 4b: Metadata mismatch (denom reduced below max entry, or denom=0)
    c4b = copy.deepcopy(base_cert)
    max_entry = max(c4b["q"]) if rep == "cayley_xor" else max(max(row) for row in c4b["W"])
    c4b["denom"] = max_entry - 1 if max_entry >= 2 else 0
    assert_both_fail(tmpdir, f"{suite_label}_case4b_denom_mismatch", json.dumps(c4b))

    # Case 4c: Duplicate JSON key
    raw_base = json.dumps(base_cert)
    raw_dup = raw_base[:-1] + ', "label": "duplicate_key_injection"}'
    assert_both_fail(tmpdir, f"{suite_label}_case4c_duplicate_json_key", raw_dup)

    # Case 4d: Boolean literal injection
    raw_bool = raw_base[:-1] + ', "tamper_flag": true}'
    assert_both_fail(tmpdir, f"{suite_label}_case4d_boolean_literal", raw_bool)

    # Case 4e: Float literal injection
    raw_float = raw_base[:-1] + ', "tamper_float": 1.0}'
    assert_both_fail(tmpdir, f"{suite_label}_case4e_float_literal", raw_float)

    # Case 5a: -1 ULP sub-float64 tightened claimed_factor_2m14_str (below exact 2^14*c6 by < 10^-25)
    c5a = copy.deepcopy(base_cert)
    c5a["claimed_factor_2m14_str"] = sub_float64_tighter_decimal(N_tot * 16384, M_den, dp=25)
    c5a["claimed_upper_bound_str"] = "1"
    c5a["claimed_relation"] = "<="
    assert_both_fail(tmpdir, f"{suite_label}_case5a_sub_f64_factor_2m14", json.dumps(c5a))

    # Case 5b: -1 ULP sub-float64 tightened claimed_upper_bound_str (below exact c6 by < 10^-30)
    c5b = copy.deepcopy(base_cert)
    c5b["claimed_factor_2m14_str"] = "16384"
    c5b["claimed_upper_bound_str"] = sub_float64_tighter_decimal(N_tot, M_den, dp=30)
    c5b["claimed_relation"] = "<="
    assert_both_fail(tmpdir, f"{suite_label}_case5b_sub_f64_upper_bound", json.dumps(c5b))


def main():
    if not os.path.exists(V2_PATH):
        print(f"ERROR: Compiled V2 binary not found at {V2_PATH}", file=sys.stderr)
        return 2

    print("=== Row 89c Mandatory 5-Case Tamper Test Suite (V1 + V2) ===")
    with tempfile.TemporaryDirectory() as tmpdir:
        # Built-in Case A: synthetic small cayley_xor with verified_bit_blocks [[0,1],[2]] (m=8)
        # Pick non-trivial weights so c_6 < 0.5
        q_small = []
        for z in range(8):
            w1 = bin(z & 0b011).count("1")
            w2 = bin(z & 0b100).count("1")
            tbl = {(0, 0): 100, (1, 0): 40, (2, 0): 0, (0, 1): 70, (1, 1): 20, (2, 1): 90}
            q_small.append(tbl[(w1, w2)])
        cert_cayley_small = {
            "type": "ramsey_k6_graphon",
            "label": "tamper_base_cayley_n3",
            "representation": "cayley_xor",
            "m": 8,
            "denom": 100,
            "q": q_small,
            "verified_bit_blocks": [[0, 1], [2]],
            "claimed_factor_2m14_str": "8000",
            "claimed_upper_bound_str": "0.5",
            "claimed_relation": "<",
        }
        run_suite_on_certificate(cert_cayley_small, "cayley_n3_blocks", tmpdir)

        # Built-in Case B: synthetic symmetric_matrix (m=4)
        cert_sym_small = {
            "type": "ramsey_k6_graphon",
            "label": "tamper_base_sym_m4",
            "representation": "symmetric_matrix",
            "m": 4,
            "denom": 10,
            "W": [
                [5, 2, 8, 5],
                [2, 5, 5, 8],
                [8, 5, 5, 2],
                [5, 8, 2, 5],
            ],
            "claimed_factor_2m14_str": "8000",
            "claimed_upper_bound_str": "0.5",
            "claimed_relation": "<",
        }
        run_suite_on_certificate(cert_sym_small, "sym_m4", tmpdir)

        # Built-in Case C: strict '<' vs '<=' boundary test on exact W=1/2 (c_6 = 2^-14 exact)
        print("\n--- Exact Strict-Inequality Boundary Test (W=1/2, c_6 = 2^-14 exact) ---")
        cert_eq_le = {
            "type": "ramsey_k6_graphon",
            "label": "exact_half_boundary",
            "representation": "cayley_xor",
            "m": 1,
            "denom": 2,
            "q": [1],
            "claimed_factor_2m14_str": "1",
            "claimed_upper_bound_str": "0.00006103515625",
            "claimed_relation": "<=",
        }
        assert_both_pass(tmpdir, "boundary_half_le", json.dumps(cert_eq_le))
        cert_eq_lt = copy.deepcopy(cert_eq_le)
        cert_eq_lt["claimed_relation"] = "<"
        assert_both_fail(tmpdir, "boundary_half_strict_lt", json.dumps(cert_eq_lt))

        # Run tamper suite on any candidate JSON paths passed on command line
        for cand_path in sys.argv[1:]:
            with open(cand_path, "r", encoding="utf-8") as f:
                cand_cert = json.load(f)
            base_name = os.path.splitext(os.path.basename(cand_path))[0]
            run_suite_on_certificate(cand_cert, base_name, tmpdir)

    print("\n=== ALL TAMPER TESTS PASSED (100% REJECTED BY BOTH V1 AND V2) ===")
    return 0


if __name__ == "__main__":
    sys.exit(main())
