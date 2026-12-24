#!/usr/bin/env python3
"""Independent 10-case adversarial tamper suite + worst_mask S_7 isomorphism + exact arithmetic checks for K_5^(4)."""
import itertools
import json
import math
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

# Packaging change (2026-12-04): hard-coded absolute paths replaced by paths relative to this file.
# Usage: python3 cleanroom_tamper_k54.py <path to compiled cleanroom_verify_k54 binary>
import sys
HERE = Path(__file__).resolve().parent
CERT_PATH = HERE.parent / "data" / "K54_turan_order7_certificate.json"
CLEAN_BIN = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE / "cleanroom_verify_k54"
REL_CPP = HERE / "verify_k54_exact.cpp"


def check_iso_4graph(m1: int, m2: int) -> bool:
    edges = list(itertools.combinations(range(7), 4))
    e7 = {p: idx for idx, e in enumerate(edges) for p in itertools.permutations(e)}
    b1 = [i for i in range(35) if (m1 >> i) & 1]
    if len(b1) != bin(m2).count("1"):
        return False
    for p in itertools.permutations(range(7)):
        nm = 0
        for i in b1:
            a, b, c, d = edges[i]
            nm |= 1 << e7[(p[a], p[b], p[c], p[d])]
        if nm == m2:
            return True
    return False


def main() -> int:
    # Exact arithmetic checks
    max_phi = 1761177179900458
    denom = 2520 * (10**12)
    f_exact = Fraction(max_phi, denom)
    print(f"exact fraction = {f_exact.numerator}/{f_exact.denominator} (gcd={math.gcd(max_phi, denom)})")
    assert f_exact == Fraction(880588589950229, 1260000000000000)
    assert f_exact < Fraction(698880, 1000000) == Fraction(2184, 3125)
    assert 1 - Fraction(2184, 3125) == Fraction(941, 3125)
    diff_sid = Fraction(751, 1020) - Fraction(2184, 3125)
    print(f"margin vs Sidorenko 751/1020: {diff_sid} = {float(diff_sid):.8f}")
    print(f"margin vs exact:              {float(Fraction(751, 1020) - f_exact):.8f}")

    # S_7 isomorphism check for worst_mask (29778432840 vs 31909139272)
    iso = check_iso_4graph(29778432840, 31909139272)
    print(f"worst_mask S_7 isomorphism (29778432840 vs 31909139272): {iso}")
    assert iso, "worst_mask NOT S_7-isomorphic!"

    with tempfile.TemporaryDirectory(prefix="k54_tamper_") as td:
        tdir = Path(td)
        rel_bin = tdir / "verify_k54_exact"
        res = subprocess.run(
            ["clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread", str(REL_CPP), "-o", str(rel_bin)],
            capture_output=True, text=True,
        )
        assert res.returncode == 0, res.stderr

        cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))

        def wr_raw(name: str, text: str) -> Path:
            p = tdir / f"{name}.json"
            p.write_text(text, encoding="utf-8")
            return p

        def wr_obj(name: str, obj: dict) -> Path:
            return wr_raw(name, json.dumps(obj, separators=(",", ":")))

        cases: list[tuple[str, Path]] = []

        # T1: Exact sharpness -1 on 6-digit rational (698879/1000000)
        c = json.loads(json.dumps(cert)); c["bound_num"] = 698879
        cases.append(("T1_sharp_698879", wr_obj("t1", c)))

        # T2: Exact sharpness -1 on unrounded numerator (880588589950228 / 1260000000000000)
        c = json.loads(json.dumps(cert)); c["bound_num"] = 880588589950228; c["bound_den"] = 1260000000000000
        cases.append(("T2_exact_unrounded_m1", wr_obj("t2", c)))

        # T3: Giraud 11/16
        c = json.loads(json.dumps(cert)); c["bound_num"] = 11; c["bound_den"] = 16
        cases.append(("T3_giraud_11_16", wr_obj("t3", c)))

        # T4: Float literal in bound_num
        raw = CERT_PATH.read_text(encoding="utf-8").replace('"bound_num":698880', '"bound_num":698880.0', 1)
        assert "698880.0" in raw
        cases.append(("T4_float_bound_num", wr_raw("t4", raw)))

        # T5: Float literal in vec
        raw2 = CERT_PATH.read_text(encoding="utf-8").replace('"vec":[', '"vec":[1e2,', 1)
        assert "1e2," in raw2
        cases.append(("T5_float_sci_in_vec", wr_raw("t5", raw2)))

        # T6: Drop block 0 (1,4) or block 1 (3,5) -> test drop block 1
        c = json.loads(json.dumps(cert)); c["psd_factors"] = [f for f in c["psd_factors"] if f["block"] != 1]
        cases.append(("T6_drop_block1_35", wr_obj("t6", c)))

        # T7: Drop block 6 ((5,6)_e4, the last block)
        c = json.loads(json.dumps(cert)); c["psd_factors"] = [f for f in c["psd_factors"] if f["block"] != 6]
        cases.append(("T7_drop_block6_56e4", wr_obj("t7", c)))

        # T8: Corrupt very last PSD factor (block 6)
        c = json.loads(json.dumps(cert)); c["psd_factors"][-1]["vec"][-1] += 2000000
        cases.append(("T8_corrupt_last_entry", wr_obj("t8", c)))

        # T9: Truncated factor vector
        c = json.loads(json.dumps(cert)); c["psd_factors"][-1]["vec"].pop()
        cases.append(("T9_truncated_vec", wr_obj("t9", c)))

        # T10: Wrong comb_denom = 5040
        c = json.loads(json.dumps(cert)); c["comb_denom"] = 5040
        cases.append(("T10_wrong_comb_denom", wr_obj("t10", c)))

        print("\nRunning 10 adversarial tampers against BOTH verifiers:")
        all_ok = True
        for name, path in cases:
            r_rel = subprocess.run([str(rel_bin), str(path), "--threads", "12"], capture_output=True, text=True)
            r_cln = subprocess.run([str(CLEAN_BIN), str(path), "--threads", "12", "--skip-bruteforce"], capture_output=True, text=True)
            ok = (r_rel.returncode != 0) and (r_cln.returncode != 0)
            if not ok:
                all_ok = False
            v_rel = next((ln.split("=")[1] for ln in r_rel.stdout.splitlines() if ln.startswith("n_violators=")), "REJECTED")
            v_cln = next((ln.split("=")[1] for ln in r_cln.stdout.splitlines() if ln.startswith("n_violators=")), "REJECTED")
            print(f"  [{'PASS' if ok else 'FAIL'}] {name:24s} | release_rc={r_rel.returncode} (viol={v_rel}) | cleanroom_rc={r_cln.returncode} (viol={v_cln})")

        assert all_ok, "One or more tampers unexpectedly passed!"
        print("\nALL 10/10 ADVERSARIAL TAMPERS REJECTED BY BOTH VERIFIERS!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
