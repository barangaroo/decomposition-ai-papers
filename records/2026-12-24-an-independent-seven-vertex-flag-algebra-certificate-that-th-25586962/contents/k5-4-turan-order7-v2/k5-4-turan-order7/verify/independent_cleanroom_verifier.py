#!/usr/bin/env python3
"""Independent Zero-Shared-Code Clean-Room Verifier for Order-7 Turan Density pi(K_5^(4)).

Verifies the exact integer Order-7 flag-algebra certificate `K54_turan_order7_certificate.json`
and standalone zero-float C++17 verifier `verify_k54_exact.cpp` via five independent stages:
  Stage 1: Static zero-float audit of C++17 source, fresh -Wall -Wextra -Werror build (no -lm), 0 libm symbols.
  Stage 2: Strict float-rejecting JSON schema validation and bound check (< Sidorenko/Markstrom 751/1020).
  Stage 3: Exhaustive from-scratch __int128 verification across all 122 canonical 6-graphs (27,449 raw)
           and all 3,908,438 canonical K_5^(4)-free 7-graphs (19,199,206,747 raw), verifying exact
           orbit-sum completeness, n_violators == 0, max_slack >= 0, and exact 2^7 parity-1/2 consistency.
  Stage 4: Zero-shared-code pure-Python literal 5,040-permutation fractions.Fraction cross-check on
           8 K_5^(4)-free 7-graphs (worst_mask + 3 random S_7 permutations + empty + single-edge +
           2-part parity + complete 4-partite), asserting exact zero discrepancy.
  Stage 5: Six adversarial mutation tests (every mutation must be rejected!).
"""
from __future__ import annotations

import itertools
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

FP_KEYWORDS = (
    "float", "double", "long double", "cmath", "math.h", "fenv", "cfenv",
    "float.h", "cfloat", "strtod", "strtof", "stod", "stof", "atof",
    "sqrt", "pow", "exp", "log", "sin", "cos", "fabs", "floor", "ceil", "round",
)
LIBM_SYMBOLS = (
    "sin", "cos", "tan", "exp", "log", "pow", "sqrt", "floor", "ceil", "round",
    "fabs", "fmod", "atan", "acos", "asin", "hypot", "fma",
)


def strip_cpp_comments_and_strings(src: str) -> str:
    out = []
    i, n = 0, len(src)
    while i < n:
        c = src[i]
        if c == "/" and i + 1 < n and src[i + 1] == "/":
            i += 2
            while i < n and src[i] != "\n":
                i += 1
        elif c == "/" and i + 1 < n and src[i + 1] == "*":
            i += 2
            while i + 1 < n and not (src[i] == "*" and src[i + 1] == "/"):
                i += 1
            i += 2
        elif c == '"':
            i += 1
            while i < n:
                if src[i] == "\\":
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append('""')
        elif c == "'":
            i += 1
            while i < n:
                if src[i] == "\\":
                    i += 2
                elif src[i] == "'":
                    i += 1
                    break
                else:
                    i += 1
            out.append("''")
        else:
            out.append(c)
            i += 1
    return "".join(out)


def static_zero_float_audit(cpp_path: Path) -> None:
    code = strip_cpp_comments_and_strings(cpp_path.read_text(encoding="utf-8"))
    for kw in FP_KEYWORDS:
        if re.search(rf"\b{re.escape(kw)}\b", code):
            raise AssertionError(f"Forbidden floating-point token '{kw}' found in {cpp_path.name}")
    if re.search(r"\b\d+\.\d+\b", code) or re.search(r"\b\d+[eE][+-]?\d+\b", code):
        raise AssertionError(f"Floating-point numeric literal found in {cpp_path.name}")


def compile_and_check_libm(cpp_path: Path, build_dir: Path) -> Path:
    bin_path = build_dir / "verify_k54_exact"
    cmd = [
        "clang++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror", "-pthread",
        str(cpp_path), "-o", str(bin_path),
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise AssertionError(f"Compilation failed:\n{res.stderr}")
    nm = subprocess.run(["nm", "-u", str(bin_path)], capture_output=True, text=True, check=True)
    for line in nm.stdout.splitlines():
        sym = line.strip().lstrip("_").split("$")[0]
        if sym in LIBM_SYMBOLS:
            raise AssertionError(f"Unexpected libm symbol '{sym}' imported in {bin_path.name}")
    return bin_path


def reject_float(s: str):
    raise ValueError(f"Floating-point literal '{s}' forbidden in exact certificate!")


def run_cpp_verifier(bin_path: Path, cert_path: Path, extra_args: list[str] | None = None):
    cmd = [str(bin_path), str(cert_path), "--threads", "12"] + (extra_args or [])
    res = subprocess.run(cmd, capture_output=True, text=True)
    kv = {}
    for line in res.stdout.splitlines():
        if "=" in line and not line.startswith("SPOT "):
            k, v = line.split("=", 1)
            kv[k.strip()] = v.strip()
    return res.returncode, kv, res.stdout + ("\n" + res.stderr if res.stderr else "")


class TextbookPurePythonK54Evaluator:
    """Zero-shared-code pure-Python textbook evaluator summing literally over all 5,040 permutations of [7]
    in exact Python arbitrary-precision integers / fractions.Fraction."""

    def __init__(self, cert: dict):
        self.S = int(cert["factor_scale"])
        self.S2 = self.S * self.S

        # 4-uniform edges on 5 and 7 vertices
        self.edges5 = list(itertools.combinations(range(5), 4))
        self.e5 = {}
        for idx, (a, b, c, d) in enumerate(self.edges5):
            for p in itertools.permutations((a, b, c, d)):
                self.e5[p] = idx

        self.edges7 = list(itertools.combinations(range(7), 4))
        self.e7 = {}
        for idx, (a, b, c, d) in enumerate(self.edges7):
            for p in itertools.permutations((a, b, c, d)):
                self.e7[p] = idx

        self.tris5 = list(itertools.combinations(range(5), 3))
        self.tri5 = {}
        for idx, (a, b, c) in enumerate(self.tris5):
            for p in itertools.permutations((a, b, c)):
                self.tri5[p] = idx

        # Canonical 5-vertex types: rep = (1<<t)-1 for t=0..4
        self.canon5_rep = [(1 << t) - 1 for t in range(5)]

        # Block 1: (3,5) flags (5 bits modulo swap of unlabelled vertices 3 <-> 4, forbidding mask 31)
        self.f35_idx = {}
        fc = 0
        for m in range(31):
            sw = (m & 0x1C) | ((m & 1) << 1) | ((m >> 1) & 1)
            cm = min(m, sw)
            if cm not in self.f35_idx:
                self.f35_idx[cm] = fc
                fc += 1
            self.f35_idx[m] = self.f35_idx[cm]
        assert fc == 23

        # Blocks 2..6: (5,6) flags for canonical types t=0..4
        self.f56_idx = [{} for _ in range(5)]
        self.dims = [2, 23]
        for t in range(5):
            rm = self.canon5_rep[t]
            forb = []
            for i in range(5):
                if (rm >> i) & 1:
                    S4 = set(self.edges5[i])
                    fm = 0
                    for j, tr in enumerate(self.tris5):
                        if set(tr).issubset(S4):
                            fm |= 1 << j
                    forb.append(fm)
            cnt = 0
            for x in range(1024):
                if not any((x & fm) == fm for fm in forb):
                    self.f56_idx[t][x] = cnt
                    cnt += 1
            self.dims.append(cnt)
        assert self.dims == [2, 23, 1024, 960, 904, 854, 809]

        # Build exact integer Gram matrices Q_b = sum_r u_r u_r^T
        self.Q = [[[0] * d for _ in range(d)] for d in self.dims]
        for fac in cert["psd_factors"]:
            b = int(fac["block"])
            u = [int(x) for x in fac["vec"]]
            assert 0 <= b < 7 and len(u) == self.dims[b]
            Qb = self.Q[b]
            nz = [(i, ui) for i, ui in enumerate(u) if ui != 0]
            for i, ui in nz:
                row = Qb[i]
                for j, uj in nz:
                    row[j] += ui * uj

    def eval_textbook_5040(self, m7: int) -> Fraction:
        """Literal sum over all 7! = 5,040 permutations p of [7] of:
            1[p[0..3] edge] + Q0[f_A, f_B] + Q1[f_A, f_B] + sum_t 1[H[p[0..4]] == sigma_t] Q_{2+t}[f_5, f_6]
        divided by 5,040 * S^2 (exact Fraction!).
        """
        e7 = self.e7
        Q0, Q1 = self.Q[0], self.Q[1]
        Q56 = self.Q[2:]
        f35 = self.f35_idx
        f56 = self.f56_idx
        c5_rep = self.canon5_rep
        tris5 = self.tris5
        pop5 = [bin(x).count("1") for x in range(32)]

        # Precompute 4-edge lookup table
        has4 = [0] * (7 ** 4)
        for idx, (a, b, c, d) in enumerate(self.edges7):
            if (m7 >> idx) & 1:
                for p in itertools.permutations((a, b, c, d)):
                    has4[((p[0] * 7 + p[1]) * 7 + p[2]) * 7 + p[3]] = 1

        sum_edge = 0
        sum_q = 0
        for p in itertools.permutations(range(7)):
            p0, p1, p2, p3, p4, p5, p6 = p
            # Edge density term
            e0123 = has4[((p0 * 7 + p1) * 7 + p2) * 7 + p3]
            sum_edge += e0123

            # Block 0: (1,4), root p0, A={p1,p2,p3}, B={p4,p5,p6}
            fa0 = e0123
            fb0 = has4[((p0 * 7 + p4) * 7 + p5) * 7 + p6]
            sum_q += Q0[fa0][fb0]

            # Block 1: (3,5), roots (p0,p1,p2), A={p3,p4}, B={p5,p6}
            mA = (
                e0123
                | (has4[((p0 * 7 + p1) * 7 + p2) * 7 + p4] << 1)
                | (has4[((p0 * 7 + p1) * 7 + p3) * 7 + p4] << 2)
                | (has4[((p0 * 7 + p2) * 7 + p3) * 7 + p4] << 3)
                | (has4[((p1 * 7 + p2) * 7 + p3) * 7 + p4] << 4)
            )
            mB = (
                has4[((p0 * 7 + p1) * 7 + p2) * 7 + p5]
                | (has4[((p0 * 7 + p1) * 7 + p2) * 7 + p6] << 1)
                | (has4[((p0 * 7 + p1) * 7 + p5) * 7 + p6] << 2)
                | (has4[((p0 * 7 + p2) * 7 + p5) * 7 + p6] << 3)
                | (has4[((p1 * 7 + p2) * 7 + p5) * 7 + p6] << 4)
            )
            sum_q += Q1[f35[mA]][f35[mB]]

            # Blocks 2..6: (5,6), roots (p0,p1,p2,p3,p4), x=p5, y=p6
            # Induces canonical rep sigma_t iff m5 == (1<<t)-1!
            t = pop5[mA]
            if mA == c5_rep[t]:
                ex = 0
                ey = 0
                for j, (i0, i1, i2) in enumerate(tris5):
                    base = ((p[i0] * 7 + p[i1]) * 7 + p[i2]) * 7
                    if has4[base + p5]:
                        ex |= 1 << j
                    if has4[base + p6]:
                        ey |= 1 << j
                sum_q += Q56[t][f56[t][ex]][f56[t][ey]]

        return Fraction(sum_edge * self.S2 + sum_q, 5040 * self.S2)


def permute_mask7(m7: int, perm: tuple[int, ...], edges7, e7) -> int:
    out = 0
    for idx, (a, b, c, d) in enumerate(edges7):
        if (m7 >> idx) & 1:
            out |= 1 << e7[(perm[a], perm[b], perm[c], perm[d])]
    return out


def main() -> int:
    t0 = time.time()
    here = Path(__file__).resolve().parent
    cert_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (here / "K54_turan_order7_certificate.json")
    cpp_path = Path(sys.argv[2]) if len(sys.argv) > 2 else (here / "verify_k54_exact.cpp")

    print("=== INDEPENDENT CLEAN-ROOM VERIFIER FOR ORDER-7 pi(K_5^(4)) ===")
    print(f"Certificate: {cert_path.name}")
    print(f"C++17 Core:  {cpp_path.name}")

    # Stage 1: Static zero-float audit + fresh compilation + zero-libm check
    static_zero_float_audit(cpp_path)
    build_dir = Path(tempfile.mkdtemp(prefix="k54_verify_"))
    try:
        bin_path = compile_and_check_libm(cpp_path, build_dir)
        print("[PASS] Stage 1: Static zero-float audit + -Wall -Wextra -Werror build + 0 libm symbols")

        # Stage 2: Strict integer-only JSON schema audit
        cert = json.loads(cert_path.read_text(encoding="utf-8"), parse_float=reject_float)
        b_num = int(cert["bound_num"])
        b_den = int(cert["bound_den"])
        S = int(cert["factor_scale"])
        comb_denom = int(cert["comb_denom"])
        assert int(cert["order"]) == 7 and b_num > 0 and b_den > 0 and S > 0 and comb_denom == 2520
        assert Fraction(b_num, b_den) < Fraction(751, 1020), "Bound does not improve Sidorenko/Markstrom 751/1020!"
        dims = [2, 23, 1024, 960, 904, 854, 809]
        for fac in cert["psd_factors"]:
            b = fac["block"]
            assert isinstance(b, int) and 0 <= b < 7
            assert isinstance(fac["vec"], list) and len(fac["vec"]) == dims[b]
            assert all(isinstance(v, int) for v in fac["vec"])
        print(f"[PASS] Stage 2: Strict integer-only JSON schema (bound = {b_num}/{b_den} = {b_num/b_den:.8f} "
              f"< 751/1020, {len(cert['psd_factors'])} integer PSD factors across 7 blocks)")

        # Stage 3: Exhaustive from-scratch zero-float __int128 verification
        rc, kv, raw_out = run_cpp_verifier(bin_path, cert_path)
        assert rc == 0 and kv.get("STATUS") == "PASS", f"Exhaustive verification failed:\n{raw_out}"
        assert int(kv["canon6_count"]) == 122 and int(kv["raw6_count"]) == 27449
        assert int(kv["canon7_count"]) == 3908438 and int(kv["raw7_count"]) == 19199206747
        assert int(kv["orbit_sum7"]) == 19199206747
        assert int(kv["n_violators"]) == 0 and int(kv["max_slack_int"]) >= 0
        assert int(kv["parity_half_sum_128"]) >= 0
        worst_mask = int(kv["worst_mask"])
        max_phi_int = int(kv["max_phi_int"])
        exact_ratio = Fraction(max_phi_int, 2520 * S * S)
        assert exact_ratio <= Fraction(b_num, b_den)
        print(f"[PASS] Stage 3: Exhaustive __int128 scan across all 3,908,438 canonical 7-graphs "
              f"(19,199,206,747 raw, orbit_sum exact; enum={kv['enum_ms']}ms, scan={kv['scan_ms']}ms)")
        print(f"       n_violators=0, max_phi_int={max_phi_int}, min_phi_int={kv['min_phi_int']}, "
              f"worst_mask={worst_mask}, max_slack_int={kv['max_slack_int']}, "
              f"parity_half_sum_128={kv['parity_half_sum_128']} (>= 0)")

        # Stage 4: Zero-shared-code pure-Python 5,040-permutation Fraction cross-check on 8 7-graphs
        ev = TextbookPurePythonK54Evaluator(cert)
        rng = random.Random(20261204)
        test_masks = [worst_mask]
        for _ in range(3):
            perm = list(range(7))
            rng.shuffle(perm)
            test_masks.append(permute_mask7(worst_mask, tuple(perm), ev.edges7, ev.e7))
        test_masks.append(0)  # empty
        test_masks.append(1)  # single edge
        # 2-part parity {1,3} graph (parts {0,1,2} vs {3,4,5,6})
        par_m = 0
        for idx, (a, b, c, d) in enumerate(ev.edges7):
            cnt = (a < 3) + (b < 3) + (c < 3) + (d < 3)
            if cnt in (1, 3):
                par_m |= 1 << idx
        test_masks.append(par_m)
        # Complete 4-partite 7-graph (parts {0,1}, {2,3}, {4,5}, {6})
        part = [0, 0, 1, 1, 2, 2, 3]
        fp_m = 0
        for idx, (a, b, c, d) in enumerate(ev.edges7):
            if len({part[a], part[b], part[c], part[d]}) == 4:
                fp_m |= 1 << idx
        test_masks.append(fp_m)

        spot_args = []
        for m in test_masks:
            spot_args += ["--spot", str(m)]
        rc_s, _, spot_out = run_cpp_verifier(bin_path, cert_path, spot_args)
        assert rc_s == 0, f"Spot check failed:\n{spot_out}"
        spot_lines = [ln for ln in spot_out.splitlines() if ln.startswith("SPOT ")]
        assert len(spot_lines) == len(test_masks)

        for idx_m, (m, ln) in enumerate(zip(test_masks, spot_lines)):
            parts = dict(tok.split("=") for tok in ln.split()[1:])
            cpp_val = Fraction(int(parts["phi_int"]), 2520 * S * S)
            py_val = ev.eval_textbook_5040(m)
            assert cpp_val == py_val, f"Mismatch on test {idx_m} mask={m}: cpp={cpp_val} vs py={py_val}"
            if idx_m < 4:
                assert int(parts["phi_int"]) == max_phi_int, "S_7 invariance broken!"
            assert cpp_val <= Fraction(b_num, b_den)
        print("[PASS] Stage 4: Pure-Python 5,040-permutation Fraction cross-check on 8 7-graphs "
              "(incl. worst_mask + 3 S_7 permutations + empty + single-edge + parity-1/2 + 4-partite): 0 discrepancy")

        # Stage 5: Six adversarial mutation tests (every mutation MUST be rejected!)
        def test_mutation(name: str, mut_text: str):
            mpath = build_dir / f"mut_{name}.json"
            mpath.write_text(mut_text)
            rc_m, kv_m, out_m = run_cpp_verifier(bin_path, mpath)
            assert rc_m != 0, f"Adversarial mutation {name} UNEXPECTEDLY PASSED!\n{out_m}"
            print(f"       [MUTATION REJECTED] {name}: rc={rc_m}, viol={kv_m.get('n_violators', 'REJECTED')}, "
                  f"status={kv_m.get('STATUS', 'PARSE/CHECK_FAIL')}")

        # M1: Giraud 11/16 lower bound (impossible!)
        m1 = json.loads(json.dumps(cert))
        m1["bound_num"], m1["bound_den"] = 11, 16
        test_mutation("M1_giraud_11_16", json.dumps(m1, separators=(",", ":")))

        # M2: Exact sharpness check (bound_num - 1)
        m2 = json.loads(json.dumps(cert))
        m2["bound_num"] = b_num - 1
        test_mutation("M2_sharp_minus_1", json.dumps(m2, separators=(",", ":")))

        # M3: Drop dominant (5,6) PSD block
        m3 = json.loads(json.dumps(cert))
        blk_norm = {}
        for fac in m3["psd_factors"]:
            if fac["block"] >= 2:
                blk_norm[fac["block"]] = blk_norm.get(fac["block"], 0) + sum(v * v for v in fac["vec"])
        dom_b = max(blk_norm, key=blk_norm.get)
        m3["psd_factors"] = [fac for fac in m3["psd_factors"] if fac["block"] != dom_b]
        test_mutation(f"M3_drop_56_block_{dom_b}", json.dumps(m3, separators=(",", ":")))

        # M4: Drop block (3,5) completely
        m4 = json.loads(json.dumps(cert))
        m4["psd_factors"] = [fac for fac in m4["psd_factors"] if fac["block"] != 1]
        test_mutation("M4_drop_35_block", json.dumps(m4, separators=(",", ":")))

        # M5: Corrupt largest-norm PSD factor entry
        m5 = json.loads(json.dumps(cert))
        best_i = max(range(len(m5["psd_factors"])), key=lambda i: sum(v * v for v in m5["psd_factors"][i]["vec"]))
        m5["psd_factors"][best_i]["vec"][0] += 5 * S
        test_mutation("M5_corrupt_psd_factor", json.dumps(m5, separators=(",", ":")))

        # M6: Inject floating-point literal into certificate JSON (must fail strict integer parser!)
        m6_txt = cert_path.read_text(encoding="utf-8").replace(f'"bound_num":{b_num}', f'"bound_num":{b_num}.0', 1)
        test_mutation("M6_inject_float_literal", m6_txt)

        print("[PASS] Stage 5: All 6/6 adversarial mutations rejected")
        print(f"\nALL VERIFICATION CHECKS PASSED in {time.time() - t0:.2f}s: "
              f"pi(K_5^(4)) <= {b_num}/{b_den} = {b_num/b_den:.8f}")
        return 0
    finally:
        shutil.rmtree(build_dir, ignore_errors=True)


if __name__ == "__main__":
    raise SystemExit(main())
