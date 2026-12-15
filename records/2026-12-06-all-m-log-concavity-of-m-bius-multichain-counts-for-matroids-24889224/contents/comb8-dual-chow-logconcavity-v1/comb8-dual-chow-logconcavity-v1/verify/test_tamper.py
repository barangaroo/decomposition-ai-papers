#!/usr/bin/env python3
"""
Adversarial Tamper & Mutation Test Harness for Dual Chow Flow Verifiers.
Every mutation MUST cause BOTH `verify_py.py` AND the compiled clean-room
C++17 verifier `verify_cpp` to EXIT NON-ZERO (FAIL).
"""

import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERTS_DIR = ROOT / "data" / "certs"
PY_VERIFIER = ROOT / "verify" / "verify_py.py"
CPP_BIN = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("verify_cpp")


def run_both(cert_path, expect_pass):
    p_py = subprocess.run(
        [sys.executable, str(PY_VERIFIER), "--single-flow", str(cert_path)],
        capture_output=True,
        text=True,
    )
    p_cpp = subprocess.run(
        [str(CPP_BIN), "--single-flow", str(cert_path)],
        capture_output=True,
        text=True,
    )
    py_ok = (p_py.returncode == 0)
    cpp_ok = (p_cpp.returncode == 0)
    if expect_pass:
        if not (py_ok and cpp_ok):
            raise AssertionError(
                f"Baseline expected PASS on {cert_path}, got py={py_ok}, cpp={cpp_ok}\n"
                f"py stderr: {p_py.stderr}\ncpp stderr: {p_cpp.stderr}"
            )
    else:
        if py_ok or cpp_ok:
            raise AssertionError(
                f"TAMPER ESCAPED on {cert_path}! py_ok={py_ok}, cpp_ok={cpp_ok}\n"
                f"py out: {p_py.stdout} {p_py.stderr}\ncpp out: {p_cpp.stdout} {p_cpp.stderr}"
            )
    return (p_py.stderr.strip().splitlines()[-1] if p_py.stderr.strip() else ""), (
        p_cpp.stderr.strip().splitlines()[-1] if p_cpp.stderr.strip() else ""
    )


def main():
    assert CPP_BIN.exists(), f"Compiled C++ verifier missing at {CPP_BIN}"
    base_cert = CERTS_DIR / "flow_r6_m2.txt"
    base_lines = base_cert.read_text().splitlines()
    r, m, A, B, E, nz = map(int, base_lines[0].split())

    # Also test a rank-8 certificate baseline & tamper!
    r8_cert = CERTS_DIR / "flow_r8_m2.txt"
    r8_lines = r8_cert.read_text().splitlines()

    with tempfile.TemporaryDirectory() as td:
        td = Path(td)

        # 0. Sanity baseline: unmodified certs MUST PASS both verifiers!
        run_both(base_cert, expect_pass=True)
        run_both(r8_cert, expect_pass=True)
        print("[PASS] Baseline unmodified certificates (r=6, m=2 and r=8, m=2) accepted by both verifiers.")

        # Mutation 1: Decrement a single positive flow by 1 (breaks tight residual conservation!)
        # Find a vertex whose residual is 0 (a negative-weight vertex u with w_u < 0):
        # Every edge out of a negative-weight vertex is tight if we drop all edges or drop flow on a tight edge.
        # In our Dinic flow, EVERY negative node has exact residual 0, so reducing ANY outgoing edge from a
        # negative node by 1 (or simply reducing the first edge with flow >= 1 on a negative node) breaks res[u] = -1!
        # Let's pick an edge whose tail u has negative weight (in r=6, m=2, d <= 3 has w_d < 0, and perm 0 is id with d=0!).
        mut1_lines = list(base_lines)
        u0, v0, f0 = map(int, mut1_lines[1].split())
        mut1_lines[1] = f"{u0} {v0} {f0 - 1}"
        p1 = td / "mut1_dec_flow.txt"
        p1.write_text("\n".join(mut1_lines) + "\n")
        e_py, e_cpp = run_both(p1, expect_pass=False)
        print(f"[CAUGHT] Mutation 1 (decrement single edge flow by 1): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 2: Flip a single cover edge direction (v, u) -> violates right weak-Bruhat orientation!
        mut2_lines = list(base_lines)
        mut2_lines[1] = f"{v0} {u0} {f0}"
        p2 = td / "mut2_flip_edge.txt"
        p2.write_text("\n".join(mut2_lines) + "\n")
        e_py, e_cpp = run_both(p2, expect_pass=False)
        print(f"[CAUGHT] Mutation 2 (flip single cover edge direction): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 3: Negative flow on an edge!
        mut3_lines = list(base_lines)
        mut3_lines[1] = f"{u0} {v0} {-1}"
        p3 = td / "mut3_neg_flow.txt"
        p3.write_text("\n".join(mut3_lines) + "\n")
        e_py, e_cpp = run_both(p3, expect_pass=False)
        print(f"[CAUGHT] Mutation 3 (negative flow weight): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 4: Duplicate edge (split flow across duplicate entry)!
        mut4_lines = list(base_lines)
        mut4_lines[0] = f"{r} {m} {A} {B} {E} {nz + 1}"
        mut4_lines[1] = f"{u0} {v0} {f0 - 1}"
        mut4_lines.append(f"{u0} {v0} 1")
        p4 = td / "mut4_dup_edge.txt"
        p4.write_text("\n".join(mut4_lines) + "\n")
        e_py, e_cpp = run_both(p4, expect_pass=False)
        print(f"[CAUGHT] Mutation 4 (duplicate cover edge): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 5: Non-cover jump edge (swap two non-adjacent positions, e.g. u=0 -> v=N-1)!
        mut5_lines = list(base_lines)
        mut5_lines[1] = f"0 719 {f0}"
        p5 = td / "mut5_noncover_edge.txt"
        p5.write_text("\n".join(mut5_lines) + "\n")
        e_py, e_cpp = run_both(p5, expect_pass=False)
        print(f"[CAUGHT] Mutation 5 (non-cover jump edge 0 -> 719): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 6: Falsify AM-GM ratio 4*B*E <= A^2 (set E = 1 so 4*B*E < A^2)!
        mut6_lines = list(base_lines)
        mut6_lines[0] = f"{r} {m} {A} {B} 1 {nz}"
        p6 = td / "mut6_bad_amgm.txt"
        p6.write_text("\n".join(mut6_lines) + "\n")
        e_py, e_cpp = run_both(p6, expect_pass=False)
        print(f"[CAUGHT] Mutation 6 (AM-GM 4*B*E <= A^2): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 7: Tighten E on r=8, m=2 past sharp optimum (+10000)!
        r8, m8, A8, B8, E8, nz8 = map(int, r8_lines[0].split())
        mut7_lines = list(r8_lines)
        mut7_lines[0] = f"{r8} {m8} {A8} {B8} {E8 + 10000} {nz8}"
        p7 = td / "mut7_tighten_r8.txt"
        p7.write_text("\n".join(mut7_lines) + "\n")
        e_py, e_cpp = run_both(p7, expect_pass=False)
        print(f"[CAUGHT] Mutation 7 (tighten E on r=8, m=2): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 8: Drop one edge from r=8, m=2 (mismatch + conservation fail)!
        mut8_lines = list(r8_lines[:-1])
        mut8_lines[0] = f"{r8} {m8} {A8} {B8} {E8} {nz8 - 1}"
        p8 = td / "mut8_drop_edge_r8.txt"
        p8.write_text("\n".join(mut8_lines) + "\n")
        e_py, e_cpp = run_both(p8, expect_pass=False)
        print(f"[CAUGHT] Mutation 8 (drop single edge on r=8, m=2): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 9: Append trailing partial edge tokens ("999 888") after valid edges!
        mut9_lines = list(base_lines) + ["999 888"]
        p9 = td / "mut9_trailing_partial.txt"
        p9.write_text("\n".join(mut9_lines) + "\n")
        e_py, e_cpp = run_both(p9, expect_pass=False)
        print(f"[CAUGHT] Mutation 9 (trailing partial edge '999 888'): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 10: 32-bit integer wraparound on vertex index (u + 2^32)!
        mut10_lines = list(base_lines)
        mut10_lines[1] = f"{u0 + (1 << 32)} {v0} {f0}"
        p10 = td / "mut10_u32_wrap.txt"
        p10.write_text("\n".join(mut10_lines) + "\n")
        e_py, e_cpp = run_both(p10, expect_pass=False)
        print(f"[CAUGHT] Mutation 10 (32-bit narrowing wraparound u+2^32): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 11: 128-bit integer wraparound on flow value (f + 2^128)!
        mut11_lines = list(base_lines)
        mut11_lines[1] = f"{u0} {v0} {f0 + (1 << 128)}"
        p11 = td / "mut11_i128_wrap.txt"
        p11.write_text("\n".join(mut11_lines) + "\n")
        e_py, e_cpp = run_both(p11, expect_pass=False)
        print(f"[CAUGHT] Mutation 11 (128-bit overflow wraparound f+2^128): py={e_py!r} | cpp={e_cpp!r}")

        # Mutation 12: Large-m overflow exploit on A * binom(m+d, r) (0-edge impossible cert)!
        p12 = td / "mut12_wd_overflow.txt"
        p12.write_text("5 1000000 30625719278 30625719278 30625719278 0\n")
        e_py, e_cpp = run_both(p12, expect_pass=False)
        print(f"[CAUGHT] Mutation 12 (large-m wd[d] i128 overflow exploit): py={e_py!r} | cpp={e_cpp!r}")

    print("\nALL 12 ADVERSARIAL TAMPER MUTATIONS CAUGHT BY BOTH INDEPENDENT VERIFIERS (12/12).")


if __name__ == "__main__":
    main()
