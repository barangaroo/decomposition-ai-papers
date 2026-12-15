#!/usr/bin/env python3
"""Independent brute-force Python cross-checker and boundary validator for k11_sieve.

Refuses `python -O` so assertions cannot be stripped.
Verifies:
  1. Exact solution-set match and exact eff_pairs match between independent Python
     brute-force enumeration and `./k11_sieve scan` on:
       - k = 5, z in [1, 35]
       - k = 7, z in [1, 120] (exact hits: 2213459^2 + 1414^3 = 65^7 and 15312283^2 + 9262^3 = 113^7)
       - k = 9, z in [1, 15]  (exact hit:  13^2 + 7^3 = 2^9)
       - k = 11, z in [1, 15] (0 hits)
  2. Exact `eff_pairs` boundary verification across all four CRT levels (LV5, LV7, LV9, LV10)
     and across the 128-bit overflow boundary z = 3183 (128-bit) -> z = 3184 (129-bit)
     up to z = 6135 (139-bit).
  3. Subprocess check that `python3 -O crosscheck_k11.py` exits nonzero.
"""
if not __debug__:
    raise RuntimeError("crosscheck_k11.py must not be run with -O (assertions disabled)")

import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.environ.get("K11_SIEVE_BIN", os.path.join(HERE, "k11_sieve"))


def max_y_cube_lt(n: int) -> int:
    """Exact largest integer y >= 0 such that y^3 < n."""
    if n <= 1:
        return 0
    # Exact integer cube root via binary search
    lo, hi = 0, 1
    while hi ** 3 < n:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid ** 3 < n:
            lo = mid
        else:
            hi = mid
    assert lo ** 3 < n <= (lo + 1) ** 3
    return lo


def brute_force_scan(k: int, z_lo: int, z_hi: int):
    """Independent exact Python brute-force enumeration of x^2 + y^3 = z^k (x,y,z>0, gcd(y,z)=1)."""
    sols = []
    eff_pairs = 0
    for z in range(z_lo, z_hi + 1):
        zk = z ** k
        y_hi = max_y_cube_lt(zk)
        eff_pairs += y_hi
        for y in range(1, y_hi + 1):
            if math.gcd(y, z) != 1:
                continue
            rem = zk - y ** 3
            x = math.isqrt(rem)
            if x > 0 and x * x == rem:
                sols.append((z, y, x, k))
    sols.sort()
    return eff_pairs, sols


def run_cpp_scan(k: int, z_lo: int, z_hi: int, threads: int = 4):
    cmd = [BIN, "scan", str(k), str(z_lo), str(z_hi), str(threads)]
    out = subprocess.check_output(cmd, text=True)
    m = re.search(
        r"mode=k(\d+)_pos z=\[(\d+),(\d+)\] eff_pairs=(\d+) crt_steps=(\d+) exact=(\d+) sols=(\d+)",
        out,
    )
    assert m is not None, f"Unexpected k11_sieve output:\n{out}"
    assert int(m.group(1)) == k
    assert int(m.group(2)) == z_lo
    assert int(m.group(3)) == z_hi
    eff_pairs = int(m.group(4))
    n_sols = int(m.group(7))
    sols = []
    for sm in re.finditer(r"SOL:\s*(\d+)\^2\s*\+\s*(\d+)\^3\s*=\s*(\d+)\^(\d+)", out):
        x, y, z, kk = int(sm.group(1)), int(sm.group(2)), int(sm.group(3)), int(sm.group(4))
        assert x > 0 and y > 0 and z > 0 and kk == k
        assert x * x + y ** 3 == z ** k
        assert math.gcd(y, z) == 1
        sols.append((z, y, x, kk))
    sols.sort()
    assert len(sols) == n_sols
    return eff_pairs, sols


def main():
    assert os.path.isfile(BIN), f"Binary not found: {BIN}"

    # 1. Exhaustive brute-force cross-checks on small ranges
    cases = [
        (5, 1, 35, None),
        (7, 1, 120, [(65, 1414, 2213459, 7), (113, 9262, 15312283, 7)]),
        (9, 1, 15, [(2, 7, 13, 9)]),
        (11, 1, 15, []),
    ]
    for k, zlo, zhi, expected_sols in cases:
        py_eff, py_sols = brute_force_scan(k, zlo, zhi)
        cpp_eff, cpp_sols = run_cpp_scan(k, zlo, zhi, threads=4)
        assert py_eff == cpp_eff, f"eff_pairs mismatch for k={k} [{zlo},{zhi}]: {py_eff} vs {cpp_eff}"
        assert py_sols == cpp_sols, f"sols mismatch for k={k} [{zlo},{zhi}]: {py_sols} vs {cpp_sols}"
        if expected_sols is not None:
            assert cpp_sols == expected_sols, f"expected sols mismatch for k={k}: {cpp_sols} vs {expected_sols}"
        print(f"[PASS] brute-force match k={k} z=[{zlo},{zhi}]: eff_pairs={cpp_eff}, sols={len(cpp_sols)}")

    # 2. Exact eff_pairs & 128-bit overflow boundary checks across all 4 CRT levels
    boundary_zs = [
        ("LV5", 100),
        ("LV7", 200),
        ("LV9", 900),
        ("LV10", 2200),
        ("LV10_u128_max", 3183),   # 3183^11 < 2^128
        ("LV10_u256_min", 3184),   # 3184^11 > 2^128
        ("LV10_5040", 5040),       # Theorem D reduced cutoff (136-bit)
        ("LV10_6135", 6135),       # baseline Theorem C(1) cutoff (139-bit)
    ]
    assert (3183 ** 11).bit_length() == 128
    assert (3184 ** 11).bit_length() == 129
    assert (6135 ** 11).bit_length() == 139

    for label, z in boundary_zs:
        py_eff = max_y_cube_lt(z ** 11)
        cpp_eff, cpp_sols = run_cpp_scan(11, z, z, threads=18)
        assert py_eff == cpp_eff, f"eff_pairs mismatch at {label} z={z}: {py_eff} vs {cpp_eff}"
        assert cpp_sols == [], f"Unexpected hit at k=11 z={z}: {cpp_sols}"
        print(f"[PASS] boundary {label} (z={z}, bits={(z**11).bit_length()}): eff_pairs={cpp_eff}, sols=0")

    # 3. Verify python -O refusal
    if "--no-opt-test" not in sys.argv:
        r = subprocess.run(
            [sys.executable, "-O", os.path.abspath(__file__), "--no-opt-test"],
            capture_output=True,
            text=True,
        )
        assert r.returncode != 0, "Expected nonzero exit under python -O"
        print("[PASS] python -O refusal verified")

    print("[ALL PASS] crosscheck_k11.py")


if __name__ == "__main__":
    main()
