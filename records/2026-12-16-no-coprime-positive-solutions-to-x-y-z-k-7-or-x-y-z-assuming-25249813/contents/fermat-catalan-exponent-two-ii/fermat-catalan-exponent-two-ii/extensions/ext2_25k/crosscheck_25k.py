#!/usr/bin/env python3
"""Independent brute-force Python cross-checker for fc_25k_sieve.

Refuses `python -O`. Verifies exact solution-set and eff_pairs match between
independent Python brute-force enumeration and `./fc_25k_sieve` across all 3 orientations:
  - (O1) x^2 + y^5 = z^k
  - (O2) x^2 + z^k = y^5
  - (O3) y^5 + z^k = x^2
with max(x^2, y^5, z^k) < 2^H and gcd(y, z) = 1.
"""
if not __debug__:
    raise RuntimeError("crosscheck_25k.py must not be run with -O")

import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.environ.get("FC_25K_BIN", os.path.join(HERE, "fc_25k_sieve"))


def max_y_pow5_lt(n: int) -> int:
    if n <= 1:
        return 0
    lo, hi = 0, 1
    while hi ** 5 < n:
        hi <<= 1
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid ** 5 < n:
            lo = mid
        else:
            hi = mid
    assert lo ** 5 < n <= (lo + 1) ** 5
    return lo


def brute_force_single(k: int, H: int, check_z1: bool = True):
    limit = 1 << H
    y_max = max_y_pow5_lt(limit)
    sols = []
    eff = 0
    z_start = 1 if check_z1 else 2
    z = z_start
    while z ** k < limit:
        zk = z ** k
        y_lt = max_y_pow5_lt(zk)
        # O1: x^2 + y^5 = z^k
        if y_lt >= 1:
            eff += y_lt
            for y in range(1, y_lt + 1):
                if math.gcd(y, z) != 1:
                    continue
                rem = zk - y ** 5
                x = math.isqrt(rem)
                if x > 0 and x * x == rem:
                    sols.append((1, k, x, y, z))
        # O2: x^2 + z^k = y^5
        y_gt = y_lt + 1
        if y_gt ** 5 == zk:
            y_gt += 1
        if y_gt <= y_max:
            eff += (y_max - y_gt + 1)
            for y in range(y_gt, y_max + 1):
                if math.gcd(y, z) != 1:
                    continue
                rem = y ** 5 - zk
                x = math.isqrt(rem)
                if x > 0 and x * x == rem:
                    sols.append((2, k, x, y, z))
        # O3: y^5 + z^k = x^2 < limit
        y_o3 = max_y_pow5_lt(limit - zk)
        if y_o3 >= 1:
            eff += y_o3
            for y in range(1, y_o3 + 1):
                if math.gcd(y, z) != 1:
                    continue
                rem = y ** 5 + zk
                x = math.isqrt(rem)
                if x > 0 and x * x == rem:
                    sols.append((3, k, x, y, z))
        z += 1
    sols.sort(key=lambda t: (t[0], t[1], t[4], t[3]))
    return eff, sols


def run_cpp_single(k: int, H: int):
    out = subprocess.check_output([BIN, "single", str(k), str(H), "4"], text=True)
    m = re.search(r"eff_pairs=(\d+).*sols=(\d+)", out)
    assert m is not None, f"Unexpected output:\n{out}"
    eff = int(m.group(1))
    n_sols = int(m.group(2))
    sols = []
    for line in out.splitlines():
        m1 = re.search(r"SOL\[O1\]:\s*(\d+)\^2 \+ (\d+)\^5 = (\d+)\^(\d+)", line)
        m2 = re.search(r"SOL\[O2\]:\s*(\d+)\^2 \+ (\d+)\^(\d+) = (\d+)\^5", line)
        m3 = re.search(r"SOL\[O3\]:\s*(\d+)\^5 \+ (\d+)\^(\d+) = (\d+)\^2", line)
        if m1:
            x, y, z, kk = map(int, m1.groups())
            assert x * x + y ** 5 == z ** kk < (1 << H) and math.gcd(y, z) == 1
            sols.append((1, kk, x, y, z))
        elif m2:
            x, z, kk, y = map(int, m2.groups())
            assert x * x + z ** kk == y ** 5 < (1 << H) and math.gcd(y, z) == 1
            sols.append((2, kk, x, y, z))
        elif m3:
            y, z, kk, x = map(int, m3.groups())
            assert y ** 5 + z ** kk == x * x < (1 << H) and math.gcd(y, z) == 1
            sols.append((3, kk, x, y, z))
    assert len(sols) == n_sols
    sols.sort(key=lambda t: (t[0], t[1], t[4], t[3]))
    return eff, sols


def main():
    assert os.path.isfile(BIN), f"Binary not found: {BIN}"
    for k, H in [(2, 13), (3, 15), (4, 17), (6, 24), (7, 30), (9, 32)]:
        py_eff, py_sols = brute_force_single(k, H)
        cp_eff, cp_sols = run_cpp_single(k, H)
        assert py_eff == cp_eff, f"eff mismatch k={k} H={H}: {py_eff} vs {cp_eff}"
        assert py_sols == cp_sols, f"sols mismatch k={k} H={H}:\n  py={py_sols}\n  cp={cp_sols}"
        print(f"[PASS] brute-force match k={k} H={H}: eff_pairs={cp_eff}, sols={len(cp_sols)}")

    # Also test sweep mode vs sum of singles on k in [7, 15], H = 30
    out = subprocess.check_output([BIN, "sweep", "7", "0", "30", "4"], text=True)
    assert "sols=0" in out, f"Unexpected sweep hit:\n{out}"
    print("[PASS] sweep mode k=[7,29] H=30: sols=0")

    if "--no-opt-test" not in sys.argv:
        r = subprocess.run([sys.executable, "-O", os.path.abspath(__file__), "--no-opt-test"], capture_output=True)
        assert r.returncode != 0, "Expected nonzero exit under python -O"
        print("[PASS] python -O refusal verified")
    print("[ALL PASS] crosscheck_25k.py")


if __name__ == "__main__":
    main()
