#!/usr/bin/env python3
"""Independent brute-force Python cross-checker for twists_23_search.

Refuses `python -O`. Verifies exact match against independent Python brute force for:
  - minus mode (x^2 - 2^a 3^b = z^k, 2^a 3^b <= z^k < 2^H, gcd(2^a 3^b, z) = 1)
  - plus  mode (x^2 + 2^a 3^b = z^k, 2^a 3^b <= z^k < 2^H, gcd(2^a 3^b, z) = 1)
  - both  mode on k in [3, 18], H = 18
  - k in [13, 0], H = 50 (0 hits)
  - python -O refusal.
"""
if not __debug__:
    raise RuntimeError("crosscheck_twists.py must not be run with -O")

import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.environ.get("TWISTS_BIN", os.path.join(HERE, "twists_23_search"))


def brute_force(mode: str, k_lo: int, k_hi: int, H: int):
    limit = 1 << H
    if k_hi == 0:
        k_hi = H - 1
    smooth = []
    a = 0
    while (1 << a) < limit:
        b = 0
        while (1 << a) * (3 ** b) < limit:
            smooth.append(((1 << a) * (3 ** b), a, b))
            b += 1
        a += 1
    smooth.sort()
    sols = []
    for k in range(k_lo, k_hi + 1):
        z = 2
        while z ** k < limit:
            zk = z ** k
            for val, aa, bb in smooth:
                if val > zk:
                    break
                if (aa > 0 and z % 2 == 0) or (bb > 0 and z % 3 == 0):
                    continue
                if mode in ("minus", "both"):
                    cand = zk + val
                    x = math.isqrt(cand)
                    if x > 0 and x * x == cand:
                        sols.append((-1, x, aa, bb, z, k))
                if mode in ("plus", "both") and val < zk:
                    cand = zk - val
                    x = math.isqrt(cand)
                    if x > 0 and x * x == cand:
                        sols.append((+1, x, aa, bb, z, k))
            z += 1
    sols.sort(key=lambda t: (t[0], t[5], t[4], t[2], t[3]))
    return sols


def run_cpp(mode: str, k_lo: int, k_hi: int, H: int):
    out = subprocess.check_output([BIN, "scan", mode, str(k_lo), str(k_hi), str(H)], text=True)
    m = re.search(r"sols=(\d+)", out)
    assert m is not None, f"Unexpected output:\n{out}"
    n_sols = int(m.group(1))
    sols = []
    for sm in re.finditer(r"SOL:\s*(\d+)\^2\s*([+-])\s*2\^(\d+)\*3\^(\d+)\s*=\s*(\d+)\^(\d+)", out):
        x = int(sm.group(1))
        sign = -1 if sm.group(2) == "-" else +1
        a, b, z, k = int(sm.group(3)), int(sm.group(4)), int(sm.group(5)), int(sm.group(6))
        val = (1 << a) * (3 ** b)
        assert val <= z ** k < (1 << H)
        assert math.gcd(val, z) == 1
        assert x * x + sign * val == z ** k
        sols.append((sign, x, a, b, z, k))
    assert len(sols) == n_sols
    sols.sort(key=lambda t: (t[0], t[5], t[4], t[2], t[3]))
    return sols


def main():
    assert os.path.isfile(BIN), f"Binary not found: {BIN}"
    for mode, klo, khi, H in [
        ("minus", 3, 18, 18),
        ("plus", 3, 18, 18),
        ("both", 3, 0, 18),
        ("both", 13, 0, 50),
    ]:
        py = brute_force(mode, klo, khi, H)
        cp = run_cpp(mode, klo, khi, H)
        assert py == cp, f"Mismatch for {mode} k=[{klo},{khi}] H={H}:\n  py={py}\n  cp={cp}"
        print(f"[PASS] brute-force match {mode} k=[{klo},{khi}] H={H}: sols={len(cp)}")

    if "--no-opt-test" not in sys.argv:
        r = subprocess.run([sys.executable, "-O", os.path.abspath(__file__), "--no-opt-test"], capture_output=True)
        assert r.returncode != 0, "Expected nonzero exit under python -O"
        print("[PASS] python -O refusal verified")
    print("[ALL PASS] crosscheck_twists.py")


if __name__ == "__main__":
    main()
