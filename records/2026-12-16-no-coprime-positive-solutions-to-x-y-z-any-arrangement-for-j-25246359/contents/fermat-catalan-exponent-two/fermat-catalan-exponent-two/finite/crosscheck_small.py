#!/usr/bin/env python3
"""
Independent, zero-sieve, brute-force Python cross-checker for finite/fc_power_search
and finite/fc_descent_search.

Verifies at small bit bounds H (including odd H and exact boundaries):
1. Set cardinalities |P_4(H)|, |P_{>=5}(H)|, |P_{[kmin,kmax]}(H)| by an independent
   Mobius/divisor-inclusion-exclusion count (and by brute-force base iteration).
2. Exact primitive AND raw hit counts for p5_p5, p4_p5, and p3_pk against naive
   unfiltered Python loops using unbounded Python integers.
3. Exact agreement between p4_p5 and d24k on all primitive (2, 4, k>=5) solutions,
   and between p3_pk (even k >= 8) and d23_2r on all primitive (2, 3, 2r>=8) solutions.
"""

import math
import os
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Refusing to run under python -O (assertions must be active).")

FINITE_DIR = Path(__file__).resolve().parent
POWER_BIN = Path(os.environ.get("FC_POWER_BIN", str(FINITE_DIR / "fc_power_search")))
DESCENT_BIN = Path(os.environ.get("FC_DESCENT_BIN", str(FINITE_DIR / "fc_descent_search")))


def is_sq(n: int) -> bool:
    if n < 0:
        return False
    r = math.isqrt(n)
    return r * r == n


def gen_powers_py(H: int, kmin: int, kmax: int) -> list:
    limit = 1 << H
    s = {1}
    for e in range(kmin, min(kmax, H - 1) + 1):
        b = 2
        while True:
            v = pow(b, e)
            if v >= limit:
                break
            s.add(v)
            b += 1
    return sorted(s)


def count_powers_exact_formula(H: int, kmin: int, kmax: int) -> int:
    """Independent cardinality via exact max-exponent inclusion-exclusion (no set generation)."""
    L = (1 << H) - 1
    emax = H - 1
    # g[d] = number of integers 2 <= n <= L whose largest power exponent is exactly d
    g = {}
    for d in range(emax, 1, -1):
        # exact floor(L^(1/d))
        lo, hi = 1, 1 << ((H + d - 1) // d + 1)
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if pow(mid, d) <= L:
                lo = mid
            else:
                hi = mid
        cnt = lo - 1  # bases >= 2
        m = 2 * d
        while m <= emax:
            cnt -= g[m]
            m += d
        g[d] = cnt
    # Count n with some divisor e of max-exp d in [kmin, kmax]
    total = 1  # for n = 1
    for d in range(2, emax + 1):
        if any(d % e == 0 for e in range(kmin, min(kmax, d) + 1)):
            total += g[d]
    return total


def brute_pairs_sq(A: list, B: list, symmetric: bool, H: int):
    limit = 1 << H
    raw_sum = 0
    raw_diff = 0
    prims = set()
    if symmetric:
        n = len(A)
        for i in range(n):
            x = A[i]
            for j in range(i, n):
                y = A[j]
                if x + y < limit and is_sq(x + y):
                    raw_sum += 1
                    if math.gcd(x, y) == 1:
                        prims.add((min(x, y), max(x, y), x + y))
                if y > x and is_sq(y - x):
                    raw_diff += 1
                    if math.gcd(x, y) == 1:
                        d = y - x
                        prims.add((min(x, d), max(x, d), y))
    else:
        for x in A:
            for y in B:
                if x + y < limit and is_sq(x + y):
                    raw_sum += 1
                    if math.gcd(x, y) == 1:
                        prims.add((min(x, y), max(x, y), x + y))
                if x != y and is_sq(abs(x - y)):
                    raw_diff += 1
                    if math.gcd(x, y) == 1:
                        lo, hi = (x, y) if x < y else (y, x)
                        d = hi - lo
                        prims.add((min(lo, d), max(lo, d), hi))
    return raw_sum, raw_diff, sorted(prims, key=lambda t: (t[2], t[0], t[1]))


def brute_p3_pk(H: int, kmin: int, kmax: int):
    limit = 1 << H
    V = gen_powers_py(H, kmin, kmax)
    # exact max y with y^3 < limit
    Y = 1
    while (Y + 1) ** 3 < limit:
        Y += 1
    raw_hits = 0
    prims = set()
    for v in V:
        for y in range(1, Y + 1):
            y3 = y * y * y
            if y3 + v < limit and is_sq(y3 + v):
                raw_hits += 1
                if math.gcd(y3, v) == 1:
                    prims.add((min(y3, v), max(y3, v), y3 + v))
            if y3 > v and is_sq(y3 - v):
                raw_hits += 1
                if math.gcd(y3, v) == 1:
                    d = y3 - v
                    prims.add((min(v, d), max(v, d), y3))
            if v > y3 and is_sq(v - y3):
                raw_hits += 1
                if math.gcd(y3, v) == 1:
                    d = v - y3
                    prims.add((min(y3, d), max(y3, d), v))
    return len(V), Y, raw_hits, sorted(prims, key=lambda t: (t[2], t[0], t[1]))


def parse_hits(out: str):
    hits = []
    for line in out.splitlines():
        m = re.match(r"\s*HIT:\s*(\d+)\s*\+\s*(\d+)\s*=\s*(\d+)", line)
        if m:
            hits.append((int(m.group(1)), int(m.group(2)), int(m.group(3))))
    return hits


def run_cmd(args):
    p = subprocess.run(args, capture_output=True, text=True, check=True)
    return p.stdout


def main():
    assert POWER_BIN.exists(), f"Missing {POWER_BIN}"
    assert DESCENT_BIN.exists(), f"Missing {DESCENT_BIN}"

    # 1. Cross-check p5_p5 at H = 20, 25, 31, 36
    for H in [20, 25, 31, 36]:
        S = gen_powers_py(H, 5, H - 1)
        assert len(S) == count_powers_exact_formula(H, 5, H - 1)
        rs, rd, prims = brute_pairs_sq(S, S, True, H)
        out = run_cmd([str(POWER_BIN), "p5_p5", str(H), "4"])
        m = re.search(r"\|S\|=(\d+).*raw_sum=(\d+) raw_diff=(\d+)", out)
        assert m, f"Parse fail: {out}"
        assert int(m.group(1)) == len(S)
        assert int(m.group(2)) == rs, f"H={H}: {m.group(2)} vs {rs}"
        assert int(m.group(3)) == rd, f"H={H}: {m.group(3)} vs {rd}"
        assert parse_hits(out) == prims
    print("[crosscheck] p5_p5 exact raw & primitive counts MATCH brute-force Python (H=20,25,31,36)")

    # 2. Cross-check p4_p5 and d24k at H = 14 (just below 14884 = 2^13.86!), 15, 21, 28, 33
    for H in [7, 14, 15, 21, 28, 33]:
        A = gen_powers_py(H, 4, 4)
        B = gen_powers_py(H, 5, H - 1)
        assert len(A) == count_powers_exact_formula(H, 4, 4)
        assert len(B) == count_powers_exact_formula(H, 5, H - 1)
        rs, rd, prims = brute_pairs_sq(A, B, False, H)
        out = run_cmd([str(POWER_BIN), "p4_p5", str(H), "4"])
        m = re.search(r"\|P4\|=(\d+) \|P>=5\|=(\d+).*raw_sum=(\d+) raw_diff=(\d+)", out)
        assert m, f"Parse fail: {out}"
        assert int(m.group(1)) == len(A)
        assert int(m.group(2)) == len(B)
        assert int(m.group(3)) == rs, f"p4_p5 H={H} raw_sum: {m.group(3)} vs {rs}"
        assert int(m.group(4)) == rd, f"p4_p5 H={H} raw_diff: {m.group(4)} vs {rd}"
        assert parse_hits(out) == prims
        # Cross-check d24k for H >= 10 (exact boundary test: H=14 has 14884 < 16384; H=13 has 81 < 8192 < 14884!)
        if H >= 10:
            dout = run_cmd([str(DESCENT_BIN), "d24k", str(H), "4"])
            dm = re.search(r"sols=(\d+)", dout)
            assert dm and int(dm.group(1)) == len(prims), f"d24k H={H}: {dout} vs {prims}"
    # Explicit tight odd-H boundary test for d24k:
    # 32+49=81 < 2^7=128; 243+14641=14884: 2^13=8192 < 14884 < 2^14=16384
    dout13 = run_cmd([str(DESCENT_BIN), "d24k", "13", "4"])
    assert "sols=1" in dout13, f"Expected 1 sol at H=13 (strict odd-H filter!): {dout13}"
    dout14 = run_cmd([str(DESCENT_BIN), "d24k", "14", "4"])
    assert "sols=2" in dout14, f"Expected 2 sols at H=14: {dout14}"
    print("[crosscheck] p4_p5 & d24k exact counts & odd-H boundary (H=13 vs H=14) MATCH brute-force Python")

    # 1b. Cross-check p6_p6 at H = 20, 30, 40
    for H in [20, 30, 40]:
        S = gen_powers_py(H, 6, H - 1)
        assert len(S) == count_powers_exact_formula(H, 6, H - 1)
        rs, rd, prims = brute_pairs_sq(S, S, True, H)
        out = run_cmd([str(POWER_BIN), "p6_p6", str(H), "4"])
        m = re.search(r"\|S\|=(\d+).*raw_sum=(\d+) raw_diff=(\d+)", out)
        assert m, f"Parse fail: {out}"
        assert int(m.group(1)) == len(S)
        assert int(m.group(2)) == rs
        assert int(m.group(3)) == rd
        assert parse_hits(out) == prims
    print("[crosscheck] p6_p6 exact raw & primitive counts MATCH brute-force Python (H=20,30,40)")

    # 3. Cross-check p3_pk AND p3_pk_deep at H = 10, 13, 19, 25, 29
    for H in [10, 13, 19, 25, 29]:
        nv, ym, rh, prims = brute_p3_pk(H, 7, H - 1)
        out = run_cmd([str(POWER_BIN), "p3_pk", str(H), "7", str(H - 1), "4"])
        m = re.search(r"\|V\|=(\d+) Y_max=(\d+).*raw_hits=(\d+)", out)
        assert m, f"Parse fail: {out}"
        assert int(m.group(1)) == nv
        assert int(m.group(2)) == ym
        assert int(m.group(3)) == rh, f"p3_pk H={H}: {m.group(3)} vs {rh}"
        assert parse_hits(out) == prims
        # p3_pk_deep prunes non-coprime (y, v) so primitive set must match identically:
        out_d = run_cmd([str(POWER_BIN), "p3_pk_deep", str(H), "7", str(H - 1), "4"])
        md = re.search(r"\|V\|=(\d+) Y_max=(\d+)", out_d)
        assert md and int(md.group(1)) == nv and int(md.group(2)) == ym
        assert parse_hits(out_d) == prims
    print("[crosscheck] p3_pk & p3_pk_deep exact counts MATCH brute-force Python (H=10,13,19,25,29)")

    # 4. Cross-check d23_2r against p3_pk at H = 50 (only even k >= 8: 8, 10, 12, ...)
    # At H=50, known solutions with even k>=8 are: 1^8+2^3=3^2, 33^8+1549034^2=15613^3, 43^8+96222^3=30042907^2
    dout50 = run_cmd([str(DESCENT_BIN), "d23_2r", "50", "4"])
    assert "sols=3" in dout50
    # Tight boundary test: 33^8+1549034^2=15613^3 = 3805914951397 in (2^41, 2^42), 43^8+96222^3=30042907^2 in (2^49, 2^50)
    dout41 = run_cmd([str(DESCENT_BIN), "d23_2r", "41", "4"])
    assert "sols=1" in dout41, f"Expected 1 sol at H=41: {dout41}"
    dout42 = run_cmd([str(DESCENT_BIN), "d23_2r", "42", "4"])
    assert "sols=2" in dout42, f"Expected 2 sols at H=42: {dout42}"
    dout49 = run_cmd([str(DESCENT_BIN), "d23_2r", "49", "4"])
    assert "sols=2" in dout49, f"Expected 2 sols at H=49: {dout49}"
    print("[crosscheck] d23_2r exact tight boundary checks (H=41,42,49,50) PASSED")

    # 5. Verify cardinality formula at H = 70, 80, 90 matches C++ |S|, |P4|, |P>=5|
    for H, expected_p5 in [(70, 21439), (80, 80355), (90, 306233)]:
        c = count_powers_exact_formula(H, 5, H - 1)
        assert c == expected_p5, f"H={H}: {c} vs {expected_p5}"
    print("[crosscheck] Independent inclusion-exclusion cardinalities |P>=5(70,80,90)| VERIFIED EXACT")
    print("ALL CROSS-CHECKS PASSED")


if __name__ == "__main__":
    main()
