#!/usr/bin/env python3
"""
Independent zero-sieve brute-force Python cross-checker & mutation tester
for extensions/ext4b_full_sums/full_2_r_r.

Refuses python -O (assertions must be active).
"""

import math
import os
import re
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Refusing to run under python -O (assertions must be active).")

DIR = Path(__file__).resolve().parent
BIN = Path(os.environ.get("FULL_2_R_R_BIN", str(DIR / "full_2_r_r")))


def is_rfull(n: int, r: int) -> bool:
    if n <= 0:
        return False
    if n == 1:
        return True
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            if e < r:
                return False
        d += 1 if d == 2 else 2
    # Remaining prime factor n > 1 has exponent 1 < r
    return n == 1


def gen_rfull_py(r: int, limit: int) -> list:
    # Independent prime-power DFS
    max_p = int(round(limit ** (1.0 / r))) + 2
    while pow(max_p, r) >= limit:
        max_p -= 1
    sieve = bytearray(b"\x01") * (max_p + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(max_p ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i : max_p + 1 : i] = b"\x00" * ((max_p - i * i) // i + 1)
    primes = [i for i, v in enumerate(sieve) if v]
    out = []

    def dfs(idx: int, cur: int):
        out.append(cur)
        for i in range(idx, len(primes)):
            p = primes[i]
            pr = pow(p, r)
            if cur > (limit - 1) // pr:
                break
            val = cur * pr
            while True:
                dfs(i + 1, val)
                if val > (limit - 1) // p:
                    break
                val *= p

    dfs(0, 1)
    out.sort()
    return out


def brute_2_r_r(r: int, H: int):
    limit = 1 << H
    S = gen_rfull_py(r, limit)
    hits = set()
    n = len(S)
    for i in range(n):
        x = S[i]
        for j in range(i, n):
            y = S[j]
            if math.gcd(x, y) != 1:
                continue
            if x + y < limit and is_rfull(x + y, 2):
                hits.add((x, y, x + y))
            if y > x and is_rfull(y - x, 2):
                d = y - x
                hits.add((min(x, d), max(x, d), y))
    return len(S), sorted(hits, key=lambda t: (t[2], t[0], t[1]))


def run_cpp(r: int, H: int, A0: int, B0: int, As: int, Bs: int):
    p = subprocess.run(
        [str(BIN), "search", str(r), str(H), str(A0), str(B0), str(As), str(Bs), "4"],
        capture_output=True,
        text=True,
        check=True,
    )
    out = p.stdout
    m = re.search(r"\|F_\d+\|=(\d+)", out)
    assert m, f"Parse fail: {out}"
    sz = int(m.group(1))
    hits = []
    for line in out.splitlines():
        mh = re.match(r"\s*HIT:\s*(\d+)\s*\+\s*(\d+)\s*=\s*(\d+)", line)
        if mh:
            hits.append((int(mh.group(1)), int(mh.group(2)), int(mh.group(3))))
    return sz, hits


def main():
    assert BIN.exists(), f"Missing binary {BIN}"

    # 1. Exact brute-force match on r=3 H=18 (including 8+1323=1331 with a=7, b=3!)
    #    Test BOTH split thresholds (As=2, Bs=2 -> forces Pass 3/4) and direct (As=16, Bs=16)!
    sz3, exp3 = brute_2_r_r(3, 18)
    assert (8, 1323, 1331) in exp3 and (1, 8, 9) in exp3
    for (As, Bs) in [(2, 2), (4, 3), (16, 16)]:
        csz, chits = run_cpp(3, 18, 16, 16, As, Bs)
        assert csz == sz3, f"Size mismatch: {csz} vs {sz3}"
        assert chits == exp3, f"Hit mismatch for As={As}, Bs={Bs}: {set(chits)^set(exp3)}"
    print(f"[crosscheck] r=3 H=18 exact match ({len(exp3)} primitive hits across 3 threshold splits)")

    # 2. Exact brute-force match on r=4 H=24
    sz4, exp4 = brute_2_r_r(4, 24)
    for (As, Bs) in [(2, 2), (10, 8)]:
        csz, chits = run_cpp(4, 24, 32, 32, As, Bs)
        assert csz == sz4
        assert chits == exp4, f"r=4 H=24 mismatch: {set(chits)^set(exp4)}"
    print(f"[crosscheck] r=4 H=24 exact match ({len(exp4)} primitive hits)")

    # 3. Exact brute-force match on r=5 H=32 and r=6 H=38
    sz5, exp5 = brute_2_r_r(5, 32)
    csz5, chits5 = run_cpp(5, 32, 128, 128, 4, 3)
    assert csz5 == sz5 and chits5 == exp5
    print(f"[crosscheck] r=5 H=32 exact match ({len(exp5)} primitive hits)")

    sz6, exp6 = brute_2_r_r(6, 30)
    csz6, chits6 = run_cpp(6, 30, 64, 64, 4, 3)
    assert csz6 == sz6 and chits6 == exp6
    print(f"[crosscheck] r=6 H=30 exact match ({len(exp6)} primitive hits)")

    # 4. Exact cardinality check at r=7 H=60 and r=7 H=95
    assert len(gen_rfull_py(7, 1 << 60)) == 6355
    assert len(gen_rfull_py(7, 1 << 95)) == 358436
    print("[crosscheck] Independent |F_7(2^60)|=6355 and |F_7(2^95)|=358436 VERIFIED EXACT")

    # 5. Mutation test: insufficient (A0, B0) cover MUST abort (nonzero exit)!
    bad = subprocess.run(
        [str(BIN), "search", "7", "60", "100", "100", "10", "5", "4"],
        capture_output=True,
        text=True,
    )
    assert bad.returncode != 0, "MUTATION FAIL: insufficient A0^2 * B0^3 < 2^H did not abort!"
    print("[crosscheck] Mutation test (A0^2 * B0^3 < 2^H rejection) PASSED")
    print("ALL EXT4B CROSS-CHECKS PASSED")


if __name__ == "__main__":
    main()
