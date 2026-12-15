#!/usr/bin/env python3
"""Brute-force Python cross-check of nf_power_search on small heights: modes beal and flt in Z[i],
Z[sqrt(-2)], Z[omega] and Z[(1+sqrt(-7))/2]. (The catalan mode is checked by stress.py against
catalan_indep.py.) Refuses `python -O` and verifies that refusal.
"""
if not __debug__:
    raise RuntimeError("crosscheck_qi.py must not be run with -O")

import math
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(HERE, "nf_power_search")


def norm(ring, a, b):
    if ring == "qi":
        return a * a + b * b
    if ring == "q2":
        return a * a + 2 * b * b
    if ring == "q3":
        return a * a + a * b + b * b
    return a * a + a * b + 2 * b * b


def mul(ring, x, y):
    a, b = x
    c, d = y
    if ring == "qi":
        return (a * c - b * d, a * d + b * c)
    if ring == "q2":
        return (a * c - 2 * b * d, a * d + b * c)
    if ring == "q3":
        return (a * c - b * d, a * d + b * c + b * d)
    return (a * c - 2 * b * d, a * d + b * c + b * d)


def qpow(ring, x, e):
    r = (1, 0)
    b = x
    while e > 0:
        if e & 1:
            r = mul(ring, r, b)
        e >>= 1
        if e > 0:
            b = mul(ring, b, b)
    return r


def units(ring):
    if ring == "qi":
        return [(1, 0), (0, 1), (-1, 0), (0, -1)]
    if ring in ("q2", "q7"):
        return [(1, 0), (-1, 0)]
    return [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def canon(ring, x):
    a, b = x
    if a == 0 and b == 0:
        return (0, 0)
    for u in units(ring):
        r = mul(ring, x, u)
        if ring in ("q2", "q7"):
            if r[0] > 0 or (r[0] == 0 and r[1] > 0):
                return r
        else:
            if r[0] > 0 and r[1] >= 0:
                return r
    raise AssertionError(f"canon failed for {ring} {x}")


def coprime(ring, x, y):
    while y != (0, 0):
        D = norm(ring, y[0], y[1])
        if ring == "qi":
            P = x[0] * y[0] + x[1] * y[1]
            Q = x[1] * y[0] - x[0] * y[1]
        elif ring == "q2":
            P = x[0] * y[0] + 2 * x[1] * y[1]
            Q = x[1] * y[0] - x[0] * y[1]
        elif ring == "q3":
            P = x[0] * (y[0] + y[1]) + x[1] * y[1]
            Q = x[1] * y[0] - x[0] * y[1]
        else:
            P = x[0] * (y[0] + y[1]) + 2 * x[1] * y[1]
            Q = x[1] * y[0] - x[0] * y[1]
        fa = P // D
        fb = Q // D
        best_rem = None
        best_nr = None
        for da in (0, 1):
            for db in (0, 1):
                p = mul(ring, (fa + da, fb + db), y)
                rem = (x[0] - p[0], x[1] - p[1])
                nr = norm(ring, *rem)
                if best_nr is None or nr < best_nr:
                    best_nr = nr
                    best_rem = rem
        assert best_nr < D
        x, y = y, best_rem
    return norm(ring, *x) == 1


def brute_powers(ring, k_lo, k_hi, H_N):
    limit = 1 << H_N
    val_to_base = {(1, 0): (1, 0)}
    for k in range(k_lo, k_hi + 1):
        M = 0
        while (M + 1) ** k < limit:
            M += 1
        if M < 2:
            break
        bound = math.isqrt(M) + 2
        for a in range(-bound, bound + 1):
            for b in range(-bound, bound + 1):
                nw = norm(ring, a, b)
                if 2 <= nw <= M:
                    v = canon(ring, qpow(ring, (a, b), k))
                    if v not in val_to_base:
                        val_to_base[v] = canon(ring, (a, b))
    return val_to_base


def brute_beal(ring, k_lo, k_hi, H_N):
    P = brute_powers(ring, k_lo, k_hi, H_N)
    vals = sorted(P.keys(), key=lambda v: (norm(ring, *v), v))
    uset = units(ring)
    hits = set()
    for i, A in enumerate(vals):
        for j in range(i, len(vals)):
            B = vals[j]
            for u in uset:
                uA = mul(ring, A, u)
                s = (B[0] + uA[0], B[1] + uA[1])
                if s == (0, 0):
                    continue
                cs = canon(ring, s)
                if cs in P and coprime(ring, P[A], P[B]):
                    hits.add((A, B, cs))
    return len(vals), hits


def parse_cpp_hits(out):
    hits = set()
    pat = re.compile(r"\[vals:\s*\(([+-]?\d+)([+-]\d+)[iswt27]+\),\s*\(([+-]?\d+)([+-]\d+)[iswt27]+\),\s*\(([+-]?\d+)([+-]\d+)[iswt27]+\)\]")
    for line in out.splitlines():
        m = pat.search(line)
        if m:
            a1, b1, a2, b2, a3, b3 = map(int, m.groups())
            hits.add(((a1, b1), (a2, b2), (a3, b3)))
    return hits


def main():
    assert os.path.isfile(BIN), f"Binary not found: {BIN}"
    for ring in ("qi", "q2", "q3", "q7"):
        # Cross-check Beal on small boxes where real & non-real hits exist!
        for k_lo, H_N in [(2, 9), (3, 12), (4, 15)]:
            py_n, py_hits = brute_beal(ring, k_lo, H_N - 1, H_N)
            out = subprocess.check_output([BIN, "beal", ring, str(k_lo), str(H_N), "4"], text=True)
            m = re.search(r"powers=(\d+)", out)
            assert m is not None and int(m.group(1)) == py_n, f"power count mismatch {ring} k>={k_lo} H={H_N}: {out}"
            cpp_hits = parse_cpp_hits(out)
            assert cpp_hits == py_hits, f"hit mismatch {ring} k>={k_lo} H={H_N}:\n  py={py_hits - cpp_hits}\n  cpp={cpp_hits - py_hits}"
            print(f"[PASS] brute-force match beal {ring} k>={k_lo} H_N={H_N}: powers={py_n}, hit_triples={len(cpp_hits)}")

        # Cross-check FLT single exponent n=3, H_N=12
        py_n, py_hits = brute_beal(ring, 3, 3, 12)
        out = subprocess.check_output([BIN, "flt", ring, "3", "3", "12", "4"], text=True)
        cpp_hits = parse_cpp_hits(out)
        assert cpp_hits == py_hits, f"FLT mismatch {ring} n=3 H=12"
        print(f"[PASS] brute-force match flt  {ring} n=3  H_N=12: powers={py_n}, hit_triples={len(cpp_hits)}")

    if "--no-opt-test" not in sys.argv:
        r = subprocess.run([sys.executable, "-O", os.path.abspath(__file__), "--no-opt-test"], capture_output=True)
        assert r.returncode != 0, "Expected nonzero exit under python -O"
        print("[PASS] python -O refusal verified")
    print("[ALL PASS] crosscheck_qi.py")


if __name__ == "__main__":
    main()
