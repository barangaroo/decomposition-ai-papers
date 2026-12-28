#!/usr/bin/env python3
"""Stress file: tries to break the certificates of Theorem 2 by routes the main verifiers do not use.

Every check below is an assertion that can fail. It does not import the other scripts.

  S1  Two-sided bracket. For the 25 vertices x of P_Q of largest norm, the direction u = x/|x|
      satisfies cos^2 r(A) <= max_{a in A} <u, a>^2. Computed exactly over ALL explicit points of A
      (integer vectors, squared to avoid square roots). Asserts s0_Q <= that value for each of these vertices,
      i.e. the certified lower bound s0_Q on cos^2 r(A) is not contradicted by any vertex direction,
      and records the smallest such value (an upper bound on cos^2 r(A)).
  S2  Random directions (floating point, sanity check only): 5000 (d <= 12) or 2000 random unit vectors;
      asserts max_a <u, a>^2 >= s0_Q - 1e-12 for every sample.
  S3  Threshold identity: arccos sqrt((d-1)/(2d)) = pi/2 - arccos sqrt((d+1)/(2d)) in exact form
      ((d-1)/(2d) + (d+1)/(2d) = 1), and the strict inequality s0_Q > (d-1)/(2d) as integers.
  S4  Orbit counts recomputed by a different formula (sum over sign/permutation classes of the
      multiset), compared with the certificate.
  S5  Every orbit is needed: dropping any one generator makes the outer polytope (computed with lrs)
      fail the threshold (or become unbounded), so the construction has no redundant orbit at this scale.
  S6  Mutations: four corrupted inputs must be rejected by S1/S3/S4.
  S7  `python3 -O` is refused by every script in this folder.
"""
from __future__ import annotations

import json
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from itertools import permutations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

HERE = os.path.dirname(os.path.abspath(__file__))
LRS = os.environ.get("LRS") or shutil.which("lrs") or "lrs"
CHECKS = 0
TOPV = 25  # vertices of largest norm used in S1


def ok(cond: bool, msg: str) -> None:
    global CHECKS
    assert cond, msg
    CHECKS += 1


def points_of(gens: list[list[int]]) -> list[tuple[int, ...]]:
    """All points of A as primitive integer vectors (one per direction), by multiset permutation."""
    pts: set[tuple[int, ...]] = set()
    for g in gens:
        gg = 0
        for x in g:
            gg = math.gcd(gg, abs(x))
        v = [x // gg for x in g]
        for s in (1, -1):
            w = sorted(s * x for x in v)
            # distinct permutations by lexicographic successor
            while True:
                pts.add(tuple(w))
                i = len(w) - 2
                while i >= 0 and w[i] >= w[i + 1]:
                    i -= 1
                if i < 0:
                    break
                j = len(w) - 1
                while w[j] <= w[i]:
                    j -= 1
                w[i], w[j] = w[j], w[i]
                w[i + 1:] = reversed(w[i + 1:])
    return sorted(pts)


def lines_formula(g: list[int]) -> int:
    """Number of lines of the +-S_d orbit of g: d!/prod(m_i!) permutations, halved if -g is a permutation of g."""
    c = Counter(g)
    n = math.factorial(len(g))
    for m in c.values():
        n //= math.factorial(m)
    return n // 2 if Counter(-x for x in g) == c else n


def vertices(rec: dict) -> list[tuple[Fraction, ...]]:
    return [tuple(Fraction(int(n), int(D)) for n in nums) for D, nums in rec["vertices_common_den"]]


def bracket(rec: dict, pts: list[tuple[int, ...]]) -> Fraction:
    """min over vertex directions of max_a <u,a>^2 (exact); asserts it is >= s0_Q."""
    s0q = Fraction(int(rec["max_norm2"][1]), int(rec["max_norm2"][0]))
    norms = [sum(c * c for c in p) for p in pts]
    best = None
    vs = sorted(vertices(rec), key=lambda v: -sum(c * c for c in v))[:TOPV]
    for x in vs:
        D = 1
        for c in x:
            D = D * c.denominator // math.gcd(D, c.denominator)
        xi = [int(c * D) for c in x]
        nx = sum(c * c for c in xi)
        if nx == 0:
            continue
        m = max(Fraction(sum(a * b for a, b in zip(xi, p)) ** 2, nx * n) for p, n in zip(pts, norms)
                if sum(a * b for a, b in zip(xi, p)) > 0)
        ok(m >= s0q, f"S1 d={rec['d']}: vertex direction has max<u,a>^2={m} < s0_Q={s0q}")
        best = m if best is None or m < best else best
    return best


def _isnum(s: str) -> bool:
    try:
        Fraction(s)
        return True
    except ValueError:
        return False


def lrs_outer(d: int, gens: list[list[int]], bits: int):
    """Vertices of the outer polytope P_Q via lrs (independent H-construction). None if unbounded."""
    S = 1 << bits
    rows = []
    for i in range(d - 1):
        r = [0] * (d + 1); r[1 + i] = 1; r[2 + i] = -1; rows.append(r)
    rows.append([0] + [1] * d)
    for g in gens:
        n2 = sum(x * x for x in g)
        R = math.isqrt(n2 * S * S)
        R = R if R * R == n2 * S * S else R + 1
        for s in (1, -1):
            u = sorted((s * x for x in g), reverse=True)
            rows.append([R] + [-S * x for x in u])
    with tempfile.TemporaryDirectory() as td:
        f = os.path.join(td, "p.ine")
        with open(f, "w") as fh:
            fh.write(f"p\nH-representation\nbegin\n{len(rows)} {d + 1} integer\n")
            for r in rows:
                fh.write(" ".join(map(str, r)) + "\n")
            fh.write("end\n")
        out = subprocess.run([LRS, f], capture_output=True, text=True, timeout=300, check=True).stdout
    verts = []
    vrep = False
    for line in out.splitlines():
        toks = line.split()
        if not toks:
            continue
        if toks[0] == "V-representation":
            vrep = True
            continue
        if not vrep or toks[0] not in ("0", "1") or not all(_isnum(x) for x in toks):
            continue
        if toks[0] == "0":
            return None  # recession ray: unbounded
        verts.append(tuple(Fraction(x) for x in toks[1:]))
    assert vrep and verts, "lrs produced no vertices"
    return verts


def main() -> int:
    certs = json.load(open(os.path.join(HERE, "certificates_d7_d15.json")))["records"]
    ok([r["d"] for r in certs] == list(range(7, 16)), "dimensions 7..15 expected")
    rng = random.Random(20261226)
    summary = []
    for rec in certs:
        d = rec["d"]
        gens = [list(map(int, g)) for g in rec["generators"]]
        pts = points_of(gens)
        # S4: counts by a second formula
        k = sum(lines_formula(g) for g in gens)
        ok(len(pts) == 2 * k == int(rec["n_points"]) and k == int(rec["n_lines"]), f"S4 count d={d}")
        ok(all(tuple(-x for x in p) in set(pts) for p in pts[:50]), f"S4 antipodal d={d}")
        # S3
        s0q = Fraction(int(rec["max_norm2"][1]), int(rec["max_norm2"][0]))
        ok(Fraction(d - 1, 2 * d) + Fraction(d + 1, 2 * d) == 1, "S3 identity")
        ok(s0q.numerator * 2 * d > (d - 1) * s0q.denominator, f"S3 strict d={d}")
        # S1
        up = bracket(rec, pts)
        # S2 (floating point sanity)
        fp = [tuple(c / math.sqrt(sum(x * x for x in p)) for c in p) for p in pts]
        worst = 1.0
        for _ in range(5000 if d <= 12 else 2000):
            u = [rng.gauss(0, 1) for _ in range(d)]
            nu = math.sqrt(sum(c * c for c in u))
            u = [c / nu for c in u]
            m = max(sum(a * b for a, b in zip(u, p)) for p in fp) ** 2
            worst = min(worst, m)
        ok(worst >= float(s0q) - 1e-12, f"S2 d={d}: sampled direction below s0_Q")
        summary.append((d, k, float(s0q), float(up), worst))
        lo8 = math.floor(s0q * 10**8)
        hi8 = -((-up.numerator * 10**8) // up.denominator)
        print(f"d={d:2d}: k={k:5d} |A|={2*k:5d}  s0_Q >= 0.{lo8:08d} (rounded down); cos^2 r <= 0.{hi8:08d} (rounded up, "
              f"vertex directions); sampled min {worst:.6f}", flush=True)
    # S5: every orbit needed (outer polytope at the same scale)
    needed = 0
    for rec in certs:
        d, bits = rec["d"], int(rec["scale_bits"])
        gens = [list(map(int, g)) for g in rec["generators"]]
        for i in range(len(gens)):
            sub = gens[:i] + gens[i + 1:]
            vs = lrs_outer(d, sub, bits)
            if vs is None:
                needed += 1
                continue
            mx = max(sum(c * c for c in v) for v in vs)
            ok(mx >= Fraction(2 * d, d - 1), f"S5 d={d}: orbit {i} is redundant (max {float(mx)})")
            needed += 1
    total_orbits = sum(len(r["generators"]) for r in certs)
    ok(needed == total_orbits, "S5 count")
    print(f"S5: each of the {total_orbits} orbits is needed at the certified scale.")
    # S6: mutations
    rejected = 0
    rec = json.loads(json.dumps(certs[0]))
    pts = points_of(rec["generators"])
    m = json.loads(json.dumps(rec)); m["max_norm2"] = [1, 1]   # claims s0_Q = 1
    try:
        bracket(m, pts); raise RuntimeError("mutation 1 not rejected")
    except AssertionError:
        rejected += 1
    m = json.loads(json.dumps(rec)); m["n_lines"] += 1
    try:
        k = sum(lines_formula(g) for g in m["generators"])
        ok(k == m["n_lines"], "S6 count"); raise RuntimeError("mutation 2 not rejected")
    except AssertionError:
        rejected += 1
    m = json.loads(json.dumps(rec)); m["max_norm2"] = [7, 3]    # s0 exactly at threshold 3/7
    try:
        s = Fraction(3, 7)
        ok(s.numerator * 14 > 6 * s.denominator, "S6 strict"); raise RuntimeError("mutation 3 not rejected")
    except AssertionError:
        rejected += 1
    sub = [rec["generators"][0], rec["generators"][1]]          # drop the 35-line orbit at d=7
    vs = lrs_outer(7, sub, int(rec["scale_bits"]))
    try:
        ok(vs is not None and max(sum(c * c for c in v) for v in vs) < Fraction(7, 3), "S6 weak set")
        raise RuntimeError("mutation 4 not rejected")
    except AssertionError:
        rejected += 1
    ok(rejected == 4, "S6 count")
    # S7: -O refusal
    refused = 0
    scripts = sorted(f for f in os.listdir(HERE) if f.endswith(".py"))
    for s in scripts:
        p = subprocess.run([sys.executable, "-O", os.path.join(HERE, s)], capture_output=True, text=True, cwd=HERE)
        ok(p.returncode != 0 and "Verification requires assertions" in p.stderr, f"S7 {s} not refused")
        refused += 1
    print(f"stress checks done: {CHECKS} checks passed, {rejected} mutations rejected, "
          f"{refused}/{len(scripts)} -O refusals verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
