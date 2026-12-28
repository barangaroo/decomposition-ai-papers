#!/usr/bin/env python3
"""Vertex enumeration check with two external exact programs (`lrs` and `normaliz`).

Shares no code with `verifier_exact.py`:
  - Reads ONLY the raw integer generator tuples and `scale_bits` from `certificates_d7_d15.json`
    (and `base_cases_bpr.json`), ignoring stored Farkas multipliers and stored vertex lists for
    the independent vertex computation.
  - Rebuilds the integer half-space representation of P_Q independently.
  - Independently enumerates ext(P_Q) using TWO distinct exact GMP polytope engines:
      (A) `lrs` (Avis reverse-search simplex algorithm, exact GMP rational arithmetic)
      (B) `normaliz -B` (Bruns-Ichim-Soger primal-dual/Double Description, exact GMP BigInt arithmetic)
  - Asserts exact vertex-set equality: V(lrs) == V(normaliz) == V(certificate JSON).
  - Independently asserts max_{v in ext(P_Q)} ||v||_2^2 < 2d / (d - 1) in exact Fraction arithmetic.
  - Also performs an independent direct rearrangement inner-product check at the worst vertex of P_Q
    and across 50 deterministic integer probe vectors per dimension.
"""
from __future__ import annotations
import json
import math
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import shutil
LRS_BIN = os.environ.get("LRS") or shutil.which("lrs") or "lrs"
NORM_BIN = os.environ.get("NORMALIZ") or shutil.which("normaliz") or "normaliz"


def ceil_isqrt(n: int) -> int:
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def build_H_independent(d: int, gens: list[list[int]], scale_bits: int) -> list[list[int]]:
    """Return list of rows [b, c_0, ..., c_{d-1}] representing b + sum c_i x_i >= 0."""
    S = 1 << scale_bits
    rows: list[list[int]] = []
    # x_0 >= x_1 >= ... >= x_{d-1}
    for i in range(d - 1):
        row = [0] * (d + 1)
        row[1 + i] = 1
        row[1 + i + 1] = -1
        rows.append(row)
    # sum x_i >= 0
    rows.append([0] + [1] * d)
    seen = set()
    for g in gens:
        n2 = sum(int(x) * int(x) for x in g)
        R = ceil_isqrt(n2 * S * S)
        assert R * R >= n2 * S * S
        for sign in (1, -1):
            u = tuple(sorted((sign * int(x) for x in g), reverse=True))
            if (R, u) not in seen:
                seen.add((R, u))
                rows.append([R] + [-S * x for x in u])
    return rows


def enum_lrs(d: int, rows: list[list[int]]) -> set[tuple[Fraction, ...]]:
    lines = ["H-representation", "begin", f"{len(rows)} {d + 1} rational"]
    for row in rows:
        lines.append(" ".join(str(x) for x in row))
    lines.append("end")
    with tempfile.NamedTemporaryFile("w", suffix=".ine", delete=False) as f:
        f.write("\n".join(lines) + "\n")
        path = f.name
    try:
        p = subprocess.run([LRS_BIN, path], capture_output=True, text=True, timeout=120, check=True)
    finally:
        os.unlink(path)
    verts: set[tuple[Fraction, ...]] = set()
    in_block = False
    for line in p.stdout.splitlines():
        s = line.strip()
        if s == "begin":
            in_block = True
            continue
        if s == "end":
            in_block = False
            continue
        if in_block and not s.startswith("*") and not s.endswith("rational"):
            toks = s.split()
            if len(toks) == d + 1:
                assert toks[0] == "1", f"Unbounded ray returned by lrs: {s}"
                verts.add(tuple(Fraction(t) for t in toks[1:]))
    assert len(verts) > 0
    return verts


def enum_normaliz(d: int, rows: list[list[int]]) -> set[tuple[Fraction, ...]]:
    lines = [f"amb_space {d}", f"inhom_inequalities {len(rows)}"]
    for row in rows:
        # normaliz expects [c_0, ..., c_{d-1}, b] for c^T x + b >= 0
        lines.append(" ".join(str(x) for x in row[1:] + [row[0]]))
    lines.append("VerticesOfPolyhedron")
    with tempfile.TemporaryDirectory() as td:
        in_p = os.path.join(td, "poly.in")
        out_p = os.path.join(td, "poly.out")
        with open(in_p, "w") as f:
            f.write("\n".join(lines) + "\n")
        subprocess.run([NORM_BIN, "-B", in_p], capture_output=True, text=True, timeout=120, check=True)
        txt = open(out_p).read().splitlines()
        verts: set[tuple[Fraction, ...]] = set()
        for idx, line in enumerate(txt):
            if "extreme rays of recession cone:" in line:
                n_rec = int(line.split()[0])
                assert n_rec == 0, f"Nonempty recession cone ({n_rec} rays)!"
            if "vertices of polyhedron:" in line:
                n_v = int(line.split()[0])
                for k in range(n_v):
                    toks = txt[idx + 1 + k].split()
                    den = int(toks[-1])
                    assert den > 0
                    verts.add(tuple(Fraction(int(t), den) for t in toks[:-1]))
                break
    assert len(verts) > 0
    return verts


def direct_covering_check_on_probes(d: int, gens: list[list[int]], worst_v: tuple[Fraction, ...], s_max: Fraction) -> None:
    """Direct exact rational check of max_{a in A} <x, a>^2 / (||x||^2 ||a||^2) >= s_max
    at the worst outer vertex `worst_v` and 50 deterministic integer chamber probes."""
    probes: list[tuple[Fraction, ...]] = [worst_v]
    for seed in range(1, 51):
        raw = [((seed * 37 + j * 13 + j * j * 7) % 41) - 20 for j in range(d)]
        if sum(raw) < 0:
            raw = [-x for x in raw]
        raw.sort(reverse=True)
        if any(x != 0 for x in raw):
            probes.append(tuple(Fraction(x) for x in raw))
    for x in probes:
        x_n2 = sum(c * c for c in x)
        best_s = Fraction(0)
        for g in gens:
            g_n2 = sum(int(c) * int(c) for c in g)
            for sign in (1, -1):
                u = sorted((sign * int(c) for c in g), reverse=True)
                dot = sum(xi * ui for xi, ui in zip(x, u))
                if dot > 0:
                    s = (dot * dot) / (x_n2 * g_n2)
                    if s > best_s:
                        best_s = s
        assert best_s > s_max, f"Direct probe failed covering threshold at d={d}: {float(best_s)} <= {float(s_max)}"


def check_file(path: str, title: str) -> None:
    data = json.load(open(path))
    print(f"=== {title} ({os.path.basename(path)}) ===")
    t_tot = time.perf_counter()
    for rec in data["records"]:
        d = int(rec["d"])
        gens = rec["generators"]
        sb = int(rec["scale_bits"])
        rows = build_H_independent(d, gens, sb)
        t0 = time.perf_counter()
        v_lrs = enum_lrs(d, rows)
        dt_l = time.perf_counter() - t0
        t1 = time.perf_counter()
        v_norm = enum_normaliz(d, rows)
        dt_n = time.perf_counter() - t1
        assert v_lrs == v_norm, f"lrs vs normaliz vertex mismatch at d={d}!"

        v_cert = {tuple(Fraction(int(n), int(D)) for n in nums) for D, nums in rec["vertices_common_den"]}
        assert v_lrs == v_cert, f"Certificate vertex set mismatch vs lrs/normaliz at d={d}!"

        worst_v = max(v_lrs, key=lambda v: sum(c * c for c in v))
        max_n2 = sum(c * c for c in worst_v)
        thresh = Fraction(2 * d, d - 1)
        assert max_n2 < thresh, f"Bound failed at d={d}: {max_n2} >= {thresh}"

        direct_covering_check_on_probes(d, gens, worst_v, Fraction(d - 1, 2 * d))
        print(f"  d={d:2d} ({rec['label']:14s}): verts={len(v_lrs):4d} | lrs={dt_l:.3f}s norm={dt_n:.3f}s | "
              f"EXACT_3WAY_MATCH=True | s0_Q={float(Fraction(1,1)/max_n2):.6f} > {(d-1)/(2*d):.5f}")
    print(f"  -> {title}: ALL {len(data['records'])} CASES VERIFIED ({time.perf_counter() - t_tot:.2f}s).\n")


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    assert shutil.which(LRS_BIN) or os.path.exists(LRS_BIN), "lrs not found: set LRS or put lrs on the PATH"
    assert shutil.which(NORM_BIN) or os.path.exists(NORM_BIN), "normaliz not found: set NORMALIZ or put normaliz on the PATH"
    check_file(os.path.join(here, "certificates_d7_d15.json"), "NEW BOUNDS d=7..15")
    check_file(os.path.join(here, "base_cases_bpr.json"), "BPR BASE CASES d=7,8")
    print("VERTEX ENUMERATION CHECK (lrs + normaliz + direct probes) COMPLETE.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
