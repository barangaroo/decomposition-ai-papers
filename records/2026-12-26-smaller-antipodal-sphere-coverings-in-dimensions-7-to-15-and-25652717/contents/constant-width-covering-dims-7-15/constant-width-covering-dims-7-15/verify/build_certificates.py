"""Build exact rational certificates (`certificates_d7_d15.json` and `base_cases_bpr.json`)
for the outer polytopes P_Q of Theorem 1 in dimensions d = 7..15 (optional; not needed for verification).
Requires numpy, scipy, lrs and normaliz.

Note: This script is the CERTIFICATE GENERATOR (uses SciPy LP only to locate a Farkas basis,
then solves it in exact Fraction arithmetic, and calls `lrs` + `normaliz` to generate vertices).
The standalone verifier (`verifier_exact.py`) uses PURE PYTHON 3 STANDARD LIBRARY ONLY,
trusts neither this script nor `lrs`/`normaliz`, and independently proves boundedness,
feasibility, 1-skeleton vertex completeness, and the exact covering norm bound in Fraction arithmetic.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import json
import math
import os
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

BPR_W = {7: 112, 8: 240, 9: 470, 10: 692, 11: 2024, 12: 3832, 13: 7074, 14: 11132, 15: 16442}
SCALE_BITS = 14

def isqrt_ceil(n: int) -> int:
    r = math.isqrt(n)
    return r if r * r == n else r + 1

def orbit_line_count_exact(v: tuple[int, ...]) -> int:
    c = Counter(v)
    d = len(v)
    n_perm = math.factorial(d)
    for mult in c.values():
        n_perm //= math.factorial(mult)
    neg_c = Counter(-x for x in v)
    return (n_perm // 2) if (neg_c == c) else n_perm

def build_exact_H(d: int, int_gens: list[tuple[int, ...]], scale_bits: int = SCALE_BITS):
    S = 1 << scale_bits
    A: list[tuple[int, ...]] = []
    b: list[int] = []
    for i in range(d - 1):
        row = [0] * d
        row[i] = -1
        row[i + 1] = 1
        A.append(tuple(row)); b.append(0)
    A.append(tuple([-1] * d)); b.append(0)
    seen = set()
    for v in int_gens:
        n2 = sum(c * c for c in v)
        R = isqrt_ceil(n2 * S * S)
        for sign in (1, -1):
            u = tuple(sorted((sign * c for c in v), reverse=True))
            key = (R, u)
            if key not in seen:
                seen.add(key)
                A.append(tuple(S * c for c in u))
                b.append(R)
    return A, b

def solve_exact_linear(M_int: list[list[int]], rhs_int: list[int]) -> list[Fraction]:
    """Exact Gauss-Jordan solver for d x d system M x = rhs."""
    d = len(rhs_int)
    aug = [[Fraction(M_int[r][c]) for c in range(d)] + [Fraction(rhs_int[r])] for r in range(d)]
    for col in range(d):
        piv = -1
        for r in range(col, d):
            if aug[r][col] != 0:
                piv = r
                break
        assert piv != -1, "Singular Farkas basis!"
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(d + 1)]
    return [aug[r][d] for r in range(d)]

def find_exact_farkas(d: int, A: list[tuple[int, ...]], b: list[int], target: list[int]) -> list[list[int]]:
    """Find exact rational lambda >= 0 with A^T lambda = target, returned as list of [num, den]."""
    m = len(A)
    A_np = np.array(A, dtype=np.float64)
    b_np = np.array(b, dtype=np.float64)
    # Normalize rows for LP stability: lambda_i = mu_i / scale_i
    scales = np.maximum(np.linalg.norm(A_np, axis=1), 1.0)
    A_eq = (A_np / scales[:, None]).T
    c_obj = b_np / scales
    res = linprog(c_obj, A_eq=A_eq, b_eq=np.array(target, dtype=np.float64), bounds=(0.0, None), method="highs")
    assert res.success, f"Farkas LP failed: {res.message}"
    # Select support indices of size <= d, pad with independent columns if needed
    support = [i for i, val in enumerate(res.x) if val > 1e-11]
    # Rank-revealing selection from support, then remaining indices
    candidates = support + [i for i in range(m) if i not in support]
    chosen: list[int] = []
    piv_cols: list[int] = []
    echelon: list[list[Fraction]] = []
    for idx in candidates:
        vec = [Fraction(x) for x in A[idx]]
        for pc, er in zip(piv_cols, echelon):
            f = vec[pc]
            if f:
                for c in range(d):
                    vec[c] -= f * er[c]
        pc_new = next((c for c in range(d) if vec[c] != 0), -1)
        if pc_new != -1:
            inv = Fraction(1) / vec[pc_new]
            piv_cols.append(pc_new)
            echelon.append([x * inv for x in vec])
            chosen.append(idx)
            if len(chosen) == d:
                break
    assert len(chosen) == d
    # Solve (A[chosen])^T x = target exactly
    M = [[A[idx][r] for idx in chosen] for r in range(d)]
    sol = solve_exact_linear(M, target)
    lam = [Fraction(0)] * m
    for idx, val in zip(chosen, sol):
        assert val >= 0, f"Negative Farkas multiplier {val} at idx={idx}"
        lam[idx] = val
    # Double-check exact identity
    for r in range(d):
        s = sum(lam[i] * A[i][r] for i in range(m))
        assert s == target[r], f"Farkas mismatch at coord {r}: {s} != {target[r]}"
    return [[x.numerator, x.denominator] for x in lam]

def run_lrs(d: int, A: list[tuple[int, ...]], b: list[int]) -> list[tuple[Fraction, ...]]:
    lines = ["H-representation", "begin", f"{len(b)} {d+1} rational"]
    for ai, bi in zip(A, b):
        lines.append(" ".join([str(bi)] + [str(-x) for x in ai]))
    lines.append("end")
    with tempfile.NamedTemporaryFile("w", suffix=".ine", delete=False) as f:
        f.write("\n".join(lines) + "\n")
        path = f.name
    p = subprocess.run([os.environ.get("LRS") or shutil.which("lrs") or "lrs", path], capture_output=True, text=True, timeout=120, check=True)
    os.unlink(path)
    verts = []
    in_v = False
    for line in p.stdout.splitlines():
        s = line.strip()
        if s == "begin": in_v = True; continue
        if s == "end": in_v = False; continue
        if in_v and not s.startswith("*") and not s.endswith("rational"):
            toks = s.split()
            if len(toks) == d + 1 and toks[0] == "1":
                verts.append(tuple(Fraction(t) for t in toks[1:]))
    return verts

def run_normaliz(d: int, A: list[tuple[int, ...]], b: list[int]) -> list[tuple[Fraction, ...]]:
    lines = [f"amb_space {d}", f"inhom_inequalities {len(b)}"]
    for ai, bi in zip(A, b):
        lines.append(" ".join([str(-x) for x in ai] + [str(bi)]))
    lines.append("VerticesOfPolyhedron")
    with tempfile.TemporaryDirectory() as td:
        in_p = os.path.join(td, "p.in")
        out_p = os.path.join(td, "p.out")
        with open(in_p, "w") as f:
            f.write("\n".join(lines) + "\n")
        subprocess.run([os.environ.get("NORMALIZ") or shutil.which("normaliz") or "normaliz", "-B", in_p], capture_output=True, text=True, timeout=120, check=True)
        txt = open(out_p).read().splitlines()
        verts = []
        for idx, line in enumerate(txt):
            if "vertices of polyhedron:" in line:
                n_v = int(line.split()[0])
                for k in range(n_v):
                    toks = txt[idx + 1 + k].split()
                    den = int(toks[-1])
                    verts.append(tuple(Fraction(int(t), den) for t in toks[:-1]))
                break
    return verts

def build_record(d: int, igens: list[tuple[int, ...]], label: str, scale_bits: int = SCALE_BITS) -> dict:
    t0 = time.perf_counter()
    A, b = build_exact_H(d, igens, scale_bits=scale_bits)
    k = sum(orbit_line_count_exact(g) for g in igens)
    e1 = [1] + [0] * (d - 1)
    neg_ed = [0] * (d - 1) + [-1]
    lam_pos = find_exact_farkas(d, A, b, e1)
    lam_neg = find_exact_farkas(d, A, b, neg_ed)
    v_lrs = run_lrs(d, A, b)
    v_norm = run_normaliz(d, A, b)
    assert set(v_lrs) == set(v_norm), f"lrs vs normaliz mismatch at d={d}!"
    verts_sorted = sorted(set(v_lrs))
    max_n2 = max(sum(c * c for c in v) for v in verts_sorted)
    thresh = Fraction(2 * d, d - 1)
    assert max_n2 < thresh, f"Bound failed at d={d}: max_n2={float(max_n2):.6f} >= {float(thresh):.6f}"
    dt = time.perf_counter() - t0
    print(f"  {label:12s} (d={d:2d}): w={2*k:5d} (k={k:4d}), m={len(b):2d}, verts={len(verts_sorted):4d}, "
          f"s0_Q={1/float(max_n2):.6f} > {(d-1)/(2*d):.5f} (margin +{(1/float(max_n2)-(d-1)/(2*d)):.6f}) [{dt:.2f}s]", flush=True)
    # Encode vertices compactly: for each vertex, common denominator D and integer numerator list [n_1, ..., n_d]
    enc_verts = []
    for v in verts_sorted:
        D = 1
        for x in v:
            D = math.lcm(D, x.denominator)
        nums = [int(x * D) for x in v]
        enc_verts.append([D, nums])
    return {
        "d": d,
        "label": label,
        "scale_bits": scale_bits,
        "generators": [list(g) for g in igens],
        "n_lines": k,
        "n_points": 2 * k,
        "n_inequalities": len(b),
        "n_vertices": len(verts_sorted),
        "max_norm2": [max_n2.numerator, max_n2.denominator],
        "threshold_norm2": [2 * d, d - 1],
        "farkas_e1": lam_pos,
        "farkas_neg_ed": lam_neg,
        "vertices_common_den": enc_verts,
    }

def main():
    out_dir = os.path.dirname(os.path.abspath(__file__))
    champions = [
        (7, "d7_w98", [
            (6, 1, 1, 1, 1, 1, 1),
            (-5, 2, 2, 2, 2, 2, 2),
            (-6, -6, -6, 5, 5, 5, 5),
        ]),
        (8, "d8_w200", [
            (1, -1, 0, 0, 0, 0, 0, 0),
            (14, 14, -1, -1, -1, -1, -1, -1),
            (-9, 8, 8, 8, 8, 8, 8, 8),
            (-1, -1, -1, -1, 1, 1, 1, 1),
            (1, 1, 1, 1, 1, 1, 1, 1),
        ]),
        (9, "d9_w330", [
            (1, -1, 0, 0, 0, 0, 0, 0, 0),
            (6, 6, 1, 1, 1, 1, 1, 1, 1),
            (-8, 5, 5, 5, 5, 5, 5, 5, 5),
            (-19, -19, -19, 10, 10, 10, 10, 10, 10),
        ]),
        (10, "d10_w524", [
            (1, -1, 0, 0, 0, 0, 0, 0, 0, 0),
            (1, 1, 0, 0, 0, 0, 0, 0, 0, 0),
            (-29, -29, 20, 20, 20, 20, 20, 20, 20, 20),
            (-1, -1, -1, -1, -1, 1, 1, 1, 1, 1),
            (1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
        ]),
        (11, "d11_w990", [
            (1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0),
            (20, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (-13, -13, 15, 15, 15, 15, 15, 15, 15, 15, 15),
            (-8, -8, -8, -8, 3, 3, 3, 3, 3, 3, 3),
        ]),
        (12, "d12_w2094", [
            (7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
            (1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0),
            (1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (-2, -2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (-3, -3, -3, 2, 2, 2, 2, 2, 2, 2, 2, 2),
            (-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1),
        ]),
        (13, "d13_w3510", [
            (12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
            (60, 60, 60, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1),
            (-9, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5),
            (-19, -19, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4),
            (-29, -29, -29, -29, -29, 30, 30, 30, 30, 30, 30, 30, 30),
        ]),
        (14, "d14_w8556", [
            (69, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (12, 12, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1),
            (1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
            (-29, -29, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10),
            (-9, -9, -9, -9, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40),
            (-1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1),
        ]),
        (15, "d15_w14620", [
            (19, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
            (9, 9, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
            (-3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2),
            (-10, -10, -10, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7),
            (-6, -6, -6, -6, -6, -6, 5, 5, 5, 5, 5, 5, 5, 5, 5),
        ]),
    ]

    print("=== BUILDING EXACT RATIONAL CERTIFICATES (d = 7..15) ===")
    records = [build_record(d, igens, lbl) for d, lbl, igens in champions]
    cert_path = os.path.join(out_dir, "certificates_d7_d15.json")
    with open(cert_path, "w") as f:
        json.dump({"schema": "cw_rearrangement_certs_v1", "records": records}, f, separators=(",", ":"))
    print(f"Wrote {cert_path} ({os.path.getsize(cert_path):,} bytes)")

    print("\n=== BUILDING BPR BASE-CASE CERTIFICATES (d = 7, 8) ===")
    bpr_bases = [
        (7, "bpr_d7_w112", [
            (17, 17, -1, -1, -1, -1, -1),
            (13, 13, -7, -7, -7, -7, -7),
            (23, -3, -3, -3, -3, -3, -3),
            (17, 7, 7, 7, 7, 7, 7),
        ]),
        (8, "bpr_d8_w240_E8", [
            (1, 1, 0, 0, 0, 0, 0, 0),
            (1, -1, 0, 0, 0, 0, 0, 0),
            (1, 1, 1, 1, 1, 1, 1, 1),
            (1, 1, 1, 1, 1, 1, -1, -1),
            (1, 1, 1, 1, -1, -1, -1, -1),
        ]),
    ]
    base_recs = [build_record(d, igens, lbl) for d, lbl, igens in bpr_bases]
    base_path = os.path.join(out_dir, "base_cases_bpr.json")
    with open(base_path, "w") as f:
        json.dump({"schema": "cw_rearrangement_bpr_base_v1", "records": base_recs}, f, separators=(",", ":"))
    print(f"Wrote {base_path} ({os.path.getsize(base_path):,} bytes)")

if __name__ == "__main__":
    main()
