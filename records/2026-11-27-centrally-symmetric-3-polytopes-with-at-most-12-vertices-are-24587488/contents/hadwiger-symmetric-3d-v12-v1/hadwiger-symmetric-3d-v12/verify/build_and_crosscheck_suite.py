#!/usr/bin/env python3
"""
build_and_crosscheck_suite.py — Assembles the complete X-60 benchmark dataset
(stored scout-symmetric edge cases + canonical controls + zonotopes/Archimedeans/trapezohedra +
adversarial climb edge cases across |V| = 8..28) and verifies 100% field-by-field agreement
between Verifier V1 (verify_x60_py.py) and Verifier V2 (verify_x60_cpp).
"""

from fractions import Fraction
import glob
import itertools
import json
import math
import os
import subprocess
import sys


HERE = os.path.dirname(os.path.abspath(__file__))
PARENT_X33 = os.path.dirname(HERE)


def local_sym_h_half(cuts):
    """Exact rational half-vertices of intersection_{k} {|<n_k, x>| <= b_k}."""
    hs = []
    for n, b in cuts:
        hs.append((n, b))
        hs.append(((-n[0], -n[1], -n[2]), b))
    m = len(hs)
    pts = set()
    for i, j, k in itertools.combinations(range(m), 3):
        A = [hs[i][0], hs[j][0], hs[k][0]]
        det = (
            A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
        )
        if det == 0:
            continue
        B = [hs[i][1], hs[j][1], hs[k][1]]
        x0 = (B[0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (B[1] * A[2][2] - A[1][2] * B[2]) + A[0][2] * (B[1] * A[2][1] - A[1][1] * B[2])) / det
        x1 = (A[0][0] * (B[1] * A[2][2] - A[1][2] * B[2]) - B[0] * (A[1][0] * A[2][2] - A[1][2] * A[2][0]) + A[0][2] * (A[1][0] * B[2] - B[1] * A[2][0])) / det
        x2 = (A[0][0] * (A[1][1] * B[2] - B[1] * A[2][1]) - A[0][1] * (A[1][0] * B[2] - B[1] * A[2][0]) + B[0] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])) / det
        if all(n[0] * x0 + n[1] * x1 + n[2] * x2 <= rhs for n, rhs in hs):
            pts.add((x0, x1, x2))
    seen = set()
    half = []
    for p in sorted(pts):
        np = (-p[0], -p[1], -p[2])
        if p not in seen and np not in seen:
            seen.add(p)
            half.append([[str(x) for x in p]][0])
    return half


def zonotope_half(gens):
    """Exact half-vertices of zonotope sum_i [-g_i, +g_i]."""
    k = len(gens)
    pts = set()
    for signs in itertools.product((-1, 1), repeat=k):
        sx = sum(s * g[0] for s, g in zip(signs, gens))
        sy = sum(s * g[1] for s, g in zip(signs, gens))
        sz = sum(s * g[2] for s, g in zip(signs, gens))
        if (sx, sy, sz) != (0, 0, 0):
            pts.add((sx, sy, sz))
    seen = set()
    half = []
    for p in sorted(pts):
        np = (-p[0], -p[1], -p[2])
        if p not in seen and np not in seen:
            seen.add(p)
            half.append([str(p[0]), str(p[1]), str(p[2])])
    return half


def build_suite():
    bodies = []

    def add_sym(bid, name, category, half):
        bodies.append({
            "id": bid,
            "name": name,
            "category": category,
            "half_vertices": [[str(c) for c in pt] for pt in half],
        })

    # 1. Positive & Negative Controls
    add_sym("CTRL-01", "cube_[-1,1]^3", "control_parallelepiped", [[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1]])
    add_sym("CTRL-02", "skew_parallelepiped", "control_parallelepiped", [[3, 3, 3], [3, 1, -3], [1, -1, 3], [-1, 3, 3]])
    add_sym("CTRL-03", "regular_octahedron", "control_symmetric", [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    add_sym("CTRL-04", "cuboctahedron", "control_archimedean", [[1, 1, 0], [1, -1, 0], [1, 0, 1], [1, 0, -1], [0, 1, 1], [0, 1, -1]])
    bodies.append({
        "id": "CTRL-05",
        "name": "asymmetric_1_shaved_cube_c7",
        "category": "control_asymmetric",
        "vertices": [
            ["-1", "-1", "-1"], ["-1", "-1", "1"], ["-1", "1", "-1"], ["-1", "1", "1"],
            ["1", "-1", "-1"], ["1", "-1", "1"], ["1", "1", "-1"],
            ["4/5", "1", "1"], ["1", "4/5", "1"], ["1", "1", "4/5"],
        ],
    })

    # 2. All 28 Stored Edge-Case Bodies in scout-symmetric (25 single-cover c=6 climbs + 3 hunt0 m=4 bodies)
    idx_sc = 1
    for fpath in sorted(glob.glob(os.path.join(PARENT_X33, "scout-symmetric", "results_seed*.json"))):
        fname = os.path.basename(fpath)
        with open(fpath, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        for bi, rec in enumerate(data.get("best_climb", [])):
            add_sym(f"SCOUT-CLIMB-{idx_sc:02d}", f"{fname}:best_{bi}", "stored_scout_c6_single_cover", rec["half"])
            idx_sc += 1

    for fpath in sorted(glob.glob(os.path.join(PARENT_X33, "scout-symmetric", "hunt0_*.json"))):
        fname = os.path.basename(fpath)
        with open(fpath, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        for bi, rec in enumerate(data):
            add_sym(f"SCOUT-HUNT0-{bi+1:02d}", f"{fname}:#{bi}", "stored_scout_m4_triangle", rec["half"])

    # 3. 8-Truncated Cubes across eps = 1/2, 1/10, 1/100, 1/1000 & Symmetric Beveled/Shaved Cubes
    for eps_name, a_str in [("1_2", "1/2"), ("1_10", "9/10"), ("1_100", "99/100"), ("1_1000", "999/1000")]:
        neg_a = "-" + a_str
        tc = [
            [a_str, "1", "1"], ["1", a_str, "1"], ["1", "1", a_str],
            [a_str, "1", "-1"], ["1", a_str, "-1"], ["1", "-1", a_str],
            [a_str, "-1", "1"], ["-1", a_str, "1"], ["-1", "1", a_str],
            [neg_a, "1", "1"], [a_str, "-1", "-1"], ["1", neg_a, "-1"],
        ]
        add_sym(f"TRUNC8-{eps_name}", f"8_truncated_cube_eps_{eps_name}", "truncated_cube", tc)

    # 2-opposite-corner shaved cube (|V|=12, m=6) and 2-opposite-edge beveled cube (|V|=12, m=6)
    add_sym(
        "TRUNC2-OPP",
        "2_opposite_corners_shaved_cube",
        "truncated_cube",
        [["1", "1", "-1"], ["1", "-1", "1"], ["-1", "1", "1"], ["9/10", "1", "1"], ["1", "9/10", "1"], ["1", "1", "9/10"]],
    )
    add_sym(
        "BEVEL2-OPP",
        "2_opposite_edges_beveled_cube",
        "beveled_cube",
        [["1", "1", "-1"], ["1", "-1", "1"], ["9/10", "1", "1"], ["1", "9/10", "1"], ["9/10", "1", "-1"], ["1", "9/10", "-1"]],
    )

    # 4. Zonotopes (Martini 1985 class: hexagonal prism, rhombic dodecahedron, truncated octahedron, near-cube 4/5-zonotopes)
    add_sym("ZONO-01", "hexagonal_prism", "zonotope", [[2, 0, 1], [1, 2, 1], [-1, 2, 1], [2, 0, -1], [1, 2, -1], [-1, 2, -1]])
    add_sym("ZONO-02", "rhombic_dodecahedron", "zonotope", [[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1], [2, 0, 0], [0, 2, 0], [0, 0, 2]])
    add_sym("ZONO-03", "truncated_octahedron", "zonotope", zonotope_half([(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)])[:12] if False else [
        [0, 1, 2], [0, 1, -2], [0, 2, 1], [0, 2, -1],
        [1, 0, 2], [1, 0, -2], [1, 2, 0], [1, -2, 0],
        [2, 0, 1], [2, 0, -1], [2, 1, 0], [2, -1, 0],
    ])
    add_sym("ZONO-04", "nearcube_4gen_zonotope_V14", "zonotope", zonotope_half([(20, 0, 0), (0, 20, 0), (0, 0, 20), (1, 2, 3)]))
    add_sym("ZONO-05", "5gen_zonotope_V22", "zonotope", zonotope_half([(10, 0, 0), (0, 10, 0), (0, 0, 10), (3, 4, 5), (-2, 5, 3)]))

    # 5. Rational Platonic, Archimedean & Catalan Polytopes (Icosahedra, Dodecahedra, Rhombicuboctahedron)
    for p, q in [(3, 2), (5, 3), (8, 5), (13, 8), (21, 13)]:
        add_sym(
            f"PLAT-ICOSA-{p}-{q}",
            f"rational_icosahedron_{p}_{q}",
            "platonic_rational",
            [[0, q, p], [0, -q, p], [q, p, 0], [-q, p, 0], [p, 0, q], [-p, 0, q]],
        )
    for p, q in [(3, 2), (8, 5), (21, 13)]:
        pq, q2, p2 = p * q, q * q, p * p
        add_sym(
            f"PLAT-DODECA-{p}-{q}",
            f"rational_dodecahedron_{p}_{q}",
            "platonic_rational",
            [
                [pq, pq, pq], [pq, pq, -pq], [pq, -pq, pq], [-pq, pq, pq],
                [0, q2, p2], [0, -q2, p2], [q2, p2, 0], [-q2, p2, 0], [p2, 0, q2], [-p2, 0, q2],
            ],
        )
    # Rhombicuboctahedron rational realization (|V|=24, m=12: perms of (+-1, +-1, +-3))
    rco = []
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            rco.append([3, s1, s2])
            rco.append([1, 3 * s1, s2])
            rco.append([1, s1, 3 * s2])
    add_sym("ARCH-RCO", "rational_rhombicuboctahedron_V24", "archimedean_rational", rco)

    # 6. Isolated-Apex Family II Witnesses: Trapezohedra (r=5 V=12 c=c_pm=6, r=7 V=16, r=9 V=20, r=11 V=24), Bipyramids, Capped Antiprisms
    for r in (5, 7, 9, 11):
        cuts = []
        for k in range(r):
            ang = 2.0 * math.pi * k / r
            cx = Fraction(int(round(1000 * math.cos(ang))), 1000)
            sy = Fraction(int(round(1000 * math.sin(ang))), 1000)
            cuts.append(((cx, sy, Fraction(1)), Fraction(1)))
        add_sym(f"TRAP-R{r:02d}", f"trapezohedron_r{r}_V{2*r+2}", "family_ii_trapezohedron", local_sym_h_half(cuts))

    # Decagonal & dodecagonal planar bipyramids (|V|=12 and |V|=14) + twisted capped antiprisms
    add_sym(
        "BIPYR-10",
        "decagonal_planar_bipyramid_V12",
        "family_ii_bipyramid",
        [[0, 0, 50], [50, 0, 0], [40, 29, 0], [15, 48, 0], [-15, 48, 0], [-40, 29, 0]],
    )
    add_sym(
        "BIPYR-12",
        "dodecagonal_planar_bipyramid_V14",
        "family_ii_bipyramid",
        [[0, 0, 50], [50, 0, 0], [43, 25, 0], [25, 43, 0], [0, 50, 0], [-25, 43, 0], [-43, 25, 0]],
    )
    add_sym(
        "CAPANTI-5",
        "capped_pentagonal_antiprism_V12",
        "capped_antiprism",
        [[0, 0, 100], [100, 0, 15], [81, 59, -15], [31, 95, 15], [-31, 95, -15], [-81, 59, 15]],
    )

    # 7. Merge all saved edge-case bodies across m = 4..14 (|V| = 8..28) from search_x60_results.json
    search_json = os.path.join(HERE, "search_x60_results.json")
    if os.path.exists(search_json):
        with open(search_json, "r", encoding="utf-8") as fh:
            sdata = json.load(fh)
        for idx, rec in enumerate(sdata.get("saved_edge_cases", [])):
            add_sym(
                f"SEARCH-{idx+1:03d}",
                rec["name"],
                f"adversarial_climb_V{rec['V']}",
                rec["half_vertices"],
            )

    return {"bodies": bodies}


def main():
    suite_path = os.path.join(HERE, "x60_benchmark_suite.json")
    v1_out = os.path.join(HERE, "v1_verified_results.json")
    v2_out = os.path.join(HERE, "v2_verified_results.json")

    suite = build_suite()
    with open(suite_path, "w", encoding="utf-8") as fh:
        json.dump(suite, fh, indent=2)
    print(f"[build_and_crosscheck_suite] Built {len(suite['bodies'])} benchmark bodies -> {suite_path}")

    # Run Verifier V1 (Python Polar + Bland Simplex)
    subprocess.run(
        [sys.executable, os.path.join(HERE, "verify_x60_py.py"), "--self-test", "--input", suite_path, "--output", v1_out],
        check=True,
    )

    # Run Verifier V2 (C++20 BigInt Determinant + Farkas Circuit + Bitmask BFS)
    subprocess.run(
        [os.path.join(HERE, "verify_x60_cpp"), "--self-test", "--input", suite_path, "--output", v2_out],
        check=True,
    )

    with open(v1_out, "r", encoding="utf-8") as fh:
        r1 = json.load(fh)
    with open(v2_out, "r", encoding="utf-8") as fh:
        r2 = json.load(fh)

    assert len(r1["results"]) == len(r2["results"]) == len(suite["bodies"])
    compare_keys_common = ["id", "V", "F", "all_listed_extreme", "is_centrally_symmetric", "is_parallelepiped", "c"]
    compare_keys_sym = ["m_classes", "c_pm", "k_pairs", "max_class_cover", "link_edges_count", "nu_link", "alpha_link"]

    disagreements = 0
    for a, b in zip(r1["results"], r2["results"]):
        for k in compare_keys_common:
            if a[k] != b[k]:
                print(f"DISAGREEMENT on {a['id']} field {k}: V1={a[k]} vs V2={b[k]}", file=sys.stderr)
                disagreements += 1
        if a["is_centrally_symmetric"]:
            for k in compare_keys_sym:
                if a[k] != b[k]:
                    print(f"DISAGREEMENT on {a['id']} sym field {k}: V1={a[k]} vs V2={b[k]}", file=sys.stderr)
                    disagreements += 1

    if disagreements > 0:
        sys.exit(1)

    sym_non_para = [a for a in r1["results"] if a["is_centrally_symmetric"] and not a["is_parallelepiped"]]
    joint = {}
    v_range = sorted({a["V"] for a in sym_non_para})
    for a in sym_non_para:
        key = f"({a['c']},{a['c_pm']})"
        joint[key] = joint.get(key, 0) + 1

    print(
        f"[CROSSCHECK PASS] 0 disagreements across all {len(r1['results'])} bodies "
        f"({len(sym_non_para)} symmetric non-parallelepipeds across V in {v_range}; "
        f"joint (c, c_pm) = {dict(sorted(joint.items()))}; "
        f"c_pm>=8 exceptions = {r1['count_cpm_eq_8_sym_non_para']})."
    )


if __name__ == "__main__":
    main()
