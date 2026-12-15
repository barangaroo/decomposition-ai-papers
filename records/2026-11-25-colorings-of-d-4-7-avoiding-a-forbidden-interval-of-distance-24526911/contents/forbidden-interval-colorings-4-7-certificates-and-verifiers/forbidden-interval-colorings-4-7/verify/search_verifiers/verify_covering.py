#!/usr/bin/env python3
"""
Independent Zero-Trust Pure-Stdlib Exact-Rational Covering & Packing-Covering Verifier.
Runs strictly under /usr/bin/python3 with ZERO third-party dependencies.

Given a candidate JSON with G_num/G_den (and/or B_num/B_den) and
certificate_hints.delaunay_simplices_z, proves with 100% exact Fraction arithmetic:
  (a) G symmetric positive definite and exact det(G)
  (b) Exact circumcenter c_i in Q^n and exact R_i^2 in Q of every simplex,
      verifying all n+1 vertices lie on ||v - c_i||_G^2 == R_i^2
  (c) Exact empty-sphere proof via independent pure-integer Fincke-Pohst:
      NO p in Z^n has ||p - c_i||_G^2 < R_i^2
  (d) Exact topological + volume completeness proof:
      - Every simplex has strictly positive orientation (det > 0) and is unique mod Z^n
      - Exact (n-1)-facet pairing mod Z^n: every facet has exactly ONE +1 and ONE -1 twin
      - Exact sum |det(Delta_i)| == n!
      Together, (b)+(c)+(d) mathematically prove the simplices tile R^n/Z^n with
      multiplicity 1 everywhere, every Voronoi vertex of V(0) is c_i - v for some
      (Delta_i, v), and R_cov^2 = max_i R_i^2 EXACTLY!
  (e) Independent exact Fincke-Pohst lambda_1^2 and certified 35-digit Theta & gamma.
"""

import json
import math
import os
import sys
import time
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_math import (
    ExactFinckePohst,
    compute_certified_theta_gamma,
    det_int_bareiss,
    parse_gram_and_basis,
    quad_form,
    solve_exact,
)


def _perm_sign_sort(vecs):
    """
    Sort list of integer tuples lexicographically and return (sorted_list, parity_sign).
    Parity sign is +1 for even number of inversions, -1 for odd.
    """
    m = len(vecs)
    inv = 0
    for i in range(m):
        vi = vecs[i]
        for j in range(i + 1, m):
            if vi > vecs[j]:
                inv += 1
    return sorted(vecs), (-1 if (inv & 1) else 1)


def _canon_point_mod_z(pt_q):
    """Canonical representative of pt_q in [0, 1)^n mod Z^n."""
    return tuple(x - math.floor(x) for x in pt_q)


def _solve_int_montante(A_int, b_int):
    """
    Exact fraction-free Montante (Bareiss-Jordan) integer linear solver for A_int * x = b_int.
    Returns (x_num_list, common_den_pos) such that x[i] = Fraction(x_num[i], common_den).
    Zero Fraction objects or GCDs inside the O(n^3) elimination loop!
    """
    n = len(A_int)
    M = [list(A_int[i]) + [b_int[i]] for i in range(n)]
    prev_pivot = 1
    for k in range(n):
        piv = None
        for r in range(k, n):
            if M[r][k] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix in _solve_int_montante")
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
        pk = M[k][k]
        Mk = M[k]
        for i in range(n):
            if i == k:
                continue
            Mi = M[i]
            mik = Mi[k]
            if i < k:
                Mi[i] = pk
            for j in range(k + 1, n + 1):
                Mi[j] = (Mi[j] * pk - mik * Mk[j]) // prev_pivot
            Mi[k] = 0
        prev_pivot = pk
    D = prev_pivot
    x_num = [M[i][n] for i in range(n)]
    if D < 0:
        D = -D
        x_num = [-v for v in x_num]
    # Reduce by overall gcd to keep integer sizes compact
    g = D
    for v in x_num:
        g = math.gcd(g, abs(v))
        if g == 1:
            break
    if g > 1:
        D //= g
        x_num = [v // g for v in x_num]
    return x_num, D


def _simplex_circumcenter_exact(G_int, G_den, verts_int):
    """
    Compute exact circumcenter c in Q^n and exact R^2 in Q of n-simplex verts_int = [v0,...,vn],
    using exact integer Gram matrix G_int (where G = G_int / G_den) and fraction-free Montante solve.
    Also verifies all n+1 vertices satisfy ||v_j - c||_G^2 == R^2 in exact integer arithmetic!
    """
    n = len(G_int)
    v0 = verts_int[0]
    edges = [[verts_int[j][k] - v0[k] for k in range(n)] for j in range(1, n + 1)]

    # System: 2 * (d_j^T G_int) w = d_j^T G_int d_j  for j=1..n  (G_den cancels!)
    A_int = []
    b_int = []
    for j in range(n):
        dj = edges[j]
        row_int = [sum(dj[r] * G_int[r][c] for r in range(n)) for c in range(n)]
        rhs_int = sum(row_int[c] * dj[c] for c in range(n))
        A_int.append([2 * x for x in row_int])
        b_int.append(rhs_int)

    w_num, w_den = _solve_int_montante(A_int, b_int)
    c = tuple(Fraction(v0[k] * w_den + w_num[k], w_den) for k in range(n))

    def _q_int(vec_num):
        tot = 0
        for i in range(n):
            vi = vec_num[i]
            if vi == 0:
                continue
            row = G_int[i]
            tot += vi * vi * row[i]
            for j in range(i + 1, n):
                vj = vec_num[j]
                if vj != 0:
                    tot += 2 * vi * vj * row[j]
        return tot

    r2_num = _q_int(w_num)
    if r2_num <= 0:
        raise ValueError(f"Non-positive circumradius squared: {r2_num}")
    R2 = Fraction(r2_num, w_den * w_den * G_den)

    # Adversarial check: every single vertex must lie at exact squared distance R2 from c!
    # diff_j = v_j - c = (v_j - v_0) - w = (w_den * d_j - w_num) / w_den
    for j in range(n):
        dj = edges[j]
        diff_num = [w_den * dj[k] - w_num[k] for k in range(n)]
        if _q_int(diff_num) != r2_num:
            raise ValueError(
                f"Vertex {j + 1} not on circumsphere: ||v - c||_G^2 != R^2 = {R2}"
            )
    return c, R2


def certify_delaunay_tiling(G, simplices_z, fp=None):
    """
    Full exact rational certification of a Delaunay simplicial tiling of R^n / Z^n.
    Returns a detailed dictionary including:
      - det_G, R_cov2, unique_polytopes, voronoi_vertices_q, polytope_stars_around_0
    Raises ValueError on ANY mathematical failure.
    """
    t0 = time.time()
    n = len(G)
    if fp is None:
        fp = ExactFinckePohst(G)
    det_G = fp.det_G

    if not simplices_z or not isinstance(simplices_z, list):
        raise ValueError("delaunay_simplices_z must be a non-empty list of simplices")

    from exact_math import lcm_list
    G_den_common = lcm_list([G[i][j].denominator for i in range(n) for j in range(n)])
    G_int = [[(G[i][j] * G_den_common).numerator for j in range(n)] for i in range(n)]

    total_det = 0
    seen_simplices = set()
    facets = {}  # facet_key -> list of (simplex_idx, orient_sign)
    unique_spheres = {}  # (c_mod_z, R2) -> (c_rep, R2, simplex_indices)
    oriented_simplices = []
    simplex_centers = []
    simplex_R2s = []

    for idx, raw_simp in enumerate(simplices_z):
        if len(raw_simp) != n + 1:
            raise ValueError(f"Simplex {idx} has {len(raw_simp)} vertices, expected {n + 1}")
        verts = []
        for v in raw_simp:
            if len(v) != n:
                raise ValueError(f"Simplex {idx} vertex has length {len(v)}, expected {n}")
            if not all(isinstance(x, int) and not isinstance(x, bool) for x in v):
                raise ValueError(f"Simplex {idx} contains non-integer coordinate: {v}")
            verts.append(tuple(int(x) for x in v))

        # Check distinct vertices and compute exact edge determinant
        v0 = verts[0]
        edge_cols = [[verts[j][r] - v0[r] for j in range(1, n + 1)] for r in range(n)]
        d = det_int_bareiss(edge_cols)
        if d == 0:
            raise ValueError(f"Simplex {idx} is degenerate (det == 0): {verts}")
        if d < 0:
            # Positively orient by swapping verts[0] and verts[1]
            verts[0], verts[1] = verts[1], verts[0]
            d = -d

        # Check uniqueness of simplex translation class mod Z^n
        vs = sorted(verts)
        s_key = tuple(tuple(vs[m][k] - vs[0][k] for k in range(n)) for m in range(1, n + 1))
        if s_key in seen_simplices:
            raise ValueError(f"Duplicate simplex translation class mod Z^n at index {idx}")
        seen_simplices.add(s_key)

        total_det += d
        oriented_simplices.append(verts)

        # Record all n+1 oriented (n-1)-facets mod Z^n
        for j in range(n + 1):
            f_verts = [verts[m] for m in range(n + 1) if m != j]
            f_sorted, p_sign = _perm_sign_sort(f_verts)
            orient = (-1 if (j & 1) else 1) * p_sign
            f0 = f_sorted[0]
            f_key = tuple(tuple(f_sorted[m][k] - f0[k] for k in range(n)) for m in range(1, n))
            facets.setdefault(f_key, []).append((idx, orient))

        # Exact circumcenter and R^2
        c, R2 = _simplex_circumcenter_exact(G_int, G_den_common, verts)
        simplex_centers.append(c)
        simplex_R2s.append(R2)

        ck = (_canon_point_mod_z(c), R2)
        if ck not in unique_spheres:
            unique_spheres[ck] = [c, R2, [idx]]
        else:
            unique_spheres[ck][2].append(idx)

    # Check (d.1) Exact volume completeness
    n_fact = math.factorial(n)
    if total_det != n_fact:
        raise ValueError(
            f"VOLUME COMPLETENESS FAILED: sum |det(Delta_i)| = {total_det} != {n}! = {n_fact}"
        )

    # Check (d.2) Exact (n-1)-facet pairing mod Z^n
    bad_facets = []
    for f_key, inc in facets.items():
        if len(inc) != 2 or (inc[0][1] + inc[1][1] != 0):
            bad_facets.append((len(inc), [s for _, s in inc]))
            if len(bad_facets) >= 5:
                break
    if bad_facets:
        raise ValueError(
            f"FACET PAIRING FAILED mod Z^n (gaps/overlaps exist)! Sample bad facets (count, signs): {bad_facets}"
        )

    # Check (c) Exact empty-sphere proof for every unique circumsphere mod Z^n
    R_cov2 = Fraction(0)
    worst_center = None
    for (c_mod, R2), (c_rep, _, s_indices) in unique_spheres.items():
        if R2 > R_cov2:
            R_cov2 = R2
            worst_center = c_rep
        viol = fp.enumerate_shifted(c_rep, R2, strict=True, limit=1)
        if viol:
            p_bad, d2_bad = viol[0]
            raise ValueError(
                f"EMPTY-SPHERE VIOLATION for sphere of simplices {s_indices[:5]}: "
                f"lattice point {p_bad} has ||p - c||_G^2 = {d2_bad} < R^2 = {R2}!"
            )

    # Extract 100% certified complete set of Voronoi vertices of V(0)
    # and the exact Delaunay polytopes incident to 0 (grouped by exact circumcenter c - v).
    # Note: because every vertex of simplex idx was already verified to satisfy ||u - c||_G^2 == R2,
    # shifting by -shift_v guarantees ||(u - shift_v) - (c - shift_v)||_G^2 == R2 == ||0 - c0||_G^2!
    voronoi_polytopes_0 = {}  # c0 -> set of integer vertices
    voronoi_r2_0 = {}         # c0 -> R2 (for O(1) merge consistency check)
    for idx, verts in enumerate(oriented_simplices):
        c = simplex_centers[idx]
        r2 = simplex_R2s[idx]
        for shift_v in verts:
            c0 = tuple(c[k] - Fraction(shift_v[k]) for k in range(n))
            if c0 in voronoi_r2_0:
                if voronoi_r2_0[c0] != r2:
                    raise ValueError(f"Internal polytope merge R^2 inconsistency at center {c0}")
                pset = voronoi_polytopes_0[c0]
            else:
                voronoi_r2_0[c0] = r2
                pset = set()
                voronoi_polytopes_0[c0] = pset
            for u in verts:
                pset.add(tuple(u[k] - shift_v[k] for k in range(n)))

    max_v_r2 = max(voronoi_r2_0.values())
    if max_v_r2 != R_cov2:
        raise ValueError(f"Internal max Voronoi vertex norm mismatch: {max_v_r2} != {R_cov2}")

    return {
        "dim": n,
        "det_G": det_G,
        "R_cov2": R_cov2,
        "worst_center_q": worst_center,
        "num_simplices": len(oriented_simplices),
        "num_unique_spheres_mod_Z": len(unique_spheres),
        "num_facets_mod_Z": len(facets),
        "num_voronoi_vertices": len(voronoi_polytopes_0),
        "voronoi_vertices_q": list(voronoi_polytopes_0.keys()),
        "delaunay_polytopes_around_0": voronoi_polytopes_0,
        "elapsed_sec": round(time.time() - t0, 4),
    }


def verify_covering_dict(data):
    """Verify a covering / packing-covering candidate JSON dictionary."""
    t0 = time.time()
    report = {
        "verifier": "verify_covering.py (pure stdlib exact Fraction)",
        "name": data.get("name", "unnamed"),
        "problem": data.get("problem", "covering"),
        "verdict": "FAIL",
        "errors": [],
        "warnings": [],
    }

    try:
        G, B, n = parse_gram_and_basis(data)
        if "dim" in data and int(data["dim"]) != n:
            raise ValueError(f"Declared dim={data['dim']} != matrix dim={n}")

        fp = ExactFinckePohst(G)
        det_G = fp.det_G

        hints = data.get("certificate_hints") or {}
        simplices_z = hints.get("delaunay_simplices_z")
        if not simplices_z:
            raise ValueError("Missing certificate_hints.delaunay_simplices_z (required for exact covering proof)")

        tiling = certify_delaunay_tiling(G, simplices_z, fp=fp)
        R_cov2 = tiling["R_cov2"]

        # Independent exact Fincke-Pohst shortest vector length lambda_1^2
        lambda1_2, short_vecs = fp.shortest_vectors()
        kissing = len(short_vecs)

        theta_str, gamma_str = compute_certified_theta_gamma(n, R_cov2, lambda1_2, det_G, digits=35)

        report["certified"] = {
            "dim": n,
            "det_G_exact": f"{det_G.numerator}/{det_G.denominator}",
            "R_cov2_exact": f"{R_cov2.numerator}/{R_cov2.denominator}",
            "lambda1_2_exact": f"{lambda1_2.numerator}/{lambda1_2.denominator}",
            "kissing_number": kissing,
            "theta_35digits": theta_str,
            "gamma_35digits": gamma_str,
            "theta_float": float(theta_str),
            "gamma_float": float(gamma_str),
            "num_simplices": tiling["num_simplices"],
            "num_unique_spheres_mod_Z": tiling["num_unique_spheres_mod_Z"],
            "num_facets_mod_Z": tiling["num_facets_mod_Z"],
            "num_voronoi_vertices": tiling["num_voronoi_vertices"],
            "sum_abs_det_equals_n_fact": True,
            "facet_pairing_exact": True,
            "empty_sphere_exact": True,
        }

        # Cross-check claimed_metrics if provided
        claimed = data.get("claimed_metrics") or {}
        if claimed.get("R_cov2_exact"):
            c_r2 = Fraction(claimed["R_cov2_exact"])
            if c_r2 != R_cov2:
                report["warnings"].append(
                    f"Claimed R_cov2_exact={c_r2} != certified {R_cov2}"
                )
        if claimed.get("lambda1_2_exact"):
            c_l2 = Fraction(claimed["lambda1_2_exact"])
            if c_l2 != lambda1_2:
                report["warnings"].append(
                    f"Claimed lambda1_2_exact={c_l2} != certified {lambda1_2}"
                )
        if claimed.get("det_G_exact"):
            c_dg = Fraction(claimed["det_G_exact"])
            if c_dg != det_G:
                report["warnings"].append(
                    f"Claimed det_G_exact={c_dg} != certified {det_G}"
                )
        if claimed.get("theta"):
            diff = abs(float(claimed["theta"]) - float(theta_str))
            if diff > 1e-4:
                report["warnings"].append(
                    f"Claimed theta={claimed['theta']} differs from certified {theta_str[:12]} by {diff:.3e}"
                )
        if claimed.get("gamma"):
            diff = abs(float(claimed["gamma"]) - float(gamma_str))
            if diff > 1e-4:
                report["warnings"].append(
                    f"Claimed gamma={claimed['gamma']} differs from certified {gamma_str[:12]} by {diff:.3e} (check 2*R/l1 vs R/l1 convention!)"
                )

        # Baseline comparison against verify/baselines.json
        bl_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "baselines.json")
        if os.path.exists(bl_path):
            with open(bl_path, "r") as f:
                bl = json.load(f)
            sdim = str(n)
            comp = {}
            if sdim in bl.get("covering_density_Theta", {}):
                rec = bl["covering_density_Theta"][sdim]
                comp["covering_baseline"] = rec["value"]
                comp["covering_baseline_lattice"] = rec["world_record_lattice"]
                comp["beats_covering_record"] = float(theta_str) < rec["value"] - 1e-9
            if sdim in bl.get("packing_covering_gamma", {}):
                rec = bl["packing_covering_gamma"][sdim]
                comp["gamma_baseline"] = rec["value"]
                comp["gamma_baseline_lattice"] = rec["world_record_lattice"]
                comp["beats_gamma_record"] = float(gamma_str) < rec["value"] - 1e-9
            report["baseline_comparison"] = comp

        report["verdict"] = "PASS"
    except Exception as exc:
        report["errors"].append(str(exc))
        report["verdict"] = "FAIL"

    report["total_elapsed_sec"] = round(time.time() - t0, 4)
    return report


def main():
    if len(sys.argv) < 2:
        print("Usage: /usr/bin/python3 verify_covering.py <candidate.json> [--out report.json]")
        sys.exit(2)
    cand_path = sys.argv[1]
    out_path = None
    if len(sys.argv) >= 4 and sys.argv[2] == "--out":
        out_path = sys.argv[3]

    with open(cand_path, "r") as f:
        data = json.load(f)
    report = verify_covering_dict(data)
    text = json.dumps(report, indent=2)
    print(text)
    if out_path:
        with open(out_path, "w") as f:
            f.write(text + "\n")
    sys.exit(0 if report["verdict"] == "PASS" else 1)


if __name__ == "__main__":
    main()
