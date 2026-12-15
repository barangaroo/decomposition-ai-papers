#!/usr/bin/env python3
"""
Independent Zero-Trust Pure-Stdlib Exact-Rational Symmetry-Orbit Delaunay Verifier.
Runs strictly under /usr/bin/python3 with ZERO third-party dependencies.

Proves R_cov^2(Lambda), lambda_1^2(Lambda), det(G), Theta(Lambda), and gamma(Lambda)
for high-dimensional symmetric lattices (e.g., 9D, 10D E8-laminations) via the
Delone-Voronoi Connectedness Theorem in 100% exact integer / Fraction arithmetic:

  (a) G symmetric positive definite and exact det(G)
  (b) Independent exact integer Fincke-Pohst lambda_1^2 and kissing number
  (c) For EVERY orbit representative polytope P_i:
      - Exact circumcenter c_i in Q^n and R_i^2 in Q_{>0}
      - Exact MAXIMAL EMPTY-SPHERE proof (Fincke-Pohst strict=False):
        NO lattice point has ||p - c_i||_G^2 < R_i^2 AND the exact set of
        lattice points on ||p - c_i||_G^2 == R_i^2 EQUALS P_i's vertices_z!
  (d) Exact BOUNDARY COMPLETENESS proof for EVERY P_i via triangulation_z:
      - Every simplex in triangulation_z has vertices in V_i, positive orientation
        (det > 0), and is unique
      - Every internal (n-1)-simplex cancels (1 +1 and 1 -1)
      - Every surviving boundary (n-1)-simplex S lies on an exact primitive integer
        outward supporting hyperplane a^T x <= b of ALL vertices V_i!
      - This proves supp(dC) == dP_i with multiplicity 1 inside P_i, so EVERY
        (n-1)-facet of P_i is discovered with ZERO possibility of omitted facets!
  (e) Exact WITNESS FACET-FLIP CLOSURE mod Aut(G) x| Z^n:
      - Every discovered facet (a, b, F_verts) of every P_i has a witness
        (neighbor_orbit, witness_U, witness_t) where:
        * witness_U in Z^{n x n}, |det(witness_U)| == 1, U^T G U == G (exact isometry!)
        * witness_t in Z^n
        * V' = {U v + t : v in V_{nbr}} satisfies:
            {v' in V' : a^T v' == b} == F_verts
            and a^T v' > b STRICTLY for ALL v' in V' \ F_verts!
  Together, (a)+(c)+(d)+(e) prove by Delone connectedness that the Aut(G) x| Z^n
  orbits of {P_i} exhaust the ENTIRE Delaunay tessellation of R^n, hence
  R_cov^2 = max_i R_i^2 with 100% mathematical certainty!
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
    lcm_list,
    parse_gram_and_basis,
)
from verify_covering import _perm_sign_sort, _simplex_circumcenter_exact


def _exact_facet_hyperplane(facet_verts, opp_vert):
    """
    Given n affinely independent integer vertices u_0..u_{n-1} of an (n-1)-simplex
    and an opposite integer vertex v_opp, compute the exact primitive integer outward
    normal a in Z^n and integer offset b = a^T u_0 such that:
      a^T u_j == b  for all j=0..n-1
      a^T v_opp < b (strictly inward!)
    Uses exact cofactor / nullspace via Fraction-free Montante on the (n-1) x n edge matrix.
    """
    n = len(opp_vert)
    u0 = facet_verts[0]
    # (n-1) x n integer matrix E whose rows are u_j - u_0 (j=1..n-1)
    rows = [[facet_verts[j][c] - u0[c] for c in range(n)] for j in range(1, n)]

    # Compute exact nullspace vector a via n signed (n-1)x(n-1) Bareiss minors:
    # a[c] = (-1)^c * det(rows without column c)
    # Wait: for n=9..10, computing n determinants of (n-1)x(n-1) matrices is super fast,
    # OR even faster: Gaussian elimination in Fraction? Let's use Fraction RREF on (n-1) x n
    # which is O(n^3) instead of O(n^4)!
    M = [[Fraction(x) for x in r] for r in rows]
    piv_cols = []
    r = 0
    for col in range(n):
        if r >= n - 1:
            break
        piv = None
        for rr in range(r, n - 1):
            if M[rr][col] != 0:
                piv = rr
                break
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        pv = M[r][col]
        Mr = M[r]
        for j in range(col, n):
            Mr[j] /= pv
        for rr in range(n - 1):
            if rr != r and M[rr][col] != 0:
                f = M[rr][col]
                Mrr = M[rr]
                for j in range(col, n):
                    Mrr[j] -= f * Mr[j]
        piv_cols.append(col)
        r += 1

    if len(piv_cols) != n - 1:
        raise ValueError("Degenerate (n-1)-facet: rank < n - 1")

    piv_set = set(piv_cols)
    free_col = [c for c in range(n) if c not in piv_set][0]

    # Nullspace vector: x[free_col] = 1, x[piv_cols[i]] = -M[i][free_col]
    vec_q = [Fraction(0)] * n
    vec_q[free_col] = Fraction(1)
    for i, pc in enumerate(piv_cols):
        vec_q[pc] = -M[i][free_col]

    # Clear denominators and reduce by gcd to primitive integer normal
    cd = lcm_list([x.denominator for x in vec_q])
    a = [(x * cd).numerator for x in vec_q]
    g = 0
    for v in a:
        g = math.gcd(g, abs(v))
    if g > 1:
        a = [v // g for v in a]

    b = sum(a[c] * u0[c] for c in range(n))
    # Verify orthogonality to all u_j
    for j in range(1, n):
        if sum(a[c] * facet_verts[j][c] for c in range(n)) != b:
            raise ValueError("Internal error: facet normal not orthogonal to facet")

    opp_val = sum(a[c] * opp_vert[c] for c in range(n))
    if opp_val == b:
        raise ValueError("Degenerate simplex: opposite vertex lies on facet hyperplane")
    if opp_val > b:
        a = [-v for v in a]
        b = -b

    return tuple(a), b


def verify_covering_orbit_dict(data):
    """Independent pure-stdlib exact rational verification of a symmetry-orbit facet-closed certificate."""
    t0 = time.time()
    report = {
        "verifier": "verify_covering_orbit.py (pure stdlib exact Fraction Delone facet-closure)",
        "name": data.get("name", "unnamed"),
        "problem": data.get("problem", "packing_covering"),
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

        G_den_common = lcm_list([G[i][j].denominator for i in range(n) for j in range(n)])
        G_int = [[(G[i][j] * G_den_common).numerator for j in range(n)] for i in range(n)]

        orbits = data.get("polytope_orbits")
        if not orbits or not isinstance(orbits, list):
            raise ValueError("Missing or empty polytope_orbits list")

        num_orbits = len(orbits)
        orbit_verts = []     # list of list of int tuples
        orbit_vert_sets = [] # list of frozenset of int tuples
        orbit_centers = []
        orbit_R2s = []
        orbit_discovered_facets = []  # list of dict: F_verts_frozenset -> (a_tuple, b_int)

        # ---- Step 1: Verify every orbit polytope's exact maximal empty sphere & complete boundary ----
        for oi, orb in enumerate(orbits):
            if orb.get("orbit_id", oi) != oi:
                raise ValueError(f"Orbit index mismatch: expected {oi}, got {orb.get('orbit_id')}")

            raw_verts = orb.get("vertices_z")
            if not raw_verts or len(raw_verts) < n + 1:
                raise ValueError(f"Orbit {oi} has fewer than n+1 vertices")
            verts = []
            for v in raw_verts:
                if len(v) != n or not all(isinstance(x, int) and not isinstance(x, bool) for x in v):
                    raise ValueError(f"Orbit {oi} has invalid integer vertex: {v}")
                verts.append(tuple(int(x) for x in v))
            vset = frozenset(verts)
            if len(vset) != len(verts):
                raise ValueError(f"Orbit {oi} has duplicate vertices")

            triang = orb.get("triangulation_z")
            if not triang or not isinstance(triang, list):
                raise ValueError(f"Orbit {oi} missing triangulation_z")

            # Compute exact circumcenter & R^2 from first simplex
            first_simp = [tuple(int(x) for x in v) for v in triang[0]]
            c_i, R2_i = _simplex_circumcenter_exact(G_int, G_den_common, first_simp)

            # EXACT MAXIMAL EMPTY-SPHERE PROOF (strict=False!):
            # Enumerate ALL lattice points with ||p - c_i||_G^2 <= R2_i
            all_le = fp.enumerate_shifted(c_i, R2_i, strict=False)
            on_sphere = set()
            for p, d2 in all_le:
                if d2 < R2_i:
                    raise ValueError(
                        f"Orbit {oi} EMPTY-SPHERE VIOLATION: lattice point {p} has ||p - c||_G^2 = {d2} < R^2 = {R2_i}!"
                    )
                on_sphere.add(p)

            if on_sphere != vset:
                missing = on_sphere - vset
                extra = vset - on_sphere
                raise ValueError(
                    f"Orbit {oi} VERTEX-SET MISMATCH vs exact circumsphere! "
                    f"missing_on_sphere={len(missing)} (e.g. {list(missing)[:3]}), "
                    f"not_on_sphere={len(extra)} (e.g. {list(extra)[:3]})"
                )

            # EXACT BOUNDARY COMPLETENESS PROOF via triangulation_z
            seen_tri = set()
            facet_inc = {}  # sorted_tuple_of_n_verts -> list of (orient_sign, opp_vert)
            used_verts = set()

            for tidx, raw_s in enumerate(triang):
                if len(raw_s) != n + 1:
                    raise ValueError(f"Orbit {oi} simplex {tidx} has {len(raw_s)} verts != {n + 1}")
                s_verts = []
                for v in raw_s:
                    if len(v) != n or not all(isinstance(x, int) and not isinstance(x, bool) for x in v):
                        raise ValueError(f"Orbit {oi} simplex {tidx} has non-int vertex")
                    vt = tuple(int(x) for x in v)
                    if vt not in vset:
                        raise ValueError(f"Orbit {oi} simplex {tidx} vertex {vt} not in polytope vertices_z")
                    s_verts.append(vt)
                    used_verts.add(vt)

                v0 = s_verts[0]
                edge_cols = [[s_verts[j][r] - v0[r] for j in range(1, n + 1)] for r in range(n)]
                d = det_int_bareiss(edge_cols)
                if d == 0:
                    raise ValueError(f"Orbit {oi} simplex {tidx} is degenerate (det == 0)")
                if d < 0:
                    s_verts[0], s_verts[1] = s_verts[1], s_verts[0]

                s_key = tuple(sorted(s_verts))
                if s_key in seen_tri:
                    raise ValueError(f"Orbit {oi} duplicate simplex in triangulation_z at {tidx}")
                seen_tri.add(s_key)

                # Record exact (n-1)-facets in R^n (NOT mod Z^n!)
                for j in range(n + 1):
                    f_verts = [s_verts[m] for m in range(n + 1) if m != j]
                    f_sorted, p_sign = _perm_sign_sort(f_verts)
                    orient = (-1 if (j & 1) else 1) * p_sign
                    facet_inc.setdefault(tuple(f_sorted), []).append((orient, s_verts[j]))

            if used_verts != vset:
                raise ValueError(f"Orbit {oi} triangulation_z omits {len(vset - used_verts)} polytope vertices")

            # Verify internal cancellation & supporting hyperplane property of ALL surviving boundary simplices!
            discovered = {}  # F_verts_frozenset -> (a_tuple, b_int)
            num_bdry_simps = 0
            for f_key, inc in facet_inc.items():
                if len(inc) == 2:
                    if inc[0][0] + inc[1][0] != 0:
                        raise ValueError(
                            f"Orbit {oi} overlapping internal triangulation facet with same signs {inc}"
                        )
                    continue
                elif len(inc) == 1:
                    num_bdry_simps += 1
                    _, opp_v = inc[0]
                    a, b = _exact_facet_hyperplane(f_key, opp_v)
                    # Verify a^T v <= b for ALL v in V_i!
                    on_hp = []
                    for v in verts:
                        val = sum(a[c] * v[c] for c in range(n))
                        if val > b:
                            raise ValueError(
                                f"Orbit {oi} BOUNDARY SIMPLEX NOT ON dP_i! "
                                f"Vertex {v} violates a^T v = {val} > b = {b} (incomplete/non-convex triangulation!)"
                            )
                        elif val == b:
                            on_hp.append(v)
                    F_set = frozenset(on_hp)
                    if F_set in discovered:
                        if discovered[F_set] != (a, b):
                            raise ValueError(f"Orbit {oi} inconsistent facet hyperplane for same facet vertex set")
                    else:
                        discovered[F_set] = (a, b)
                else:
                    raise ValueError(f"Orbit {oi} non-manifold triangulation facet with {len(inc)} incidences")

            if num_bdry_simps == 0 or not discovered:
                raise ValueError(f"Orbit {oi} triangulation has empty boundary!")

            orbit_verts.append(verts)
            orbit_vert_sets.append(vset)
            orbit_centers.append(c_i)
            orbit_R2s.append(R2_i)
            orbit_discovered_facets.append(discovered)

        # ---- Step 2: Verify EXACT WITNESS FACET-FLIP CLOSURE for EVERY discovered facet ----
        # Cache verified lattice isometries U in Aut(G) so each unique U is checked once in exact ints
        verified_U_cache = set()
        total_verified_facets = 0

        def _verify_isometry(U_raw):
            if len(U_raw) != n or any(len(row) != n for row in U_raw):
                raise ValueError("witness_U has wrong shape")
            U_tup = tuple(tuple(int(x) for x in row) for row in U_raw)
            if not all(isinstance(x, int) and not isinstance(x, bool) for row in U_raw for x in row):
                raise ValueError("witness_U contains non-integer entry")
            if U_tup in verified_U_cache:
                return U_tup
            # Check |det(U)| == 1
            det_u = det_int_bareiss(U_tup)
            if abs(det_u) != 1:
                raise ValueError(f"witness_U is NOT unimodular: det = {det_u}")
            # Check U^T G_int U == G_int (exact integer equality!)
            # First compute GU = G_int * U
            GU = [
                [sum(G_int[r][m] * U_tup[m][c] for m in range(n)) for c in range(n)]
                for r in range(n)
            ]
            for i in range(n):
                for j in range(i, n):
                    val = sum(U_tup[r][i] * GU[r][j] for r in range(n))
                    if val != G_int[i][j]:
                        raise ValueError(
                            f"witness_U is NOT an isometry of G: (U^T G U)[{i},{j}]={val} != G[{i},{j}]={G_int[i][j]}"
                        )
            verified_U_cache.add(U_tup)
            return U_tup

        for oi, orb in enumerate(orbits):
            verts = orbit_verts[oi]
            discovered = orbit_discovered_facets[oi]
            raw_facets = orb.get("facets") or []

            # Build map from submitted facet vertex frozenset -> witness record
            sub_map = {}
            for fidx, fobj in enumerate(raw_facets):
                f_idxs = fobj.get("facet_vertex_indices")
                if not f_idxs:
                    raise ValueError(f"Orbit {oi} facet {fidx} missing facet_vertex_indices")
                f_set = frozenset(verts[idx] for idx in f_idxs)
                sub_map[f_set] = fobj

            # CRITICAL CHECK: EVERY SINGLE discovered facet of dP_i MUST have a witness!
            missing_facets = [F for F in discovered if F not in sub_map]
            if missing_facets:
                raise ValueError(
                    f"Orbit {oi} MISSING {len(missing_facets)} FACET WITNESSES out of {len(discovered)} exact facets!"
                )

            for F_set, (a, b) in discovered.items():
                fobj = sub_map[F_set]
                nbr_id = fobj.get("neighbor_orbit")
                if not isinstance(nbr_id, int) or nbr_id < 0 or nbr_id >= num_orbits:
                    raise ValueError(f"Orbit {oi} invalid neighbor_orbit={nbr_id}")

                U = _verify_isometry(fobj["witness_U"])
                t_raw = fobj["witness_t"]
                if len(t_raw) != n or not all(isinstance(x, int) and not isinstance(x, bool) for x in t_raw):
                    raise ValueError(f"Orbit {oi} invalid integer witness_t={t_raw}")
                t_vec = tuple(int(x) for x in t_raw)

                # Transform neighbor orbit vertices: v' = U * v + t
                nbr_verts = orbit_verts[nbr_id]
                v_prime_on_hp = set()
                num_strict_opposite = 0
                for v in nbr_verts:
                    vp = tuple(sum(U[r][c] * v[c] for c in range(n)) + t_vec[r] for r in range(n))
                    val = sum(a[r] * vp[r] for r in range(n))
                    if val < b:
                        raise ValueError(
                            f"Orbit {oi} witness (nbr={nbr_id}) NOT on opposite side of facet! "
                            f"a^T v' = {val} < b = {b}"
                        )
                    elif val == b:
                        v_prime_on_hp.add(vp)
                    else:
                        num_strict_opposite += 1

                if v_prime_on_hp != F_set:
                    raise ValueError(
                        f"Orbit {oi} witness (nbr={nbr_id}) facet vertex mismatch: "
                        f"|V' cap H|={len(v_prime_on_hp)} vs |F|={len(F_set)}"
                    )
                if num_strict_opposite == 0:
                    raise ValueError(f"Orbit {oi} witness (nbr={nbr_id}) has no vertices strictly across facet!")

                total_verified_facets += 1

        # ---- Step 3: Exact R_cov^2, independent exact lambda_1^2, 35-digit Theta & gamma ----
        R_cov2 = max(orbit_R2s)
        lambda1_2, short_vecs = fp.shortest_vectors()
        kissing = len(short_vecs)
        theta_str, gamma_str = compute_certified_theta_gamma(n, R_cov2, lambda1_2, det_G, digits=35)

        report["certified"] = {
            "dim": n,
            "certificate_type": "symmetry_orbit_facet_closed",
            "det_G_exact": f"{det_G.numerator}/{det_G.denominator}",
            "R_cov2_exact": f"{R_cov2.numerator}/{R_cov2.denominator}",
            "lambda1_2_exact": f"{lambda1_2.numerator}/{lambda1_2.denominator}",
            "gamma2_exact": f"{(4 * R_cov2 / lambda1_2).numerator}/{(4 * R_cov2 / lambda1_2).denominator}",
            "kissing_number": kissing,
            "theta_35digits": theta_str,
            "gamma_35digits": gamma_str,
            "theta_float": float(theta_str),
            "gamma_float": float(gamma_str),
            "num_orbits": num_orbits,
            "unique_verified_isometries": len(verified_U_cache),
            "total_verified_facets": total_verified_facets,
            "orbit_R2s_exact": [f"{r.numerator}/{r.denominator}" for r in orbit_R2s],
            "maximal_empty_spheres_exact": True,
            "boundary_completeness_exact": True,
            "facet_flip_closure_exact": True,
        }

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
        print("Usage: /usr/bin/python3 verify_covering_orbit.py <orbit_cert.json> [--out report.json]")
        sys.exit(2)
    cand_path = sys.argv[1]
    out_path = None
    if len(sys.argv) >= 4 and sys.argv[2] == "--out":
        out_path = sys.argv[3]

    with open(cand_path, "r") as f:
        data = json.load(f)
    report = verify_covering_orbit_dict(data)
    text = json.dumps(report, indent=2)
    print(text)
    if out_path:
        with open(out_path, "w") as f:
            f.write(text + "\n")
    sys.exit(0 if report["verdict"] == "PASS" else 1)


if __name__ == "__main__":
    main()
