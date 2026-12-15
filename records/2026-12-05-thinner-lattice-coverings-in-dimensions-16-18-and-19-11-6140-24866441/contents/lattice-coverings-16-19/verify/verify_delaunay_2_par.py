#!/usr/bin/env python3
"""Parallel driver for verify_delaunay_2.py (Type B symmetry-orbit certificates).

ORCHESTRATION ONLY.  Every mathematical check is done by the unmodified functions of verify_delaunay_2.py
(imported from the same directory): ExactFinckePohst, exact_circumcenter_polytope, verify_triangulation_homology,
bareiss_det_int, mat_mul_int, mat_transpose, compute_high_prec_metrics.  The per-orbit bodies of Pass 1 and Pass 2
of verify_delaunay_2.verify_orbit_cert are copied verbatim into worker functions and run over orbits with
multiprocessing; Pass 3 (reachability), lambda_1/kissing, the metrics and the claimed-metric cross-check are
identical.  Pure Python stdlib + exact integer/Fraction arithmetic.

Usage: verify_delaunay_2_par.py [--workers N] cert.json
"""
import json, os, sys, time
from collections import defaultdict
from fractions import Fraction
from multiprocessing import get_context

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import verify_delaunay_2 as V2

_W = {}


def _init_parent(cert):
    """Called once in the parent before fork; workers inherit _W (copy-on-write)."""
    n = int(cert["dim"])
    fp = V2.ExactFinckePohst(cert["G_num"], int(cert["G_den"]))
    _W.update(cert=cert, n=n, fp=fp, M=fp.M, D0=fp.D0, orbits=cert["polytope_orbits"])


def _pass1(oid):
    """Verbatim body of Pass 1 for one orbit."""
    t0 = time.time()
    orb = _W["orbits"][oid]; n = _W["n"]; fp = _W["fp"]; M = _W["M"]; D0 = _W["D0"]
    if orb.get("orbit_id", oid) != oid:
        raise ValueError(f"Orbit ID mismatch at index {oid}: got {orb.get('orbit_id')}")
    verts = orb["vertices_z"]
    tri = orb["triangulation_z"]
    # 1a. Exact circumcenter & circumradius
    c, r2 = V2.exact_circumcenter_polytope(verts, M, D0)
    # 1b. Complete exact Fincke-Pohst empty-sphere check
    interior, boundary = fp.enumerate_ellipsoid(c, r2, stop_on_strict_interior=True)
    if interior:
        raise ValueError(f"Orbit {oid} FAILED empty-sphere check: interior lattice point {interior[0]}")
    vset = set(tuple(v) for v in verts)
    bset = set(boundary)
    if vset != bset:
        raise ValueError(
            f"Orbit {oid} vertex set != exact sphere lattice points: "
            f"|cert|={len(vset)}, |sphere|={len(bset)}, missing={len(bset - vset)}, extra={len(vset - bset)}")
    # 1c. Exact oriented boundary-chain homology check => proves ALL facets of P_oid!
    _, facet_map = V2.verify_triangulation_homology(verts, tri, n)
    return oid, len(tri), r2, facet_map, time.time() - t0


def _pass2(oid):
    """Verbatim body of Pass 2 for one orbit (check_aut cache is per worker)."""
    t0 = time.time()
    n = _W["n"]; M = _W["M"]; orbits = _W["orbits"]; num_orbits = len(orbits)
    orbit_verts = _W["orbit_verts"]; orbit_facet_maps = _W["facet_maps"]
    verified_aut = _W.setdefault("verified_aut", {})

    def check_aut(U):
        key = tuple(tuple(row) for row in U)
        if key in verified_aut:
            return
        if len(U) != n or any(len(row) != n for row in U):
            raise ValueError("witness_U wrong dimensions")
        for row in U:
            for x in row:
                if not isinstance(x, int):
                    raise ValueError("witness_U contains non-integer")
        det = V2.bareiss_det_int(U)
        if abs(det) != 1:
            raise ValueError(f"witness_U not unimodular: det = {det}")
        UtMU = V2.mat_mul_int(V2.mat_mul_int(V2.mat_transpose(U), M), U)
        if UtMU != M:
            raise ValueError("witness_U does NOT preserve Gram matrix (U^T G U != G)!")
        verified_aut[key] = True

    orb = orbits[oid]
    verts = orbit_verts[oid]
    vset = set(tuple(v) for v in verts)
    true_facets = orbit_facet_maps[oid]
    idxset_to_plane = {f_idxs: plane for plane, f_idxs in true_facets.items()}
    assert len(idxset_to_plane) == len(true_facets), "Two distinct facet planes share identical vertex sets"
    cert_facets = orb["facets"]
    covered_facets = set()
    adj = set(); nver = 0; used_keys = set()
    for f_idx_in_list, fac in enumerate(cert_facets):
        f_idxs = frozenset(fac["facet_vertex_indices"])
        if f_idxs not in idxset_to_plane:
            raise ValueError(f"Orbit {oid} facet #{f_idx_in_list} vertex set {sorted(f_idxs)} is NOT a true facet of P_{oid}")
        if f_idxs in covered_facets:
            raise ValueError(f"Orbit {oid} lists duplicate facet {sorted(f_idxs)}")
        covered_facets.add(f_idxs)
        n_out, b_out = idxset_to_plane[f_idxs]
        nb_id = int(fac["neighbor_orbit"])
        if not (0 <= nb_id < num_orbits):
            raise ValueError(f"Orbit {oid} facet #{f_idx_in_list} invalid neighbor_orbit {nb_id}")
        U = fac["witness_U"]
        t = fac["witness_t"]
        if len(t) != n or any(not isinstance(x, int) for x in t):
            raise ValueError(f"Orbit {oid} facet #{f_idx_in_list} invalid witness_t")
        check_aut(U)
        used_keys.add(hash(tuple(tuple(row) for row in U)))
        nb_verts_img = set()
        for w in orbit_verts[nb_id]:
            img = tuple(sum(U[r][c] * w[c] for c in range(n)) + t[r] for r in range(n))
            nb_verts_img.add(img)
        f_vert_tuples = {tuple(verts[i]) for i in f_idxs}
        if not f_vert_tuples.issubset(nb_verts_img):
            raise ValueError(f"Orbit {oid} facet #{f_idx_in_list}: facet vertices NOT subset of neighbor image")
        if nb_verts_img == vset:
            raise ValueError(f"Orbit {oid} facet #{f_idx_in_list}: neighbor equals self!")
        outside_count = 0
        for w in nb_verts_img:
            dot = sum(n_out[j] * w[j] for j in range(n))
            if w in f_vert_tuples:
                if dot != b_out:
                    raise ValueError("Internal inconsistency: facet vertex not on plane")
            else:
                if dot <= b_out:
                    raise ValueError(
                        f"Orbit {oid} facet #{f_idx_in_list}: neighbor vertex {w} is NOT strictly "
                        f"on opposite side of facet (n_out.w = {dot} <= b_out = {b_out})!")
                outside_count += 1
        if outside_count == 0:
            raise ValueError(f"Orbit {oid} facet #{f_idx_in_list}: neighbor has no vertices outside facet")
        adj.add(nb_id)
        nver += 1
    if covered_facets != set(idxset_to_plane.keys()):
        missing = len(idxset_to_plane) - len(covered_facets)
        raise ValueError(f"Orbit {oid} MISSING {missing} true facets (incomplete facet closure!)")
    return oid, adj, nver, used_keys, time.time() - t0


def verify(path, workers):
    t0 = time.time()
    with open(path) as f:
        cert = json.load(f)
    n = int(cert["dim"])
    orbits = cert["polytope_orbits"]
    num_orbits = len(orbits)
    if num_orbits == 0:
        raise ValueError("Empty polytope_orbits")
    _init_parent(cert)
    fp = _W["fp"]
    ctx = get_context("fork")
    # Pass 1 (largest orbits first for load balance)
    order = sorted(range(num_orbits), key=lambda k: -len(orbits[k]["triangulation_z"]))
    res1 = {}
    with ctx.Pool(workers) as pool:
        for i, r in enumerate(pool.imap_unordered(_pass1, order, chunksize=1)):
            res1[r[0]] = r
            if (i + 1) % 200 == 0:
                print(f"  pass1 {i+1}/{num_orbits} t={time.time()-t0:.0f}s", flush=True)
    total_tri = sum(res1[k][1] for k in range(num_orbits))
    orbit_r2 = [res1[k][2] for k in range(num_orbits)]
    facet_maps = [res1[k][3] for k in range(num_orbits)]
    orbit_verts = [orb["vertices_z"] for orb in orbits]
    print(f"  pass1 done: {num_orbits} orbits empty-sphere Delaunay + homology OK, t={time.time()-t0:.0f}s", flush=True)
    # Pass 2
    adj = defaultdict(set); total_facets_verified = 0; aut_keys = set()
    order2 = sorted(range(num_orbits), key=lambda k: -len(orbits[k]["facets"]))
    _W["orbit_verts"] = orbit_verts
    _W["facet_maps"] = facet_maps
    with ctx.Pool(workers) as pool:
        for i, (oid, a, nv, keys, dt) in enumerate(pool.imap_unordered(_pass2, order2, chunksize=4)):
            adj[oid] |= a; total_facets_verified += nv; aut_keys |= keys
            if (i + 1) % 400 == 0:
                print(f"  pass2 {i+1}/{num_orbits} t={time.time()-t0:.0f}s", flush=True)
    print(f"  pass2 done: {total_facets_verified} facets verified, t={time.time()-t0:.0f}s", flush=True)
    # Pass 3: reachability (verbatim)
    visited = {0}
    queue = [0]
    while queue:
        u = queue.pop()
        for v in adj[u]:
            if v not in visited:
                visited.add(v)
                queue.append(v)
    if len(visited) != num_orbits:
        raise ValueError(f"Orbit graph disconnected: {len(visited)} of {num_orbits} orbits reachable from orbit 0")
    max_r2 = max(orbit_r2)
    l1_2, kissing, _ = fp.find_exact_shortest_vectors()
    theta_f, theta_s, gamma_f, gamma_s, gamma2_frac = V2.compute_high_prec_metrics(n, fp.det_G, max_r2, l1_2)
    res = {
        "cert_type": "symmetry_orbit_facet_closed", "dim": n, "status": "PASS",
        "det_G_exact": f"{fp.det_G.numerator}/{fp.det_G.denominator}",
        "num_orbits": num_orbits, "reachable_orbits": len(visited),
        "total_triangulation_simplices": total_tri, "total_facets_verified": total_facets_verified,
        "distinct_automorphisms_verified": len(aut_keys),
        "R_cov2_exact": f"{max_r2.numerator}/{max_r2.denominator}", "R_cov2_float": float(max_r2),
        "deepest_orbits": [k for k in range(num_orbits) if orbit_r2[k] == max_r2],
        "lambda1_2_exact": f"{l1_2.numerator}/{l1_2.denominator}", "lambda1_2_float": float(l1_2),
        "kissing": kissing, "theta_float": theta_f, "theta_str": theta_s,
        "gamma2_exact": f"{gamma2_frac.numerator}/{gamma2_frac.denominator}", "gamma_float": gamma_f,
        "gamma_str": gamma_s, "elapsed_sec": round(time.time() - t0, 3),
        "cert_file": os.path.basename(path), "cert_path": path,
    }
    # claimed-metric cross-check (verbatim logic of verify_certificate_file)
    claimed = cert.get("claimed_metrics") or cert.get("reported") or {}
    mismatches = []
    if "det_G_exact" in claimed and Fraction(claimed["det_G_exact"]) != Fraction(res["det_G_exact"]):
        mismatches.append("det_G")
    if "R_cov2_exact" in claimed and Fraction(claimed["R_cov2_exact"]) != Fraction(res["R_cov2_exact"]):
        mismatches.append("R_cov2")
    if "lambda1_2_exact" in claimed and Fraction(claimed["lambda1_2_exact"]) != Fraction(res["lambda1_2_exact"]):
        mismatches.append("lambda1_2")
    if "gamma2_exact" in claimed and Fraction(claimed["gamma2_exact"]) != Fraction(res["gamma2_exact"]):
        mismatches.append("gamma2")
    if "theta" in claimed and abs(float(claimed["theta"]) - res["theta_float"]) > 1e-6:
        mismatches.append(f"theta: claimed {claimed['theta']} != exact {res['theta_float']}")
    if "gamma" in claimed and abs(float(claimed["gamma"]) - res["gamma_float"]) > 1e-6:
        mismatches.append(f"gamma: claimed {claimed['gamma']} != exact {res['gamma_float']}")
    if "kissing" in claimed and int(claimed["kissing"]) != res["kissing"]:
        mismatches.append("kissing")
    res["claimed_mismatches"] = mismatches
    if mismatches:
        res["status"] = "FAIL_CLAIMED_MISMATCH"
    return res


def main():
    args = sys.argv[1:]; workers = 4; paths = []
    i = 0
    while i < len(args):
        if args[i] == "--workers":
            workers = int(args[i + 1]); i += 2
        else:
            paths.append(args[i]); i += 1
    ok_all = True; out = []
    for p in paths:
        print(f"[INDEP-VERIFY-PAR] Checking {os.path.basename(p)} with {workers} workers ...", flush=True)
        try:
            r = verify(p, workers)
            print(f"  => {r['status']} | dim={r['dim']} | Theta={r['theta_str']} | gamma={r['gamma_str']} | "
                  f"R2={r['R_cov2_exact']} | l1_2={r['lambda1_2_exact']} | kiss={r['kissing']} | t={r['elapsed_sec']}s", flush=True)
            ok_all &= (r["status"] == "PASS")
            out.append(r)
        except Exception as exc:
            ok_all = False
            print(f"  => FAIL_EXCEPTION: {exc!r}", flush=True)
            out.append({"cert_file": os.path.basename(p), "status": "FAIL", "error": repr(exc)})
    print(json.dumps(out, indent=2))
    sys.exit(0 if ok_all else 1)


if __name__ == "__main__":
    main()
