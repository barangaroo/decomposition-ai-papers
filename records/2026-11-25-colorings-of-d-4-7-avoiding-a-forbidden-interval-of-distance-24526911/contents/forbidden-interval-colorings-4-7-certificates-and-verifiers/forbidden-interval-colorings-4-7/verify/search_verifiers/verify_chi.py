#!/usr/bin/env python3
"""
Independent Zero-Trust Pure-Stdlib Exact-Rational Verifier for chi(R^d, [1, ell]).
Runs strictly under /usr/bin/python3 with ZERO third-party dependencies.

Supports BOTH:
  - Mode 1 (General non-first-kind lattice): Exact Delaunay simplicial tiling
    certificate (`delaunay_simplices_z`), proved airtight via verify_covering.py,
    yielding the 100% certified complete list of Voronoi vertices Vert(V(0)).
  - Mode 2 (Voronoi first-kind graphic zonotope): Strictly proves Selling
    parameters p_{ab} >= 0 in exact Fraction (optionally under a verified
    unimodular superbase transform `superbase_T_int`), proves exact R_cov^2
    over all d!/2 cyclic-reversal permutation classes of the graphic zonotope,
    and evaluates exact support function h_{2V}(u) = sum_{a<b} p_{ab} |u_a - u_b|.

For ANY sublattice S = B H Z^d (H_int in Z^{d x d}, k = |det H| > 0) and
forbidden interval [1, ell] (exact rational ell >= 1):
  1. Proves exact D^2 = 4 R_cov^2 in Q_{>0}.
  2. Enumerates EVERY nonzero sublattice point s = H z in S \ {0} satisfying
     ||s||_G^2 <= (1 + ell)^2 D^2 via 100% exact integer Fincke-Pohst on G_S = H^T G H.
     (Any s with ||s||_G > (1 + ell) D automatically satisfies d(s, 2V) >= ||s||_G - D > ell D.)
  3. For EVERY such critical vector s (up to +-s symmetry), verifies an exact
     rational separating hyperplane u_s in Q^d \ {0} proving in exact squared rationals:
        gap := <u_s, s>_G - h_{2V}(u_s) > 0
        gap^2 > ell^2 * D^2 * ||u_s||_G^2
     which proves d(s, 2V) / D > ell with ZERO floating-point trust!
"""

import itertools
import json
import math
import os
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact_math import (
    ExactFinckePohst,
    det_int_bareiss,
    frac_to_decimal,
    inv_exact,
    inv_int_unimodular,
    mat_mul,
    mat_T,
    mat_vec,
    parse_gram_and_basis,
    quad_form,
)
from verify_covering import certify_delaunay_tiling


def _dot_G(G, u, v):
    n = len(G)
    s = Fraction(0)
    for i in range(n):
        ui = u[i]
        if ui == 0:
            continue
        row = G[i]
        for j in range(n):
            vj = v[j]
            if vj != 0:
                s += ui * row[j] * vj
    return s


def _parse_exact_rational(val):
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int) and not isinstance(val, bool):
        return Fraction(val)
    if isinstance(val, str):
        return Fraction(val)
    if isinstance(val, float):
        return Fraction(str(val))
    raise ValueError(f"Cannot parse exact rational from {val!r}")


# ---------- Mode 2: Voronoi First-Kind Graphic Zonotope Exact Geometry ----------

def _certify_first_kind_zonotope(G, superbase_T=None):
    """
    Prove lattice is in Voronoi's first kind (all Selling parameters p_{ab} >= 0)
    with respect to superbase (v_0 = -sum v_i, v_1, ..., v_d) in basis T (default I).
    Returns exact Selling parameters, R_cov^2, and support-function evaluator in ORIGINAL coords!
    """
    n = len(G)
    if superbase_T is not None:
        T_inv = inv_int_unimodular(superbase_T)
        Tf = [[Fraction(int(x)) for x in row] for row in superbase_T]
        G_sb = mat_mul(mat_T(Tf), mat_mul(G, Tf))
    else:
        superbase_T = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        T_inv = superbase_T
        G_sb = G

    # Extend to (n+1)x(n+1) superbase Gram with index 0 = v_0 = -sum_{i=1}^n v_i
    # For a,b in 1..n: <v_a, v_b> = G_sb[a-1][b-1]
    # For a=0, b in 1..n: <v_0, v_b> = -sum_{r=0}^{n-1} G_sb[r][b-1]
    p = {}
    for a in range(1, n + 1):
        p[(0, a)] = sum(G_sb[r][a - 1] for r in range(n))
        for b in range(a + 1, n + 1):
            p[(a, b)] = -G_sb[a - 1][b - 1]

    min_p = min(p.values())
    if min_p < 0:
        raise ValueError(
            f"Lattice is NOT in Voronoi's first kind under given superbase: min p_ab = {min_p} < 0"
        )

    G_sb_inv = inv_exact(G_sb)

    # Exact R_cov^2 over all n!/2 cyclic-and-reversal classes of permutations of {0..n}
    # Fix pi[0] = 0, and require pi[1] < pi[n] to mod out reversal (valid for n >= 2).
    # For permutation pi = (0, a_1, ..., a_n), in dual coordinates (d_1..d_n = cols of G_sb^{-1}):
    #   v(pi) = sum_{0 <= r < s <= n} sign(pos[r] - pos[s])?
    # Let's use explicit position order: if r precedes s in pi, s_pi(r, s) = +1 else -1.
    # Generator w_{r,s} = (1/2) p_{r,s} (d_r - d_s) with d_0 = 0.
    # Coefficient of d_k (k in 1..n) in v(pi):
    #   - From pair (0, k): 0 always precedes k (since pi[0]=0), so s_pi(0,k) = +1 -> contributes -(1/2) p_{0,k}
    #   - From pair (k, j) with k < j: contributes +(1/2) s_pi(k,j) p_{k,j}
    #   - From pair (i, k) with 1 <= i < k: contributes -(1/2) s_pi(i,k) p_{i,k}
    # In short: coeff of d_k = (1/2) * (sum_{m comes AFTER k in pi} p(k,m) - sum_{m comes BEFORE k in pi} p(k,m))
    # Wait: check d=2, pi=(0,1,2):
    #   k=1: before={0}, after={2} -> (1/2)(p_{12} - p_{01}). Matches w_{01}+w_{02}+w_{12} = (1/2)(-p_{01}+p_{12}) d_1 + ...!
    #   k=2: before={0,1}, after={} -> (1/2)(-p_{02} - p_{12}). Matches!
    #   And ||sum c_k d_k||_{G_sb}^2 = c^T G_sb^{-1} c!!
    p_sym = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for (a, b), val in p.items():
        p_sym[a][b] = val
        p_sym[b][a] = val

    # Pre-scale G_sb_inv and p_sym to exact integers for super-fast exact permutation scan!
    from exact_math import lcm_list
    p_den = lcm_list([val.denominator for val in p.values()])
    p_int = [[(p_sym[a][b] * p_den).numerator for b in range(n + 1)] for a in range(n + 1)]
    ginv_den = lcm_list([G_sb_inv[i][j].denominator for i in range(n) for j in range(n)])
    ginv_int = [[(G_sb_inv[i][j] * ginv_den).numerator for j in range(n)] for i in range(n)]

    # Row sums of p_int: sum_{m != k} p_int[k][m]
    # If before_sum(k) = sum_{m before k} p_int[k][m], then
    #   after_sum - before_sum = row_sum[k] - 2 * before_sum(k)
    row_sum = [sum(p_int[k]) for k in range(n + 1)]

    max_num = -1
    best_perm = None
    items = list(range(1, n + 1))
    for perm in itertools.permutations(items):
        if n >= 2 and perm[0] > perm[-1]:
            continue
        # Compute c_int[k-1] = row_sum[k] - 2 * before_sum[k]  (so actual c_k = c_int[k-1] / (2 * p_den))
        c_int = [0] * n
        # 0 is always before every k in 1..n
        prefix = [0]
        for k in perm:
            bs = 0
            pk = p_int[k]
            for prev in prefix:
                bs += pk[prev]
            c_int[k - 1] = row_sum[k] - 2 * bs
            prefix.append(k)
        # Evaluate c_int^T ginv_int c_int
        val = 0
        for i in range(n):
            ci = c_int[i]
            if ci == 0:
                continue
            row = ginv_int[i]
            val += ci * ci * row[i]
            for j in range(i + 1, n):
                cj = c_int[j]
                if cj != 0:
                    val += 2 * ci * cj * row[j]
        if val > max_num:
            max_num = val
            best_perm = (0,) + perm

    R_cov2 = Fraction(max_num, 4 * p_den * p_den * ginv_den)

    # Generators w_{ab} in superbase lattice coordinates: w_{ab} = (1/2) p_{ab} (d_a - d_b)
    # Transform to original coordinates: w_orig = T * w_sb
    Tf = [[Fraction(int(x)) for x in row] for row in superbase_T]
    Tinv_f = [[Fraction(int(x)) for x in row] for row in T_inv]
    gens_orig_f = []
    for (a, b), pab in p.items():
        if pab == 0:
            continue
        # d_a - d_b in sb coords
        da = [G_sb_inv[r][a - 1] for r in range(n)] if a > 0 else [Fraction(0)] * n
        db = [G_sb_inv[r][b - 1] for r in range(n)] if b > 0 else [Fraction(0)] * n
        wsb = [pab * (da[r] - db[r]) / 2 for r in range(n)]
        worig = mat_vec(Tf, wsb)
        gens_orig_f.append([float(x) for x in worig])

    def h_2V_exact(u_orig_q):
        """Exact h_{2V}(u) = sum_{0<=a<b<=n} p_{ab} |u'_a - u'_b|, where u' = T^{-1} u (with u'_0 = 0)."""
        u_sb = mat_vec(Tinv_f, u_orig_q)
        total = Fraction(0)
        for a in range(1, n + 1):
            total += p[(0, a)] * abs(u_sb[a - 1])
            for b in range(a + 1, n + 1):
                total += p[(a, b)] * abs(u_sb[a - 1] - u_sb[b - 1])
        return total

    return {
        "mode": "first_kind_zonotope",
        "R_cov2": R_cov2,
        "best_perm": list(best_perm),
        "min_selling_param": str(min_p),
        "h_2V_exact": h_2V_exact,
        "gens_orig_f": gens_orig_f,
        "superbase_T": superbase_T,
    }


# ---------- Untrusted Float Frank-Wolfe Separating-Normal Finder ----------
# Remember: outputs of this finder are NEVER trusted! Every u_s is rationalized
# and strictly proved in 100% exact Fraction arithmetic!

def _find_separating_normal_float(Gf, s_f, lmo_fn, max_iters=400):
    """
    Find approximate closest point z* in 2V to s_f minimizing ||s_f - z||_G^2
    using Frank-Wolfe with exact line search, returning candidate normal u = s_f - z*.
    lmo_fn(grad_G) returns v in 2V minimizing grad_G^T v (where grad_G = G (z - s_f)).
    """
    n = len(Gf)
    # Start at z = lmo(-G * s_f) (vertex of 2V maximizing <s_f, v>_G)
    Gs = [sum(Gf[i][j] * s_f[j] for j in range(n)) for i in range(n)]
    z = lmo_fn([-x for x in Gs])

    for it in range(max_iters):
        diff = [z[i] - s_f[i] for i in range(n)]
        g = [sum(Gf[i][j] * diff[j] for j in range(n)) for i in range(n)]
        v = lmo_fn(g)
        d = [v[i] - z[i] for i in range(n)]
        # Exact line search for min_{t in [0,1]} ||(z - s) + t d||_G^2
        # deriv at t=0: 2 * g^T d (should be <= 0)
        gd = sum(g[i] * d[i] for i in range(n))
        if gd >= -1e-13:
            break
        # d^T G d
        Gd = [sum(Gf[i][j] * d[j] for j in range(n)) for i in range(n)]
        dGd = sum(d[i] * Gd[i] for i in range(n))
        if dGd <= 1e-18:
            break
        t = -gd / dGd
        if t > 1.0:
            t = 1.0
        elif t < 0.0:
            t = 0.0
        z = [z[i] + t * d[i] for i in range(n)]

    return [s_f[i] - z[i] for i in range(n)]


def _rationalize_vec(u_f, denom=1000000):
    m = max(abs(x) for x in u_f)
    if m == 0.0:
        return None
    scale = denom / m
    return [Fraction(int(round(x * scale)), denom) for x in u_f]


def verify_chi_dict(data):
    """Independent exact rational verification of chi(R^d, [1, ell]) <= k."""
    t0 = time.time()
    report = {
        "verifier": "verify_chi.py (pure stdlib exact Fraction)",
        "name": data.get("name", "unnamed"),
        "problem": data.get("problem", "chi"),
        "verdict": "FAIL",
        "errors": [],
        "warnings": [],
    }

    try:
        G, B, d = parse_gram_and_basis(data)
        if "dim" in data and int(data["dim"]) != d:
            raise ValueError(f"Declared dim={data['dim']} != matrix dim={d}")

        # Verify H_int is exact d x d integer matrix with k = |det(H)| > 0
        if "H_int" not in data or data["H_int"] is None:
            raise ValueError("Missing H_int sublattice matrix")
        H_raw = data["H_int"]
        if len(H_raw) != d or any(len(row) != d for row in H_raw):
            raise ValueError(f"H_int must be {d}x{d}")
        H_int = []
        for row in H_raw:
            r = []
            for x in row:
                if not isinstance(x, int) or isinstance(x, bool):
                    raise ValueError(f"H_int contains non-integer entry: {x!r}")
                r.append(int(x))
            H_int.append(r)
        k = abs(det_int_bareiss(H_int))
        if k == 0:
            raise ValueError("H_int is singular (det == 0)")

        ell = _parse_exact_rational(data.get("interval_ell", 1))
        if ell < 1:
            raise ValueError(f"interval_ell must be >= 1, got {ell}")

        fp_parent = ExactFinckePohst(G)
        det_G = fp_parent.det_G
        hints = data.get("certificate_hints") or {}

        # Choose Mode 1 (Delaunay simplices) or Mode 2 (Voronoi first-kind zonotope)
        simplices_z = hints.get("delaunay_simplices_z")
        Gf = [[float(G[i][j]) for j in range(d)] for i in range(d)]

        if simplices_z:
            tiling = certify_delaunay_tiling(G, simplices_z, fp=fp_parent)
            mode = "general_delaunay"
            R_cov2 = tiling["R_cov2"]
            # Vertices of 2V(0) in exact Fraction and float
            verts_2V_q = [[2 * c for c in v] for v in tiling["voronoi_vertices_q"]]
            verts_2V_f = [[float(c) for c in v] for v in verts_2V_q]
            num_verts_V = len(verts_2V_q)

            def h_2V_exact(u_q):
                # Compute G*u once: max_{v in Vert(2V)} (Gu)^T v
                Gu = mat_vec(G, u_q)
                best = None
                for v in verts_2V_q:
                    val = sum(Gu[i] * v[i] for i in range(d))
                    if best is None or val > best:
                        best = val
                return best

            def lmo_float(g_f):
                best_val = None
                best_v = None
                for v in verts_2V_f:
                    val = sum(g_f[i] * v[i] for i in range(d))
                    if best_val is None or val < best_val:
                        best_val = val
                        best_v = v
                return best_v
        else:
            sb_T = hints.get("superbase_T_int")
            fk = _certify_first_kind_zonotope(G, superbase_T=sb_T)
            mode = fk["mode"]
            R_cov2 = fk["R_cov2"]
            h_2V_exact = fk["h_2V_exact"]
            gens_f = fk["gens_orig_f"]
            num_verts_V = math.factorial(d + 1)

            def lmo_float(g_f):
                z = [0.0] * d
                for w in gens_f:
                    dot_gw = sum(g_f[i] * w[i] for i in range(d))
                    s = -2.0 if dot_gw >= 0.0 else 2.0
                    for i in range(d):
                        z[i] += s * w[i]
                return z

        D2 = 4 * R_cov2

        # Exact Fincke-Pohst enumeration of ALL nonzero sublattice vectors s = H z
        # with ||s||_G^2 <= (1 + ell)^2 * D^2
        Hf = [[Fraction(x) for x in row] for row in H_int]
        G_S = mat_mul(mat_T(Hf), mat_mul(G, Hf))
        fp_sub = ExactFinckePohst(G_S)
        bound_sq = (1 + ell) * (1 + ell) * D2
        all_crit_z = fp_sub.enumerate_shifted([Fraction(0)] * d, bound_sq, strict=False, exclude_zero=True)

        # Deduplicate up to +-z symmetry (keep canonical sign: first nonzero entry > 0)
        crit_pairs = []
        seen_z = set()
        for z_tup, s_norm2 in all_crit_z:
            # canonical sign
            for c in z_tup:
                if c != 0:
                    if c < 0:
                        z_tup = tuple(-x for x in z_tup)
                    break
            if z_tup not in seen_z:
                seen_z.add(z_tup)
                s_vec = [sum(H_int[i][j] * z_tup[j] for j in range(d)) for i in range(d)]
                crit_pairs.append((z_tup, s_vec, s_norm2))

        # Sort shortest first so any violation is caught immediately!
        crit_pairs.sort(key=lambda x: x[2])

        # Optional user-provided separating normals
        provided_normals = hints.get("separating_normals") or {}

        # Verify exact separating hyperplane for EVERY critical vector!
        min_ratio_sq = None
        worst_z = None
        worst_s = None
        ell2 = ell * ell

        for z_tup, s_int, s_norm2 in crit_pairs:
            s_q = [Fraction(x) for x in s_int]

            # Try candidate normals in order: provided -> s itself -> Frank-Wolfe (coarse, fine, ultra-fine)
            cand_u_list = []
            z_key = str(list(z_tup))
            if z_key in provided_normals:
                cand_u_list.append([_parse_exact_rational(x) for x in provided_normals[z_key]])
            # Quick check: u = s itself (often works for vectors well outside 2V!)
            cand_u_list.append(s_q)

            certified_ratio_sq = None
            best_seen_ratio_sq = Fraction(0)

            def try_u(u_q):
                nonlocal best_seen_ratio_sq
                if u_q is None or all(x == 0 for x in u_q):
                    return None
                u_n2 = quad_form(G, u_q)
                if u_n2 <= 0:
                    return None
                gap = _dot_G(G, u_q, s_q) - h_2V_exact(u_q)
                if gap <= 0:
                    return None
                r2 = (gap * gap) / (D2 * u_n2)
                if r2 > best_seen_ratio_sq:
                    best_seen_ratio_sq = r2
                if r2 > ell2:
                    return r2
                return None

            for u_q in cand_u_list:
                r2 = try_u(u_q)
                if r2 is not None:
                    certified_ratio_sq = r2
                    break

            if certified_ratio_sq is None:
                s_f = [float(x) for x in s_int]
                for iters, denom in [(250, 10000), (1500, 1000000), (6000, 100000000)]:
                    u_f = _find_separating_normal_float(Gf, s_f, lmo_float, max_iters=iters)
                    u_q = _rationalize_vec(u_f, denom=denom)
                    r2 = try_u(u_q)
                    if r2 is not None:
                        certified_ratio_sq = r2
                        break

            if certified_ratio_sq is None:
                best_ratio_f = math.sqrt(float(best_seen_ratio_sq)) if best_seen_ratio_sq > 0 else 0.0
                raise ValueError(
                    f"SEPARATION FAILED for sublattice vector z={list(z_tup)}, s={s_int} "
                    f"(||s||_G^2={float(s_norm2):.6f}): best proven d(s,2V)/D <= {best_ratio_f:.8f} <= ell={float(ell)}"
                )

            if min_ratio_sq is None or certified_ratio_sq < min_ratio_sq:
                min_ratio_sq = certified_ratio_sq
                worst_z = list(z_tup)
                worst_s = list(s_int)

        # If crit_pairs was empty (every nonzero s has ||s||_G > (1+ell)*D), min_ratio > ell trivially!
        if min_ratio_sq is None:
            lambda1_S_sq, _ = fp_sub.shortest_vectors()
            # d(s, 2V) >= ||s|| - D => ratio >= sqrt(lambda1_S_sq / D2) - 1 > ell
            getcontext().prec = 50
            ratio_dec = (frac_to_decimal(lambda1_S_sq / D2, 50)).sqrt() - Decimal(1)
            min_ratio_str = f"{ratio_dec:.15f}"
        else:
            getcontext().prec = 50
            ratio_dec = frac_to_decimal(min_ratio_sq, 50).sqrt()
            min_ratio_str = f"{ratio_dec:.15f}"

        report["certified"] = {
            "dim": d,
            "mode": mode,
            "k": k,
            "interval_ell_exact": f"{ell.numerator}/{ell.denominator}",
            "det_G_exact": f"{det_G.numerator}/{det_G.denominator}",
            "R_cov2_exact": f"{R_cov2.numerator}/{R_cov2.denominator}",
            "D2_exact": f"{D2.numerator}/{D2.denominator}",
            "num_voronoi_vertices": num_verts_V,
            "num_critical_sublattice_pairs_checked": len(crit_pairs),
            "certified_lower_bound_ratio": min_ratio_str,
            "certified_lower_bound_ratio_float": float(min_ratio_str),
            "worst_critical_z": worst_z,
            "worst_critical_s": worst_s,
            "strict_separation_exact": True,
        }

        claimed = data.get("claimed_metrics") or {}
        if claimed.get("k") and int(claimed["k"]) != k:
            report["warnings"].append(f"Claimed k={claimed['k']} != exact |det H|={k}")

        report["verdict"] = "PASS"
    except Exception as exc:
        report["errors"].append(str(exc))
        report["verdict"] = "FAIL"

    report["total_elapsed_sec"] = round(time.time() - t0, 4)
    return report


def main():
    if len(sys.argv) < 2:
        print("Usage: /usr/bin/python3 verify_chi.py <candidate.json> [--out report.json]")
        sys.exit(2)
    cand_path = sys.argv[1]
    out_path = None
    if len(sys.argv) >= 4 and sys.argv[2] == "--out":
        out_path = sys.argv[3]

    with open(cand_path, "r") as f:
        data = json.load(f)
    report = verify_chi_dict(data)
    text = json.dumps(report, indent=2)
    print(text)
    if out_path:
        with open(out_path, "w") as f:
            f.write(text + "\n")
    sys.exit(0 if report["verdict"] == "PASS" else 1)


if __name__ == "__main__":
    main()
