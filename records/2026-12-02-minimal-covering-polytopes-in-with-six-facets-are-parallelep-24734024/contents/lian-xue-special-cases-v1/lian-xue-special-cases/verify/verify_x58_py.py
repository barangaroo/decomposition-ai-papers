#!/usr/bin/env python3
"""
Clean-Room Exact Rational Verifier V1 (`verify_x58_py.py`) for Campaign X-58:
Lian-Xue Minimal Lattice Covering Boundary Vertex Conjecture (arXiv:2606.14584 Conj. 3.3 / v3 Conj. 3.4).

STRICT PROOF STANDARDS (GEMINI.md 1-7):
- 100% exact rational arithmetic (`fractions.Fraction` + `int` ONLY; ZERO inexact numeric types or literals).
- Strict exact JSON pre-scanner and loader (raises `ValueError` on any decimal or exponent token).
- Shares ZERO code and ZERO geometric/optimization algorithms with `verify_x58_cpp.cpp`:
  * V1 (`verify_x58_py.py`) uses V-representation recursive Vertex-Incidence (VI) bitmask polytope
    slicing for Z^n-covering on [0,1]^n, VI vertex enumeration, affine-endpoint open vertex-ray U_0(K)
    inclusion-minimality verification, and VI intersection cell interiority for Conjecture 3.3/3.4.
  * V2 (`verify_x58_cpp.cpp`) uses pure H-representation custom `BigInt`/`BigRat` Bland-rule Simplex LP
    Chebyshev-inradius decomposition, (n-1)-facet RREF line enumeration, and Simplex LP Farkas tests.
"""

from fractions import Fraction
from math import gcd
import copy
import itertools
import json
import os
import re
import sys

_DECIMAL_JSON_RE = re.compile(r'(?:"(?:\\.|[^"\\])*")|(-?\d+(?:\.\d+|\d*[eE][+-]?\d+))')


def strict_json_loads(raw_text):
    for match in _DECIMAL_JSON_RE.finditer(raw_text):
        if match.group(1) is not None:
            raise ValueError(f"Non-integer JSON numeric token forbidden in exact certificate: {match.group(1)!r}")
    return json.loads(raw_text)


def parse_rat(s):
    if isinstance(s, Fraction):
        return s
    if isinstance(s, int) and not isinstance(s, bool):
        return Fraction(s, 1)
    if not isinstance(s, str):
        raise TypeError(f"Expected string or int rational, got {type(s)}")
    s = s.strip()
    if "." in s or "e" in s or "E" in s:
        raise ValueError(f"Decimal/scientific notation forbidden: {s!r}")
    if "/" in s:
        parts = s.split("/")
        if len(parts) != 2:
            raise ValueError(f"Malformed rational string: {s!r}")
        num = int(parts[0].strip())
        den = int(parts[1].strip())
        if den == 0:
            raise ZeroDivisionError("Zero denominator in rational")
        return Fraction(num, den)
    return Fraction(int(s), 1)


def floor_frac(q):
    return q.numerator // q.denominator


def ceil_frac(q):
    return -((-q.numerator) // q.denominator)


def dot(a, b):
    total = Fraction(0, 1)
    for x, y in zip(a, b):
        if x != 0 and y != 0:
            total += x * y
    return total


def dot_int(a, z):
    total = Fraction(0, 1)
    for x, zi in zip(a, z):
        if x != 0 and zi != 0:
            total += x * zi
    return total


def affine_rank(pts, dim):
    if len(pts) <= 1:
        return 0
    p0 = pts[0]
    rows = [[p[c] - p0[c] for c in range(dim)] for p in pts[1:]]
    r = 0
    m = len(rows)
    for col in range(dim):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if rows[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = Fraction(1, 1) / rows[r][col]
        for c in range(col, dim):
            rows[r][c] *= inv
        for i in range(m):
            if i != r and rows[i][col] != 0:
                fac = rows[i][col]
                for c in range(col, dim):
                    rows[i][c] -= fac * rows[r][c]
        r += 1
        if r == dim:
            return dim
    return r


def dd_edges(verts, masks):
    nv = len(verts)
    edges = []
    for i in range(nv):
        mi = masks[i]
        for j in range(i + 1, nv):
            inter = mi & masks[j]
            ok = True
            for k in range(nv):
                if k != i and k != j and (masks[k] & inter) == inter:
                    ok = False
                    break
            if ok:
                edges.append((i, j))
    return edges


def dd_slice(verts, masks, next_bit, a, beta):
    vals = [dot(a, v) - beta for v in verts]
    has_neg = any(val < 0 for val in vals)
    has_pos = any(val > 0 for val in vals)
    bit = 1 << next_bit
    if not has_pos:
        new_masks = [masks[i] | (bit if vals[i] == 0 else 0) for i in range(len(verts))]
        return verts[:], new_masks, next_bit + 1
    if not has_neg:
        new_verts = [verts[i] for i in range(len(verts)) if vals[i] == 0]
        new_masks = [masks[i] | bit for i in range(len(verts)) if vals[i] == 0]
        return new_verts, new_masks, next_bit + 1

    dim = len(a)
    edges = dd_edges(verts, masks)
    new_verts = []
    new_masks = []
    for i, val in enumerate(vals):
        if val < 0:
            new_verts.append(verts[i])
            new_masks.append(masks[i])
        elif val == 0:
            new_verts.append(verts[i])
            new_masks.append(masks[i] | bit)
    for i, j in edges:
        vi, vj = vals[i], vals[j]
        if (vi < 0 and vj > 0) or (vj < 0 and vi > 0):
            t = (-vi) / (vj - vi)
            pt = tuple(verts[i][c] + t * (verts[j][c] - verts[i][c]) for c in range(dim))
            new_verts.append(pt)
            new_masks.append((masks[i] & masks[j]) | bit)
    return new_verts, new_masks, next_bit + 1


def make_box_vrep(dim, lo, hi):
    verts = []
    masks = []
    for bits in itertools.product([0, 1], repeat=dim):
        pt = tuple(hi if b == 1 else lo for b in bits)
        m = 0
        for c, b in enumerate(bits):
            m |= (1 << (2 * c + b))
        verts.append(pt)
        masks.append(m)
    return verts, masks, 2 * dim


def hrep_to_vrep_bounded(facets, dim, bound_int=30):
    """
    Recompute exact extreme vertices of {a . x <= b} inside [-bound_int, bound_int]^dim,
    AND verify that NO active vertex touches the artificial outer box boundary +-bound_int
    (certifying true boundedness of {a . x <= b} purely over Q!).
    """
    B = Fraction(bound_int, 1)
    verts, masks, nbit = make_box_vrep(dim, -B, B)
    box_mask_all = (1 << (2 * dim)) - 1
    for a, b in facets:
        verts, masks, nbit = dd_slice(verts, masks, nbit, a, b)
        if not verts:
            return [], [], nbit, False
    # Check that NO vertex touches the artificial bounding box [-B, B]^dim!
    for v, m in zip(verts, masks):
        if (m & box_mask_all) != 0 or any(abs(coord) >= B for coord in v):
            return verts, masks, nbit, False
    return verts, masks, nbit, True


def verify_z_covering_dd(facets, verts, dim):
    """Exact verification that K + Z^dim = R^dim by decomposing [0, 1]^dim."""
    if len(verts) <= dim or affine_rank(verts, dim) < dim:
        return False, "Polytope is not full-dimensional"

    xmin = [min(v[c] for v in verts) for c in range(dim)]
    xmax = [max(v[c] for v in verts) for c in range(dim)]
    ranges = [range(floor_frac(-xmax[c]), ceil_frac(Fraction(1, 1) - xmin[c]) + 1) for c in range(dim)]
    shifts = []
    for z in itertools.product(*ranges):
        if all(xmax[c] + z[c] > 0 and xmin[c] + z[c] < 1 for c in range(dim)):
            shifts.append(z)

    c_verts, c_masks, nbit = make_box_vrep(dim, Fraction(0, 1), Fraction(1, 1))

    def rec(cv, cm, nb, cand_shifts):
        if len(cv) <= dim or affine_rank(cv, dim) < dim:
            return True, None
        active = []
        for z in cand_shifts:
            all_in = True
            sep = False
            for a, b in facets:
                rhs = b + dot_int(a, z)
                ge_all = True
                le_all = True
                for v in cv:
                    val = dot(a, v)
                    if val < rhs:
                        ge_all = False
                    if val > rhs:
                        le_all = False
                if ge_all:
                    sep = True
                    break
                if not le_all:
                    all_in = False
            if sep:
                continue
            if all_in:
                return True, None
            active.append(z)

        n_cv = Fraction(len(cv), 1)
        cent = tuple(sum(v[c] for v in cv) / n_cv for c in range(dim))
        if not active:
            return False, f"Uncovered cell centroid {cent}"

        # Greedy pick shift containing cent and maximizing covered cell vertices
        z0 = None
        best_cnt = -1
        for z in active:
            if all(dot(a, cent) <= b + dot_int(a, z) for a, b in facets):
                cnt = sum(1 for v in cv if all(dot(a, v) <= b + dot_int(a, z) for a, b in facets))
                if cnt > best_cnt:
                    best_cnt = cnt
                    z0 = z
        if z0 is None:
            return False, f"Uncovered centroid {cent}"

        rem = [z for z in active if z != z0]
        cur_v, cur_m, cur_b = cv, cm, nb
        for a, b in facets:
            rhs = b + dot_int(a, z0)
            if all(dot(a, v) <= rhs for v in cur_v):
                continue
            neg_a = tuple(-x for x in a)
            out_v, out_m, _ = dd_slice(cur_v, cur_m, cur_b, neg_a, -rhs)
            if len(out_v) > dim and affine_rank(out_v, dim) == dim:
                ok, msg = rec(out_v, out_m, cur_b + 1, rem)
                if not ok:
                    return False, msg
            cur_v, cur_m, cur_b = dd_slice(cur_v, cur_m, cur_b, a, rhs)
            if len(cur_v) <= dim or affine_rank(cur_v, dim) < dim:
                break
        return True, None

    return rec(c_verts, c_masks, nbit, shifts)


def verify_open_ray_minimality(facets, computed_verts, ray_certs, dim):
    """
    Certifies strict inclusion-minimality among ALL compact convex bodies (Theorem 6a in Lean):
    1. Every extreme vertex w of K = conv(V(K)) has a ray certificate (w, u, t_max) with t_max > 0, u != 0.
    2. Both w in K and w + t_max * u in K (so [w, w + t_max * u] subset K by convexity).
    3. For EVERY nonzero z in Z^dim \ {0} whose translate K + z can meet the bounding box of
       [w, w + t_max * u], there exists a single facet (a_r, b_r) of K such that the affine function
       g(t) := a_r . (w + t * u - z) - b_r satisfies EITHER:
         - g(0) == 0 AND a_r . u > 0  (so g(t) > 0 for all t > 0), OR
         - g(0) > 0 AND g(t_max) > 0  (so g(t) > 0 for all t in [0, t_max])!
       Hence w + (0, t_max] u is disjoint from K + z for ALL z in Z^dim \ {0}!
    """
    vert_set = set(computed_verts)
    if len(vert_set) != len(computed_verts):
        return False, "Duplicate vertices in computed V-rep"
    if len(ray_certs) != len(vert_set):
        return False, f"Ray count {len(ray_certs)} != extreme vertex count {len(vert_set)}"

    cert_map = {}
    for rc in ray_certs:
        w = rc["w"]
        if w in cert_map:
            return False, f"Duplicate ray certificate for vertex {w}"
        cert_map[w] = (rc["u"], rc["t_max"])

    if set(cert_map.keys()) != vert_set:
        return False, "Ray certificate vertex set does not match exact extreme vertices V(K)"

    k_min = [min(v[c] for v in computed_verts) for c in range(dim)]
    k_max = [max(v[c] for v in computed_verts) for c in range(dim)]

    for w in computed_verts:
        u, t_max = cert_map[w]
        if t_max <= 0:
            return False, f"Non-positive t_max={t_max} at vertex {w}"
        if all(x == 0 for x in u):
            return False, f"Zero direction u at vertex {w}"
        end_pt = tuple(w[c] + t_max * u[c] for c in range(dim))
        # Check w in K and end_pt in K
        for a, b in facets:
            if dot(a, w) > b:
                return False, f"Vertex {w} outside K"
            if dot(a, end_pt) > b:
                return False, f"Ray endpoint w + t_max*u = {end_pt} exits K on facet ({a}, {b})"

        # Bounding box of segment [w, end_pt]: z in Z^dim \ {0} can meet [w, end_pt] only if
        # k_max[c] + z[c] >= seg_min[c] and k_min[c] + z[c] <= seg_max[c]
        seg_min = [min(w[c], end_pt[c]) for c in range(dim)]
        seg_max = [max(w[c], end_pt[c]) for c in range(dim)]
        z_ranges = [
            range(floor_frac(seg_min[c] - k_max[c]) - 1, ceil_frac(seg_max[c] - k_min[c]) + 2)
            for c in range(dim)
        ]
        for z in itertools.product(*z_ranges):
            if all(zc == 0 for zc in z):
                continue
            # Check if ANY single facet of K strictly separates (0, t_max] from K + z!
            separated = False
            for a, b in facets:
                az = dot_int(a, z)
                g0 = dot(a, w) - az - b
                au = dot(a, u)
                gt = g0 + t_max * au
                if (g0 == 0 and au > 0) or (g0 > 0 and gt > 0):
                    separated = True
                    break
            if not separated:
                return False, f"Ray at {w} fails strict separation from K + {z}"
    return True, None


def verify_conj33_dd(facets, base_verts, base_masks, base_nbit, dim):
    """
    Exact check of Lian-Xue Conjecture 3.3 / 3.4 via DD cell intersection:
    Finds U_int(K) = {u in Z^dim \ {0} : int(K) cap (K - u) != empty},
    computes max_{c in int(K)} dim span_R Z_K(c), and checks that NO full-dimensional
    lattice simplex Q + t subset K has a vertex in int(K).
    Returns (holds_bool, num_int_shifts, max_simul_dim, witness_or_None).
    """
    xmin = [min(v[c] for v in base_verts) for c in range(dim)]
    xmax = [max(v[c] for v in base_verts) for c in range(dim)]
    z_ranges = [range(ceil_frac(xmin[c] - xmax[c]) - 1, floor_frac(xmax[c] - xmin[c]) + 2) for c in range(dim)]

    def meets_int_K(cv):
        if not cv:
            return False, None
        n_cv = Fraction(len(cv), 1)
        cent = tuple(sum(v[c] for v in cv) / n_cv for c in range(dim))
        if all(dot(a, cent) < b for a, b in facets):
            return True, cent
        return False, None

    def intersect_shift(cv, cm, nb, u):
        for a, b in facets:
            rhs = b - dot_int(a, u)
            cv, cm, nb = dd_slice(cv, cm, nb, a, rhs)
            if not cv:
                return [], [], nb
        return cv, cm, nb

    cand_u = []
    for u in itertools.product(*z_ranges):
        if all(c == 0 for c in u):
            continue
        cu, _, _ = intersect_shift(base_verts, base_masks, base_nbit, u)
        ok, _ = meets_int_K(cu)
        if ok:
            cand_u.append(u)

    max_dim = 1 if cand_u else 0
    origin = tuple(Fraction(0, 1) for _ in range(dim))

    def search_rec(cv, cm, nb, start_i, chosen):
        nonlocal max_dim
        if chosen:
            pts = [origin] + [tuple(Fraction(c, 1) for c in u) for u in chosen]
            rk = affine_rank(pts, dim)
            if rk > max_dim:
                max_dim = rk
            if rk == dim:
                _, cent = meets_int_K(cv)
                return False, (chosen[:], cent)
        if len(chosen) == dim:
            return True, None
        for i in range(start_i, len(cand_u)):
            nv, nm, nnb = intersect_shift(cv, cm, nb, cand_u[i])
            ok, _ = meets_int_K(nv)
            if not ok:
                continue
            chosen.append(cand_u[i])
            holds, wit = search_rec(nv, nm, nnb, i + 1, chosen)
            chosen.pop()
            if not holds:
                return False, wit
        return True, None

    holds, wit = search_rec(base_verts, base_masks, base_nbit, 0, [])
    return holds, len(cand_u), max_dim, wit


def parse_cert_entry(raw):
    dim = int(raw["dim"])
    facets = []
    for f in raw["facets"]:
        a = tuple(parse_rat(x) for x in f["a"])
        b = parse_rat(f["b"])
        if len(a) != dim:
            raise ValueError("Facet normal dimension mismatch")
        facets.append((a, b))
    verts = [tuple(parse_rat(x) for x in v) for v in raw["vertices"]]
    rays = []
    for r in raw["vertex_rays"]:
        rays.append({
            "w": tuple(parse_rat(x) for x in r["w"]),
            "u": tuple(parse_rat(x) for x in r["u"]),
            "t_max": parse_rat(r["t_max"]),
        })
    return dim, facets, verts, rays


def verify_single_cert(raw, check_conj=True):
    try:
        dim, facets, cert_verts, rays = parse_cert_entry(raw)
    except Exception as exc:
        return False, f"Parse error: {exc}", None

    if len(facets) < 2 * dim:
        return False, f"Facet count {len(facets)} < 2*dim={2*dim} (violates Codenotti-Freyer-Krivokuca)", None

    comp_verts, comp_masks, comp_nbit, is_bounded = hrep_to_vrep_bounded(facets, dim, bound_int=30)
    if not is_bounded:
        return False, "Polytope is unbounded or exceeds box [-30, 30]^dim", None
    if set(comp_verts) != set(cert_verts) or len(comp_verts) != len(cert_verts):
        return False, f"Vertex set mismatch: computed {len(comp_verts)} vs cert {len(cert_verts)}", None

    cov_ok, cov_msg = verify_z_covering_dd(facets, comp_verts, dim)
    if not cov_ok:
        return False, f"Covering check failed: {cov_msg}", None

    min_ok, min_msg = verify_open_ray_minimality(facets, comp_verts, rays, dim)
    if not min_ok:
        return False, f"Minimality check failed: {min_msg}", None

    if check_conj:
        holds, nu, mdim, wit = verify_conj33_dd(facets, comp_verts, comp_masks, comp_nbit, dim)
        if not holds:
            return False, f"Conjecture 3.3 VIOLATED: witness={wit}", (nu, mdim)
        return True, "OK", (nu, mdim)
    return True, "OK", None


def run_positive_and_negative_controls():
    passed = 0
    total = 0

    def check(cond, desc):
        nonlocal passed, total
        total += 1
        if not cond:
            raise AssertionError(f"Control FAILED: {desc}")
        passed += 1
        print(f"  [PASS] Control {total}: {desc}")

    # 1. Mandatory Negative Control A: Fary's 2D triangle T = conv{(1,0), (0,1), (-1,-1)}
    fary2_facets = [
        ((Fraction(1), Fraction(1)), Fraction(1)),
        ((Fraction(-2), Fraction(1)), Fraction(1)),
        ((Fraction(1), Fraction(-2)), Fraction(1)),
    ]
    fv2, fm2, fnb2, fbdd2 = hrep_to_vrep_bounded(fary2_facets, 2, 10)
    fcov2, _ = verify_z_covering_dd(fary2_facets, fv2, 2)
    fholds2, fnu2, fmdim2, fwit2 = verify_conj33_dd(fary2_facets, fv2, fm2, fnb2, 2)
    # Try bogus ray for Fary at (1,0) pointing to (-1/3, -1/3)
    bogus_fary_rays = [
        {"w": v, "u": tuple(-v[c] for c in range(2)), "t_max": Fraction(1, 10)}
        for v in fv2
    ]
    fmin2, fmin_msg2 = verify_open_ray_minimality(fary2_facets, fv2, bogus_fary_rays, 2)
    check(
        fbdd2 and fcov2 and (not fholds2) and fmdim2 == 2 and (not fmin2),
        f"Mandatory Fary 2D triangle covers Z^2, contains unimodular simplex w/ interior vertex (dim={fmdim2}), and is REJECTED as non-minimal ({fmin_msg2})",
    )

    # 2. Mandatory Negative Control B: 3D Fary Prism T x [-1/3, 1] in R^3 (width 4/3 > 1 along x_2!)
    fary3_facets = [
        ((Fraction(1), Fraction(1), Fraction(0)), Fraction(1)),
        ((Fraction(-2), Fraction(1), Fraction(0)), Fraction(1)),
        ((Fraction(1), Fraction(-2), Fraction(0)), Fraction(1)),
        ((Fraction(0), Fraction(0), Fraction(-1)), Fraction(1, 3)),
        ((Fraction(0), Fraction(0), Fraction(1)), Fraction(1)),
    ]
    fv3, fm3, fnb3, fbdd3 = hrep_to_vrep_bounded(fary3_facets, 3, 10)
    fcov3, _ = verify_z_covering_dd(fary3_facets, fv3, 3)
    fholds3, _, fmdim3, _ = verify_conj33_dd(fary3_facets, fv3, fm3, fnb3, 3)
    bogus_rays3 = [{"w": v, "u": (Fraction(0), Fraction(0), Fraction(1, 3) - v[2]), "t_max": Fraction(1, 10)} for v in fv3]
    fmin3, _ = verify_open_ray_minimality(fary3_facets, fv3, bogus_rays3, 3)
    check(
        fbdd3 and fcov3 and (not fholds3) and fmdim3 == 3 and (not fmin3),
        "3D Fary prism T x [-1/3,1] covers Z^3, embeds 3D unimodular simplex w/ interior vertex, and is REJECTED by 2d-facet & U_0(K) checks",
    )

    # 3. Negative Control C: Over-inflated 2D hexagon {|x|<=2/3, |y|<=2/3, |x+y|<=2/3} (area 4/3 > 1, 6 facets!)
    overhex = [
        ((Fraction(1), Fraction(0)), Fraction(2, 3)),
        ((Fraction(-1), Fraction(0)), Fraction(2, 3)),
        ((Fraction(0), Fraction(1)), Fraction(2, 3)),
        ((Fraction(0), Fraction(-1)), Fraction(2, 3)),
        ((Fraction(1), Fraction(1)), Fraction(2, 3)),
        ((Fraction(-1), Fraction(-1)), Fraction(2, 3)),
    ]
    ov, _, _, obdd = hrep_to_vrep_bounded(overhex, 2, 10)
    ocov, _ = verify_z_covering_dd(overhex, ov, 2)
    orays = [{"w": v, "u": tuple(-v[c] for c in range(2)), "t_max": Fraction(1, 10)} for v in ov]
    omin, omsg = verify_open_ray_minimality(overhex, ov, orays, 2)
    check(obdd and ocov and (not omin), f"Over-inflated 6-facet 2D hexagon (area 4/3) rejected ({omsg})")

    # 4. Positive Control D: Exact 2D Tiling Hexagon H = conv{+-(2/3,-1/3), +-(1/3,1/3), +-(-1/3,2/3)}
    hex_facets = [
        ((Fraction(2), Fraction(1)), Fraction(1)),
        ((Fraction(-2), Fraction(-1)), Fraction(1)),
        ((Fraction(1), Fraction(2)), Fraction(1)),
        ((Fraction(-1), Fraction(-2)), Fraction(1)),
        ((Fraction(1), Fraction(-1)), Fraction(1)),
        ((Fraction(-1), Fraction(1)), Fraction(1)),
    ]
    hv, hm, hnb, hbdd = hrep_to_vrep_bounded(hex_facets, 2, 10)
    hcov, _ = verify_z_covering_dd(hex_facets, hv, 2)
    hrays = [{"w": v, "u": tuple(-v[c] for c in range(2)), "t_max": Fraction(1, 4)} for v in hv]
    hmin, _ = verify_open_ray_minimality(hex_facets, hv, hrays, 2)
    hholds, hnu, hmdim, _ = verify_conj33_dd(hex_facets, hv, hm, hnb, 2)
    check(hbdd and hcov and hmin and hholds and hnu == 0 and hmdim == 0,
          "Positive Control: 2D tiling hexagon passes covering, U_0(K) minimality, and Conj. 3.3 (|u|=0)")

    # 5. Positive Control E: Standard Unit Cube [0, 1]^3
    cube3 = [
        ((Fraction(-1), Fraction(0), Fraction(0)), Fraction(0)),
        ((Fraction(1), Fraction(0), Fraction(0)), Fraction(1)),
        ((Fraction(0), Fraction(-1), Fraction(0)), Fraction(0)),
        ((Fraction(0), Fraction(1), Fraction(0)), Fraction(1)),
        ((Fraction(0), Fraction(0), Fraction(-1)), Fraction(0)),
        ((Fraction(0), Fraction(0), Fraction(1)), Fraction(1)),
    ]
    cv3, cm3, cnb3, cbdd3 = hrep_to_vrep_bounded(cube3, 3, 10)
    ccov3, _ = verify_z_covering_dd(cube3, cv3, 3)
    crays3 = [{"w": v, "u": tuple(Fraction(1, 2) - v[c] for c in range(3)), "t_max": Fraction(1, 2)} for v in cv3]
    cmin3, _ = verify_open_ray_minimality(cube3, cv3, crays3, 3)
    cholds3, cnu3, _, _ = verify_conj33_dd(cube3, cv3, cm3, cnb3, 3)
    check(cbdd3 and ccov3 and cmin3 and cholds3 and cnu3 == 0,
          "Positive Control: 3D unit cube [0,1]^3 passes covering, U_0(K) minimality, and Conj. 3.3")

    return passed, total


def run_tamper_tests(sample_cert):
    passed = 0
    total = 0

    def expect_reject(mutated, desc):
        nonlocal passed, total
        total += 1
        ok, msg, _ = verify_single_cert(mutated, check_conj=True)
        if ok:
            raise AssertionError(f"Tamper test NOT rejected: {desc}")
        passed += 1
        print(f"  [PASS] Tamper {total} rejected ({desc}): {msg}")

    # Tamper 1: Shrink facet 0 RHS inward by 1/10 (breaks Z^n covering!)
    t1 = copy.deepcopy(sample_cert)
    b0 = parse_rat(t1["facets"][0]["b"]) - Fraction(1, 10)
    t1["facets"][0]["b"] = f"{b0.numerator}/{b0.denominator}"
    # Recompute matching vertices so it tests covering rather than just vertex count
    d1, f1, _, _ = parse_cert_entry(t1)
    v1, _, _, _ = hrep_to_vrep_bounded(f1, d1, 30)
    t1["vertices"] = [[f"{c.numerator}/{c.denominator}" for c in v] for v in v1]
    expect_reject(t1, "Shrunk facet RHS breaking Z^n covering")

    # Tamper 2: Inflate all facet RHS by +1 (covers Z^n, contains interior simplex, FAILS minimality!)
    t2 = copy.deepcopy(sample_cert)
    for f in t2["facets"]:
        nb = parse_rat(f["b"]) + Fraction(1, 1)
        f["b"] = f"{nb.numerator}/{nb.denominator}"
    d2, f2, _, _ = parse_cert_entry(t2)
    v2, _, _, _ = hrep_to_vrep_bounded(f2, d2, 30)
    t2["vertices"] = [[f"{c.numerator}/{c.denominator}" for c in v] for v in v2]
    t2["vertex_rays"] = [
        {"w": [f"{c.numerator}/{c.denominator}" for c in v],
         "u": [f"{(-v[c]).numerator}/{(-v[c]).denominator}" if v[c] != 0 else "1" for c in range(d2)],
         "t_max": "1/20"}
        for v in v2
    ]
    expect_reject(t2, "Inflated non-minimal covering body")

    # Tamper 3: Zero ray vector u = 0
    t3 = copy.deepcopy(sample_cert)
    t3["vertex_rays"][0]["u"] = ["0"] * int(t3["dim"])
    expect_reject(t3, "Zero ray direction u = 0")

    # Tamper 4: Non-positive t_max = 0
    t4 = copy.deepcopy(sample_cert)
    t4["vertex_rays"][0]["t_max"] = "0"
    expect_reject(t4, "Zero ray length t_max = 0")

    # Tamper 5: Negative t_max = -1/4
    t5 = copy.deepcopy(sample_cert)
    t5["vertex_rays"][0]["t_max"] = "-1/4"
    expect_reject(t5, "Negative ray length t_max = -1/4")

    # Tamper 6: Oversized t_max = 100 exiting K / entering neighbor K + z
    t6 = copy.deepcopy(sample_cert)
    t6["vertex_rays"][0]["t_max"] = "100"
    expect_reject(t6, "Oversized t_max = 100 exiting U_0(K)")

    # Tamper 7: Flipped ray direction -u pointing outside K
    t7 = copy.deepcopy(sample_cert)
    u0 = [parse_rat(x) for x in t7["vertex_rays"][0]["u"]]
    t7["vertex_rays"][0]["u"] = [f"{(-x).numerator}/{(-x).denominator}" for x in u0]
    expect_reject(t7, "Flipped outward ray direction -u")

    # Tamper 8: Missing extreme vertex in certificate
    t8 = copy.deepcopy(sample_cert)
    t8["vertices"].pop()
    t8["vertex_rays"].pop()
    expect_reject(t8, "Dropped extreme vertex in certificate")

    # Tamper 9: Decimal string literal injection ("0.5") in rational field
    t9 = copy.deepcopy(sample_cert)
    t9["facets"][0]["b"] = "0.5"
    expect_reject(t9, "Decimal string literal '0.5' in facet RHS")

    # Tamper 10: Raw decimal number in JSON rejected by strict loader
    total += 1
    bad_json = '{"a": 0.25}'
    rejected_raw = False
    try:
        strict_json_loads(bad_json)
    except ValueError:
        rejected_raw = True
    if not rejected_raw:
        raise AssertionError("Raw JSON decimal literal was not rejected!")
    passed += 1
    print(f"  [PASS] Tamper {total} rejected (Raw JSON decimal token 0.25)")

    return passed, total


def main():
    base_dir = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(base_dir, "certs", "x58_certificates.json")
    if len(sys.argv) > 1:
        cert_path = sys.argv[1]

    print("=================================================================")
    print("X-58 Clean-Room Exact Rational Verifier V1 (`verify_x58_py.py`)")
    print("Arithmetic: Python stdlib `fractions.Fraction` ONLY (exact Q)")
    print("=================================================================")

    print("\n[1/3] Running Positive & Mandatory Negative Controls...")
    c_pass, c_tot = run_positive_and_negative_controls()

    print(f"\n[2/3] Loading & Verifying Benchmark Certificates from {cert_path}...")
    with open(cert_path, "r", encoding="utf-8") as fh:
        payload = strict_json_loads(fh.read())

    certs = payload["certificates"]
    if not certs:
        raise RuntimeError("Certificate list is empty!")

    cert_pass = 0
    for idx, entry in enumerate(certs):
        cid = entry["id"]
        ok, msg, stats = verify_single_cert(entry, check_conj=True)
        if not ok:
            raise AssertionError(f"Certificate {cid} FAILED V1 verification: {msg}")
        nu, mdim = stats
        exp_nu = int(entry["expected_num_int_shifts"])
        exp_mdim = int(entry["expected_max_simul_dim"])
        if nu != exp_nu or mdim != exp_mdim:
            raise AssertionError(
                f"Certificate {cid} invariant mismatch: V1 got (|u|={nu}, max_dim={mdim}) vs expected ({exp_nu}, {exp_mdim})"
            )
        cert_pass += 1
        print(
            f"  [PASS] Cert #{cert_pass:02d} `{cid}` (dim={entry['dim']}, |F|={len(entry['facets'])}, "
            f"|V|={len(entry['vertices'])}, |u|={nu}, max_simul_dim={mdim} < {entry['dim']})"
        )

    print("\n[3/3] Running Adversarial Tamper-Rejection Suite...")
    t_pass, t_tot = run_tamper_tests(certs[0])

    print("\n=================================================================")
    print(
        f"VERIFIER V1 RESULT: PASS ({c_pass}/{c_tot} controls, {cert_pass}/{len(certs)} certificates, "
        f"{t_pass}/{t_tot} tampers rejected; 0 Conjecture 3.3 counterexamples)"
    )
    print("=================================================================")


if __name__ == "__main__":
    main()
