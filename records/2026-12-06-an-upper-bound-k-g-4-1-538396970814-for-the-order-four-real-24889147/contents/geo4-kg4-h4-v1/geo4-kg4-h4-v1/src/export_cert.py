"""
Export exact self-contained certificate artifacts from a solved .npz witness:
  1. <prefix>_bsp.json  — exact Z[phi] BSP tree covering the fundamental H_4 orthoscheme C
  2. <prefix>_cert.txt  — plain-ASCII exact integer certificate (Z[phi] seeds + BSP tree +
                          exact rationalized weights num/10^14 + +-1 strategies) for C99 verifier!
"""
import argparse
import json
import math
import os
import sys
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from h4_polytopes import (
    build_h4_generators_zphi, build_h4_polytope, zp_add, zp_sub, zp_neg, zp_mul, zp_dot4, zp_to_float
)
from test_bsp_inradius import (
    zp_sign, zp_gcd_vec, zp_cross4, facet_inward_normals_zphi, cone_contains_ray, split_cone_rays
)


def rationalize_simplex(vec, denom=10**14):
    v = np.maximum(np.asarray(vec, dtype=np.float64), 0.0)
    s = float(np.sum(v))
    assert s > 0.0
    v = v / s
    ints = np.floor(v * denom + 0.5).astype(np.int64)
    ints = np.maximum(ints, 0)
    ints[int(np.argmax(ints))] += denom - int(np.sum(ints))
    assert int(np.sum(ints)) == denom and np.all(ints >= 0)
    return ints


def build_bsp_tree_dict(poly, roots2, orth_rays):
    """Build an explicit recursive BSP tree dict with exact Z[phi] hyperplanes and leaf vertex indices."""
    pairs_f = poly["pairs_f"]
    pairs_zphi = poly["pairs_zphi"]
    verts_f = np.vstack([pairs_f, -pairs_f])
    verts_zphi = list(pairs_zphi) + [tuple(zp_neg(c) for c in v) for v in pairs_zphi]

    hull = ConvexHull(verts_f)
    orth_f = np.array([[zp_to_float(c) for c in r] for r in orth_rays], dtype=np.float64)
    orth_f = orth_f / np.linalg.norm(orth_f, axis=1, keepdims=True)
    c_center = np.mean(orth_f, axis=0)
    c_center /= np.linalg.norm(c_center)
    orth_radius = max(np.arccos(np.clip(np.dot(c_center, r), -1, 1)) for r in orth_f)
    roots_f = np.array([[zp_to_float(c) / 2.0 for c in r] for r in roots2], dtype=np.float64)

    active_simplices = []
    for s in hull.simplices:
        vs = verts_f[list(s)]
        mv = np.mean(vs, axis=0)
        mv /= np.linalg.norm(mv)
        if np.arccos(np.clip(np.dot(mv, c_center), -1, 1)) > orth_radius + 0.35:
            continue
        A_ub = np.zeros((4, 5))
        A_ub[:, :4] = -(roots_f @ vs.T)
        A_ub[:, 4] = 1.0
        res = linprog([0, 0, 0, 0, -1], A_ub=A_ub, b_ub=np.zeros(4),
                      A_eq=[[1, 1, 1, 1, 0]], b_eq=[1.0],
                      bounds=[(0, None)] * 4 + [(None, None)], method="highs")
        if res.success and res.x[4] > 1e-9:
            W = [verts_zphi[int(i)] for i in s]
            h0 = zp_cross4(W[1], W[2], W[3])
            if zp_sign(zp_dot4(h0, W[0])) != 0:
                active_simplices.append(tuple(int(i) for i in s))

    simp_normals = [facet_inward_normals_zphi([verts_zphi[i] for i in s]) for s in active_simplices]

    def build_node(rays_cur, active_ids, depth=0):
        for sid in active_ids:
            if all(cone_contains_ray(simp_normals[sid], r) for r in rays_cur):
                return {
                    "kind": "leaf",
                    "verts": list(active_simplices[sid]),
                    "verts_zphi": [[[int(a), int(b)] for a, b in verts_zphi[i]] for i in active_simplices[sid]],
                }
        assert depth < 25
        best_h = None
        best_score = 10**9
        for sid in active_ids:
            for h in simp_normals[sid]:
                rp, rn = split_cone_rays(rays_cur, h)
                if rp is None:
                    continue
                c_pos, c_neg = 0, 0
                for oid in active_ids:
                    ws = [verts_zphi[i] for i in active_simplices[oid]]
                    ss = [zp_sign(zp_dot4(h, w)) for w in ws]
                    if any(x > 0 for x in ss):
                        c_pos += 1
                    if any(x < 0 for x in ss):
                        c_neg += 1
                score = max(c_pos, c_neg) * 100 + (c_pos + c_neg)
                if score < best_score:
                    best_score = score
                    best_h = (h, rp, rn)
        assert best_h is not None
        h, rp, rn = best_h
        ids_pos, ids_neg = [], []
        for oid in active_ids:
            ws = [verts_zphi[i] for i in active_simplices[oid]]
            ss = [zp_sign(zp_dot4(h, w)) for w in ws]
            if any(x > 0 for x in ss):
                ids_pos.append(oid)
            if any(x < 0 for x in ss):
                ids_neg.append(oid)
        return {
            "kind": "split",
            "h_zphi": [[int(a), int(b)] for a, b in h],
            "pos": build_node(rp, ids_pos, depth + 1),
            "neg": build_node(rn, ids_neg, depth + 1),
        }

    tree = build_node(list(orth_rays), list(range(len(active_simplices))), 0)
    return tree


def count_leaves(node):
    if node["kind"] == "leaf":
        return 1
    return count_leaves(node["pos"]) + count_leaves(node["neg"])


def export_all(npz_path):
    w = dict(np.load(npz_path, allow_pickle=False))
    seeds_arr = w["seeds_zphi"]
    seeds_zphi = [tuple((int(seeds_arr[s, d, 0]), int(seeds_arr[s, d, 1])) for d in range(4))
                  for s in range(seeds_arr.shape[0])]

    roots2, gens2, orth_rays = build_h4_generators_zphi()
    poly = build_h4_polytope(seeds_zphi, gens2)
    m = poly["m"]
    assert m == w["pairs_f"].shape[0]
    # Verify exact vertex ordering match between build_h4_polytope and npz pairs_f!
    assert np.max(np.abs(poly["pairs_f"] - w["pairs_f"])) < 1e-12, "pairs_f ordering mismatch!"

    tree = build_bsp_tree_dict(poly, roots2, orth_rays)
    n_leaves = count_leaves(tree)

    base = os.path.splitext(npz_path)[0]
    bsp_path = base + "_bsp.json"
    with open(bsp_path, "w") as f:
        json.dump({
            "name": str(w["name"]),
            "m": m,
            "seeds_zphi": seeds_arr.tolist(),
            "n_leaves": n_leaves,
            "bsp_tree": tree,
        }, f, indent=2)
    print(f"Wrote BSP certificate ({n_leaves} leaves) to {bsp_path}")

    # Export plain-ASCII exact certificate for standalone C99 verifier!
    denom = 10**14
    w0_f = float(w["w0"]) if "w0" in w else 0.0
    sw_f = w["w"]
    all_w = np.concatenate([[w0_f], sw_f])
    ints = rationalize_simplex(all_w, denom=denom)
    w0_num = int(ints[0])
    w_nums = [int(x) for x in ints[1:]]

    v0_f = float(w["v0"])
    v0_denom = 10**10
    v0_num = int(math.floor(v0_f * v0_denom))

    A_s = w["a"]
    B_s = w["b"]
    K = len(w_nums)
    assert A_s.shape == (K, m) and B_s.shape == (K, m)

    # Flatten BSP tree in pre-order for trivial C99 parsing!
    # Node format:
    #   SPLIT a0 b0 a1 b1 a2 b2 a3 b3
    #   LEAF v0_zphi(8 ints) v1_zphi(8 ints) v2_zphi(8 ints) v3_zphi(8 ints)
    bsp_lines = []
    def emit_bsp(node):
        if node["kind"] == "leaf":
            vals = []
            for v in node["verts_zphi"]:
                for a, b in v:
                    vals.append(str(a)); vals.append(str(b))
            bsp_lines.append("LEAF " + " ".join(vals))
        else:
            vals = []
            for a, b in node["h_zphi"]:
                vals.append(str(a)); vals.append(str(b))
            bsp_lines.append("SPLIT " + " ".join(vals))
            emit_bsp(node["pos"])
            emit_bsp(node["neg"])
    emit_bsp(tree)

    txt_path = base + "_cert.txt"
    with open(txt_path, "w") as f:
        f.write(f"KG4_H4_CERT_V1\n")
        f.write(f"SEEDS {len(seeds_zphi)}\n")
        for s in seeds_zphi:
            f.write(" ".join(f"{a} {b}" for a, b in s) + "\n")
        f.write(f"M {m}\n")
        # Write canonical pair ordering as exact Z[phi]^4 tuples so C99 matches bit-for-bit!
        for v in poly["pairs_zphi"]:
            f.write(" ".join(f"{a} {b}" for a, b in v) + "\n")
        f.write(f"BSP_NODES {len(bsp_lines)}\n")
        for line in bsp_lines:
            f.write(line + "\n")
        f.write(f"V0 {v0_num} {v0_denom}\n")
        f.write(f"WEIGHTS {K} {denom} {w0_num}\n")
        for k in range(K):
            astr = "".join("+" if A_s[k, i] > 0 else "-" for i in range(m))
            bstr = "".join("+" if B_s[k, i] > 0 else "-" for i in range(m))
            f.write(f"{w_nums[k]} {astr} {bstr}\n")
    print(f"Wrote standalone ASCII certificate ({os.path.getsize(txt_path)/1024:.1f} KB) to {txt_path}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("npz")
    args = ap.parse_args()
    export_all(args.npz)
