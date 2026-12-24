#!/usr/bin/env python3
"""
Export a Voronoi-colouring certificate JSON (chi-r5-124 / chi-r6-320 / chi-r7-832)
to Mathlib-free pure-integer Lean data (`*Data.lean`) + `decide +kernel` checks (`*Check.lean`)
+ Mathlib bridge (`*.lean`) for `ChiLean.KernelTypes` / `ChiLean.KernelCert`.

File layout:
  - `*Data.lean` & `*Check.lean` import ONLY `ChiLean.KernelTypes` (zero Mathlib imports!),
    emitting bottom-up `BTree` sub-definitions of bounded size (<= 32 nodes per `def`) so
    elaboration uses O(1) recursion depth and `decide +kernel` runs in Lean core with **0 axioms**.
  - `*.lean` imports `ChiLean.KernelCert` + `ChiLean.*Check` to produce `chi_R{n}_le_{k}_kernel`
    and `chromaticNumber_R{n}_le_{k}_kernel` with only `[propext, Classical.choice, Quot.sound]`.
"""

import sys as _sys
if not __debug__:
    _sys.exit("Verification requires assertions (do not run with python -O)")
import argparse
from fractions import Fraction as F
from functools import reduce
import json
from math import gcd, isqrt
from pathlib import Path
import time


def lcm(a: int, b: int) -> int:
    return (a * b) // gcd(a, b) if a and b else 0


def lcm_many(xs) -> int:
    return reduce(lcm, xs, 1)


def gauss_inv_rat(A):
    n = len(A)
    M = [A[i][:] + [F(int(i == j)) for j in range(n)] for i in range(n)]
    for col in range(n):
        p = next(r for r in range(col, n) if M[r][col] != 0)
        M[col], M[p] = M[p], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [row[n:] for row in M]


def fmt_int(x: int) -> str:
    return str(x) if x >= 0 else f"({x})"


def fmt_list_z(xs) -> str:
    return "[" + ", ".join(fmt_int(x) for x in xs) + "]"


def fmt_mat_z(rs) -> str:
    return "[" + ", ".join(fmt_list_z(r) for r in rs) + "]"


def build_flat_btree_defs(pairs: list, type_name: str, name_prefix: str, render_fn, max_inline: int = 31):
    """
    Build bottom-up flat `def` bindings for a `BTree` so no single Lean expression exceeds
    `max_inline` constructors (avoiding `maxRecDepth` in Lean's elaborator for any |W|!).
    Returns `(defs_lines, root_expr)`.
    """
    defs = []
    counter = [0]

    def rec(ps):
        if not ps:
            return ".empty"
        rv = None
        lp, rp = [], []
        for idx, val in ps:
            if idx == 0:
                rv = val
            else:
                k = idx - 1
                if k % 2 == 0:
                    lp.append((k // 2, val))
                else:
                    rp.append((k // 2, val))
        l_expr = rec(lp)
        r_expr = rec(rp)
        v_str = f"(some {render_fn(rv)})" if rv is not None else "none"
        expr = f"(BTree.node {v_str} {l_expr} {r_expr})"
        if len(ps) >= max_inline:
            dname = f"{name_prefix}_{counter[0]}"
            counter[0] += 1
            defs.append(f"def {dname} : BTree {type_name} :=\n  {expr}")
            return dname
        return expr

    root_expr = rec(pairs)
    return defs, root_expr


def split_btree_pairs(items: list, depth: int):
    shards = []

    def rec(pairs, d, tag):
        if d == 0 or not pairs:
            idx = len(shards)
            shards.append((tag or "root", pairs))
            return ("shard", idx)
        rv = None
        lp, rp = [], []
        for k0, val in pairs:
            if k0 == 0:
                rv = val
            else:
                k = k0 - 1
                if k % 2 == 0:
                    lp.append((k // 2, val))
                else:
                    rp.append((k // 2, val))
        ln = rec(lp, d - 1, tag + "L")
        rn = rec(rp, d - 1, tag + "R")
        return ("node", rv, ln, rn)

    shape = rec(list(enumerate(items)), depth, "")
    return shape, shards


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_json", type=Path)
    ap.add_argument("k_colors", type=int)
    ap.add_argument("prefix", type=str)
    ap.add_argument("out_dir", type=Path)
    ap.add_argument("--shards", type=int, default=0, help="BTree split depth (2^depth vertex shards)")
    args = ap.parse_args()

    t0 = time.time()
    c = json.loads(args.cert_json.read_text())
    L_q = [[F(x) for x in row] for row in c["L"]]
    n = len(L_q)
    Minv_q = gauss_inv_rat(L_q)

    B = []
    for j in range(n):
        s = 4 * sum(x * x for x in Minv_q[j])
        b = isqrt(s.numerator // s.denominator)
        while b * b < s:
            b += 1
        B.append(b)

    dl = lcm_many(x.denominator for row in L_q for x in row)
    dM = lcm_many(x.denominator for row in Minv_q for x in row)
    L_int = [[int(x * dl) for x in row] for row in L_q]
    Minv_int = [[int(x * dM) for x in row] for row in Minv_q]

    verts_q = [[F(x) for x in v] for v in c["vertices"]]
    dv = lcm_many(x.denominator for v in verts_q for x in v)
    verts_int = [[int(x * dv) for x in v] for v in verts_q]
    v_int_index = {tuple(v): idx for idx, v in enumerate(verts_int)}

    facets_z = [[int(x) for x in f] for f in c["facet_vectors_z"]]
    facets_data = []
    for f in facets_z:
        Lf_q = [sum(L_q[i][j] * f[j] for j in range(n)) for i in range(n)]
        Lf_int = [sum(L_int[i][j] * f[j] for j in range(n)) for i in range(n)]
        norm_sq_q = sum(x * x for x in Lf_q)
        norm_sq_int = sum(x * x for x in Lf_int)
        facets_data.append((f, Lf_q, norm_sq_q / 2, Lf_int, norm_sq_int))

    two_dl = 2 * dl
    two_dl_dv = 2 * dl * dv
    v_entries = []
    for vid, w_int in enumerate(verts_int):
        fw_dots = []
        tight_ids = []
        for fid, (_, _, _, Lf_int, norm_sq_int) in enumerate(facets_data):
            dot_fw = sum(a * b for a, b in zip(Lf_int, w_int))
            fw_dots.append(dot_fw)
            if two_dl * dot_fw == dv * norm_sq_int:
                tight_ids.append(fid)
        assert len(tight_ids) == n, f"vertex {vid} had {len(tight_ids)} tight facets"
        V_mat = [facets_data[fid][1] for fid in tight_ids]
        Vi = gauss_inv_rat(V_mat)
        E_q = [[-Vi[k][j] for k in range(n)] for j in range(n)]
        dE = lcm_many(x.denominator for row in E_q for x in row)
        E_int = [[int(E_q[j][k] * dE) for k in range(n)] for j in range(n)]
        eT_int = [[E_int[j][k] for j in range(n)] for k in range(n)]

        steps = []
        for j in range(n):
            ej_int = E_int[j]
            best_num, best_den = None, None
            for fid, (_, _, _, Lf_int, norm_sq_int) in enumerate(facets_data):
                a_int = sum(x * y for x, y in zip(Lf_int, ej_int))
                if a_int > 0:
                    s_num = (dv * norm_sq_int - two_dl * fw_dots[fid]) * dE
                    s_den = two_dl_dv * a_int
                    if best_num is None or s_num * best_den < best_num * s_den:
                        best_num, best_den = s_num, s_den
            assert best_num is not None and best_num > 0
            g_t = gcd(best_num, best_den)
            t_num, t_den = best_num // g_t, best_den // g_t
            scale = dE * t_den
            step_scale = dv * t_num
            nb_int = tuple((w_int[k] * scale + step_scale * ej_int[k]) // scale for k in range(n))
            assert all((w_int[k] * scale + step_scale * ej_int[k]) == nb_int[k] * scale for k in range(n))
            nb_id = v_int_index[nb_int]
            steps.append((tight_ids[j], t_num, t_den, nb_id))
        v_entries.append((w_int, dE, eT_int, steps))

    halfspace_map = {}
    halfspaces = []

    def get_halfspace_id(g_q_tuple):
        if g_q_tuple in halfspace_map:
            return halfspace_map[g_q_tuple]
        dg = lcm_many(x.denominator for x in g_q_tuple)
        g_int = [int(x * dg) for x in g_q_tuple]
        M_int = max(sum(g_int[i] * w_int[i] for i in range(n)) for w_int in verts_int)
        uid = len(halfspaces)
        halfspaces.append((g_int, dg, M_int))
        halfspace_map[g_q_tuple] = uid
        return uid

    sep_entries = []
    for s in c["separations"]:
        z_int = [int(x) for x in s["z"]]
        g_pos = tuple(F(x) for x in s["g"])
        g_neg = tuple(-x for x in g_pos)
        u_pos = get_halfspace_id(g_pos)
        u_neg = get_halfspace_id(g_neg)
        sep_entries.append((z_int, u_pos, u_neg))

    cm = c["coloring_map"]
    rows_z = [[int(x) for x in r] for r in cm["rows"]]
    mods_nat = [int(m) for m in cm["moduli"]]
    r_cnt = len(rows_z)

    def render_facet(fc):
        f, _, _, Lf_int, norm_sq_int = fc
        return f"⟨{fmt_list_z(f)}, {fmt_list_z(Lf_int)}, {fmt_int(norm_sq_int)}⟩"

    def render_ve(ve):
        w_int, dE, eT_int, steps = ve
        st_str = "[" + ", ".join(f"⟨{fid}, {fmt_int(tn)}, {td}, {nb}⟩" for fid, tn, td, nb in steps) + "]"
        return f"⟨{fmt_list_z(w_int)}, {dE}, {fmt_mat_z(eT_int)}, {st_str}⟩"

    def render_hs(hs):
        g_int, dg, M_int = hs
        return f"⟨{fmt_list_z(g_int)}, {dg}, {fmt_int(M_int)}⟩"

    args.out_dir.mkdir(parents=True, exist_ok=True)
    pfx = args.prefix
    pl = pfx.lower()

    f_defs, f_root = build_flat_btree_defs(list(enumerate(facets_data)), "FacetZ", f"{pl}FN", render_facet, 15)
    h_defs, h_root = build_flat_btree_defs(list(enumerate(halfspaces)), "HalfspaceZ", f"{pl}HN", render_hs, 15)
    seps_str = "[" + ",\n    ".join(f"⟨{fmt_list_z(z)}, {up}, {un}⟩" for z, up, un in sep_entries) + "]"

    if args.shards == 0:
        v_defs, v_root = build_flat_btree_defs(list(enumerate(v_entries)), "VEntryZ", f"{pl}VN", render_ve, 15)
        data_file = args.out_dir / f"{pfx}Data.lean"
        chk_file = args.out_dir / f"{pfx}Check.lean"
        thm_file = args.out_dir / f"{pfx}.lean"

        data_file.write_text(
            "import ChiLean.KernelTypes\n\nnamespace ChiLean\n\n"
            + "\n\n".join(f_defs) + f"\n\ndef {pl}FTree : BTree FacetZ := {f_root}\n\n"
            + "\n\n".join(v_defs) + f"\n\ndef {pl}VTree : BTree VEntryZ := {v_root}\n\n"
            + "\n\n".join(h_defs) + f"\n\ndef {pl}HTree : BTree HalfspaceZ := {h_root}\n\n"
            + f"""def {pl}Cert : KernelCert where
  n := {n}
  r := {r_cnt}
  dl := {dl}
  dM := {dM}
  dv := {dv}
  L := {fmt_mat_z(L_int)}
  Minv := {fmt_mat_z(Minv_int)}
  rows := {fmt_mat_z(rows_z)}
  mods := {fmt_list_z(mods_nat)}
  B := {fmt_list_z(B)}
  fTree := {pl}FTree
  vTree := {pl}VTree
  hTree := {pl}HTree
  seps := {seps_str}

end ChiLean
"""
        )

        chk_file.write_text(f"""import ChiLean.{pfx}Data

/-! Mathlib-free `decide +kernel` verification (**0 axioms**, **0 `native_decide`**). -/

namespace ChiLean

theorem {pl}_header_ok : checkHeader {pl}Cert {args.k_colors} = true := by
  decide +kernel

theorem {pl}_verts_ok : checkVertices {pl}Cert = true := by
  decide +kernel

theorem {pl}_halfspaces_ok : checkHalfspaces {pl}Cert = true := by
  decide +kernel

theorem {pl}_sublattice_ok : checkSublattice {pl}Cert = true := by
  decide +kernel

#print axioms {pl}_header_ok
#print axioms {pl}_verts_ok
#print axioms {pl}_halfspaces_ok
#print axioms {pl}_sublattice_ok

end ChiLean
""")

        thm_file.write_text(f"""import ChiLean.KernelCert
import ChiLean.{pfx}Check

namespace ChiLean

theorem chi_R{n}_le_{args.k_colors}_kernel :
    ∃ f : EuclideanSpace ℝ (Fin {n}) → Fin {args.k_colors}, ∀ p q, dist p q = 1 → f p ≠ f q :=
  fin_coloring_of_kernel_parts {pl}Cert {args.k_colors}
    {pl}_header_ok {pl}_verts_ok {pl}_halfspaces_ok {pl}_sublattice_ok

theorem unitDistGraph{n}_colorable_kernel : (unitDistGraph {n}).Colorable {args.k_colors} := by
  obtain ⟨f, hf⟩ := chi_R{n}_le_{args.k_colors}_kernel
  exact colorable_of_fin_coloring f hf

theorem chromaticNumber_R{n}_le_{args.k_colors}_kernel :
    (unitDistGraph {n}).chromaticNumber ≤ {args.k_colors} :=
  unitDistGraph{n}_colorable_kernel.chromaticNumber_le

#print axioms chi_R{n}_le_{args.k_colors}_kernel
#print axioms chromaticNumber_R{n}_le_{args.k_colors}_kernel

end ChiLean
""")
        print(f"Exported Mathlib-free {pfx}Data / {pfx}Check + {pfx} in {time.time() - t0:.2f}s "
              f"(|W|={len(v_entries)}, |F|={len(facets_data)}, |H|={len(halfspaces)}, |seps|={len(sep_entries)})")
    else:
        shape, shards = split_btree_pairs(v_entries, args.shards)
        shard_imports = []
        for s_idx, (tag, pairs) in enumerate(shards):
            s_defs, s_root = build_flat_btree_defs(pairs, "VEntryZ", f"{pl}VS{s_idx}", render_ve, 15)
            sf = args.out_dir / f"{pfx}VData{s_idx}.lean"
            sf.write_text(
                "import ChiLean.KernelTypes\n\nnamespace ChiLean\n\n"
                + ("\n\n".join(s_defs) + "\n\n" if s_defs else "")
                + f"def {pl}VShard{s_idx} : BTree VEntryZ :=\n  {s_root}\n\nend ChiLean\n"
            )
            shard_imports.append(f"import ChiLean.{pfx}VData{s_idx}")

        def assemble_vtree(node):
            if node[0] == "shard":
                return f"{pl}VShard{node[1]}"
            _, rv, ln, rn = node
            vs = f"(some {render_ve(rv)})" if rv is not None else "none"
            return f"(BTree.node {vs} {assemble_vtree(ln)} {assemble_vtree(rn)})"

        data_file = args.out_dir / f"{pfx}Data.lean"
        data_file.write_text(
            "\n".join(shard_imports) + "\n\nnamespace ChiLean\n\n"
            + "\n\n".join(f_defs) + f"\n\ndef {pl}FTree : BTree FacetZ := {f_root}\n\n"
            + f"def {pl}VTree : BTree VEntryZ :=\n  {assemble_vtree(shape)}\n\n"
            + "\n\n".join(h_defs) + f"\n\ndef {pl}HTree : BTree HalfspaceZ := {h_root}\n\n"
            + f"""def {pl}Cert : KernelCert where
  n := {n}
  r := {r_cnt}
  dl := {dl}
  dM := {dM}
  dv := {dv}
  L := {fmt_mat_z(L_int)}
  Minv := {fmt_mat_z(Minv_int)}
  rows := {fmt_mat_z(rows_z)}
  mods := {fmt_list_z(mods_nat)}
  B := {fmt_list_z(B)}
  fTree := {pl}FTree
  vTree := {pl}VTree
  hTree := {pl}HTree
  seps := {seps_str}

end ChiLean
"""
        )

        shard_thm_imports = []
        for s_idx in range(len(shards)):
            stf = args.out_dir / f"{pfx}Shard{s_idx}.lean"
            stf.write_text(f"""import ChiLean.{pfx}Data
namespace ChiLean
theorem {pl}_vshard_{s_idx}_ok :
    btreeAll (checkVertex {n} {dl} {dv} {pl}FTree {pl}VTree) {pl}VShard{s_idx} = true := by
  decide +kernel
end ChiLean
""")
            shard_thm_imports.append(f"import ChiLean.{pfx}Shard{s_idx}")

        spine_theorems = []
        spine_counter = [0]

        def build_spine_proof(node) -> str:
            if node[0] == "shard":
                return f"{pl}_vshard_{node[1]}_ok"
            _, rv, ln, rn = node
            lp = build_spine_proof(ln)
            rp = build_spine_proof(rn)
            if rv is None:
                return f"(btreeAll_node_none _ _ _ {lp} {rp})"
            idx = spine_counter[0]
            spine_counter[0] += 1
            tname = f"{pl}_vspine_{idx}_ok"
            spine_theorems.append(
                f"theorem {tname} : checkVertex {n} {dl} {dv} {pl}FTree {pl}VTree {render_ve(rv)} = true := by\n  decide +kernel"
            )
            return f"(btreeAll_node_some _ _ _ _ {tname} {lp} {rp})"

        assembled_proof = build_spine_proof(shape)
        spine_src = "\n\n".join(spine_theorems)

        chk_file = args.out_dir / f"{pfx}Check.lean"
        chk_file.write_text(
            "\n".join(shard_thm_imports) + f"""

namespace ChiLean

{spine_src}

theorem {pl}_header_ok : checkHeader {pl}Cert {args.k_colors} = true := by
  decide +kernel

theorem {pl}_verts_ok : checkVertices {pl}Cert = true :=
  {assembled_proof}

theorem {pl}_halfspaces_ok : checkHalfspaces {pl}Cert = true := by
  decide +kernel

theorem {pl}_sublattice_ok : checkSublattice {pl}Cert = true := by
  decide +kernel

end ChiLean
"""
        )

        thm_file = args.out_dir / f"{pfx}.lean"
        thm_file.write_text(f"""import ChiLean.KernelCert
import ChiLean.{pfx}Check

namespace ChiLean

theorem chi_R{n}_le_{args.k_colors}_kernel :
    ∃ f : EuclideanSpace ℝ (Fin {n}) → Fin {args.k_colors}, ∀ p q, dist p q = 1 → f p ≠ f q :=
  fin_coloring_of_kernel_parts {pl}Cert {args.k_colors}
    {pl}_header_ok {pl}_verts_ok {pl}_halfspaces_ok {pl}_sublattice_ok

theorem unitDistGraph{n}_colorable_kernel : (unitDistGraph {n}).Colorable {args.k_colors} := by
  obtain ⟨f, hf⟩ := chi_R{n}_le_{args.k_colors}_kernel
  exact colorable_of_fin_coloring f hf

theorem chromaticNumber_R{n}_le_{args.k_colors}_kernel :
    (unitDistGraph {n}).chromaticNumber ≤ {args.k_colors} :=
  unitDistGraph{n}_colorable_kernel.chromaticNumber_le

#print axioms chi_R{n}_le_{args.k_colors}_kernel
#print axioms chromaticNumber_R{n}_le_{args.k_colors}_kernel

end ChiLean
""")
        print(f"Exported Mathlib-free sharded ({len(shards)} shards) {pfx} in {time.time() - t0:.2f}s "
              f"(|W|={len(v_entries)}, |F|={len(facets_data)}, |H|={len(halfspaces)}, |seps|={len(sep_entries)})")


if __name__ == "__main__":
    main()
