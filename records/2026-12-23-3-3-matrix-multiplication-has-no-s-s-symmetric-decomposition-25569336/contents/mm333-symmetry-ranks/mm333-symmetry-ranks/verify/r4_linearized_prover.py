#!/usr/bin/env python3
"""Linearized projective-chart Hilbert Nullstellensatz prover over K <= C (Q, Q(w), Q(i)).

Key 100%-LOSSLESS algebraic reductions (preserving V_C(I) exactly, including degenerate zero orbits!):
  1. `q == "1"` orbit (u (x) v (x) w):
     - On chart (k, j) for block 0 (u) and block 1 (v): u_0=...=u_{k-1}=0, u_k=1; v_0=...=v_{j-1}=0, v_j=1.
     - Absorbs u_k * v_j into w; zero tensor (u=0 or v=0 or w=0) is ALREADY covered by w=0 in EVERY chart!
     - Special case: whenever dim(block 0) == 1 (resp. dim(block 1) == 1), setting u_0=1 (resp. v_0=1)
       is 100% lossless with ZERO branching!
  2. `q == "Z2"` orbit (x_a (x) M x_a (x) x_c):
     - On chart k for block 0 (x_a): x_{a,0}=...=x_{a,k-1}=0, x_{a,k}=1; absorbs x_{a,k}^2 into x_c!
     - Zero tensor is ALREADY covered by x_c = 0 in EVERY chart!
     - Special case: whenever dim(block 0) == 1, setting x_{a,0}=1 is 100% lossless with ZERO branching,
       turning the entire orbit into a PURELY DEGREE-1 LINEAR contribution in x_c!
  3. `q in ("C3", "S3")` orbit (M_0 x (x) M_1 x (x) M_2 x):
     - Over algebraically closed C, write x = x_k * (0,...,0,1,y_{k+1},...,y_{d-1}) and s = x_k^3 in C!
     - The orbit tensor becomes s * T(0,...,0,1,y_{k+1},...,y_{d-1}), LINEAR IN s!
     - Zero tensor (x=0) is ALREADY covered by s = 0 in EVERY chart!
     - Special case: whenever dim(block 0) == 1, T(x) = s * T(1) is 100% lossless with ZERO branching
       and PURELY DEGREE-1 LINEAR in s (eliminating cubic x^3 completely)!

Every chart's Singular Nullstellensatz identity sum_j c_j(x) * f_j(x) == 1 is independently
replayed to `1` in pure-Python exact K[x] arithmetic before returning UNSAT!
"""

from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import brent_spec
from r2_complex_classify import (
    COrbitFamily,
    QQuad,
    mat_mul_k,
    mat_vec_k,
    q_int,
    q_one,
    q_zero,
)
from r2_complex_singular_prover import (
    Poly,
    parse_singular_poly,
    poly_add,
    poly_const,
    poly_mul,
    poly_to_singular,
    poly_var,
    poly_zero,
)


def build_linearized_chart_polys(
    fams: List[COrbitFamily],
    mset: Tuple[int, ...],
    reps: List[Tuple[int, int, int]],
    mode: str,
    chart_choices: Optional[Dict[Tuple[int, int], int]] = None,
) -> Tuple[List[str], List[Poly], List[Tuple[int, int, int, str]]]:
    """Build exact linearized polynomials for `mset` under explicit projective chart choices!

    `chart_choices` maps `(slot_idx, block_idx) -> k` (0 <= k < dim(block)) meaning:
      - for `q=="1"` (block_idx in {0, 1}) or `q=="Z2"` (block_idx == 0):
          coords 0..k-1 are 0, coord k is 1 (absorbed into the free target block!).
      - for `q in ("C3", "S3")` (block_idx == 0):
          coords 0..k-1 are 0, coord k is 1, coords k+1..d-1 are y_j, AND the entire orbit
          tensor is multiplied by a fresh DEGREE-1 scalar variable `s_i` (= x_k^3 over C)!

    AUTOMATICALLY applies 100%-lossless 1-chart reductions whenever dim == 1:
      - `q=="1"`: dim(block 0)==1 -> chart 0; dim(block 1)==1 -> chart 0!
      - `q=="Z2"`: dim(block 0)==1 -> chart 0!
      - `q in ("C3","S3")`: dim(block 0)==1 -> chart 0 (purely linear scalar `s_i`)!

    Returns `(var_names, polys, unchosen_splittable_blocks)` where each splittable block entry is
    `(slot_idx, block_idx, dim, qtype)` sorted by smallest `dim` first!
    """
    choices = dict(chart_choices or {})
    z, o = q_zero(mode), q_one(mode)
    var_names: List[str] = []

    def new_var(prefix: str) -> int:
        vid = len(var_names)
        var_names.append(f"{prefix}{vid}")
        return vid

    # Pre-assign automatic 1-dim reductions and record remaining splittable blocks
    splittable: List[Tuple[int, int, int, str]] = []
    slot_specs = []
    for si, fid in enumerate(mset):
        fam = fams[fid]
        qt = fam.quotient_type
        dims = [len(b) for b in fam.block_bases]
        if qt == "1":
            for bi in (0, 1):
                if dims[bi] == 1:
                    choices.setdefault((si, bi), 0)
                elif (si, bi) not in choices:
                    splittable.append((si, bi, dims[bi], qt))
        elif qt == "Z2":
            if dims[0] == 1:
                choices.setdefault((si, 0), 0)
            elif (si, 0) not in choices:
                splittable.append((si, 0, dims[0], qt))
        elif qt in ("C3", "S3"):
            if dims[0] == 1:
                choices.setdefault((si, 0), 0)
            elif (si, 0) not in choices:
                splittable.append((si, 0, dims[0], qt))

        # Allocate variables for each block (and linear scalar s if C3/S3 chart chosen!)
        blk_exprs: List[List[Poly]] = []
        orbit_scalar: Optional[Poly] = None
        for bi, d in enumerate(dims):
            if (si, bi) in choices:
                k = choices[(si, bi)]
                assert 0 <= k < d
                exprs = [poly_zero() for _ in range(d)]
                exprs[k] = poly_const(o)
                for j in range(k + 1, d):
                    exprs[j] = poly_var(new_var("y"), mode)
                blk_exprs.append(exprs)
                if qt in ("C3", "S3") and bi == 0:
                    orbit_scalar = poly_var(new_var("s"), mode)
            else:
                blk_exprs.append([poly_var(new_var("x"), mode) for _ in range(d)])
        slot_specs.append((si, fam, blk_exprs, orbit_scalar))

    # Build the exact Brent orbit polynomials!
    n_eq = len(reps)
    eq_polys: List[Poly] = [poly_const(-q_int(brent_spec.brent_rhs(3, 3, 3, a, b, c), mode)) for (a, b, c) in reps]

    for si, fam, blk_exprs, orbit_scalar in slot_specs:
        # Compute representative 3 slot vectors (length 9 of Poly)
        rep_vecs: List[List[Poly]] = []
        for slot_j in range(3):
            bi = fam.slot_block[slot_j]
            M_j = fam.slot_mats[slot_j]
            basis_j = [mat_vec_k(M_j, bv, mode) for bv in fam.block_bases[bi]]
            vec = [poly_zero() for _ in range(9)]
            for coord_poly, bvec in zip(blk_exprs[bi], basis_j):
                if not coord_poly:
                    continue
                for r in range(9):
                    if not bvec[r].is_zero():
                        vec[r] = poly_add(vec[r], poly_mul(coord_poly, poly_const(bvec[r])))
            rep_vecs.append(vec)

        # Accumulate orbit sum over all coset reps
        orb_acc: List[Poly] = [poly_zero() for _ in range(n_eq)]
        for g in fam.coset_reps:
            # Map rep_vecs through g
            g_vecs: List[List[Poly]] = [None, None, None]  # type: ignore
            for src_s in range(3):
                dst_s = g.pi[src_s]
                M = g.M[src_s]
                src_v = rep_vecs[src_s]
                dst_v = [poly_zero() for _ in range(9)]
                for r in range(9):
                    acc = poly_zero()
                    row = M[r]
                    for c in range(9):
                        if not row[c].is_zero() and src_v[c]:
                            acc = poly_add(acc, poly_mul(poly_const(row[c]), src_v[c]))
                    dst_v[r] = acc
                g_vecs[dst_s] = dst_v
            u_v, v_v, w_v = g_vecs[0], g_vecs[1], g_vecs[2]
            for eq_i, (a, b, c) in enumerate(reps):
                if u_v[a] and v_v[b] and w_v[c]:
                    prod = poly_mul(poly_mul(u_v[a], v_v[b]), w_v[c])
                    if prod:
                        orb_acc[eq_i] = poly_add(orb_acc[eq_i], prod)

        if orbit_scalar is not None:
            for eq_i in range(n_eq):
                if orb_acc[eq_i]:
                    eq_polys[eq_i] = poly_add(eq_polys[eq_i], poly_mul(orbit_scalar, orb_acc[eq_i]))
        else:
            for eq_i in range(n_eq):
                if orb_acc[eq_i]:
                    eq_polys[eq_i] = poly_add(eq_polys[eq_i], orb_acc[eq_i])

    # Sort splittable blocks: prefer smallest dim, and prefer C3/S3 (turns cubic->linear!) and Z2!
    prio = {"C3": 0, "S3": 0, "Z2": 1, "1": 2}
    splittable.sort(key=lambda t: (t[2], prio.get(t[3], 3), t[0], t[1]))
    return var_names, eq_polys, splittable


def prove_unsat_singular_fast(
    var_names: List[str],
    polys: List[Poly],
    mode: str,
    timeout_s: int = 20,
    use_slimgb: bool = True,
    compute_lift: bool = True,
) -> Dict:
    """Call Singular (`slimgb` or `groebner`) + `lift(I, ideal(1))` and independently replay in pure Python K[x]!"""
    t0 = time.time()
    # Quick constant contradiction check!
    for idx, p in enumerate(polys):
        if len(p) == 1 and () in p and not p[()].is_zero():
            inv_c = p[()].inv()
            return {
                "status": "UNSAT_CONST",
                "verified_nullstellensatz": True,
                "sec": round(time.time() - t0, 4),
                "nvars": len(var_names),
                "num_cofactors": 1,
                "cert_bytes": len(inv_c.to_singular()) + 12,
                "cofactors": {str(idx): inv_c.to_singular()},
            }

    # Check if all polynomials are purely rational (b == 0)
    all_rat = all(c.b == 0 for p in polys for c in p.values())
    nz_indices = [i for i, p in enumerate(polys) if p]
    if not nz_indices:
        return {"status": "NON_EMPTY_OVER_C", "dim": len(var_names), "sec": round(time.time() - t0, 4)}

    # Collect only variables actually appearing in nz_indices
    used_vids = sorted({vid for i in nz_indices for mon in polys[i] for vid, _ in mon})
    if not used_vids:
        return {"status": "NON_EMPTY_OVER_C", "dim": 0, "sec": round(time.time() - t0, 4)}
    used_names = [var_names[v] for v in used_vids]
    vmap_full = {var_names[v]: v for v in used_vids}

    lines = ["option(noredefine);"]
    if all_rat:
        lines.append(f"ring r = 0, ({','.join(used_names)}), dp;")
    else:
        al = "w" if mode == "w" else "i"
        minp = "w^2+w+1" if mode == "w" else "i^2+1"
        lines.append(f"ring r = (0, {al}), ({','.join(used_names)}), dp;")
        lines.append(f"minpoly = {minp};")

    lines.append("ideal I =")
    for k, i in enumerate(nz_indices):
        sep = "," if k + 1 < len(nz_indices) else ";"
        lines.append("  " + poly_to_singular(polys[i], var_names) + sep)

    gb_cmd = "slimgb(I)" if use_slimgb else "groebner(I)"
    lines.append(f"ideal G = {gb_cmd};")
    lines.append("if (size(G) == 1 && deg(G[1]) == 0) {")
    lines.append('  print("STATUS=UNSAT");')
    if compute_lift:
        lines.append("  matrix T = lift(I, ideal(1));")
        lines.append("  int k;")
        lines.append("  for (k = 1; k <= nrows(T); k = k + 1) {")
        lines.append("    if (T[k,1] != 0) {")
        lines.append('      print("COF:" + string(k) + "=" + string(T[k,1]));')
        lines.append("    }")
        lines.append("  }")
    lines.append("} else {")
    lines.append('  print("STATUS=NON_EMPTY dim=" + string(dim(std(G))));')
    lines.append("}")
    lines.append("quit;")
    script = "\n".join(lines) + "\n"

    with tempfile.NamedTemporaryFile("w", suffix=".sing", delete=False) as tf:
        tf.write(script)
        sing_path = Path(tf.name)
    try:
        p = subprocess.run(["Singular", "-q", str(sing_path)], capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        sing_path.unlink(missing_ok=True)
        return {"status": "TIMEOUT", "sec": round(time.time() - t0, 4), "nvars": len(used_vids)}
    finally:
        sing_path.unlink(missing_ok=True)

    out = p.stdout
    if "STATUS=NON_EMPTY" in out:
        dim_val = None
        for ln in out.splitlines():
            if "dim=" in ln:
                try:
                    dim_val = int(ln.split("dim=")[1].strip())
                except Exception:
                    pass
        return {"status": "NON_EMPTY_OVER_C", "dim": dim_val, "sec": round(time.time() - t0, 4), "nvars": len(used_vids)}

    if "STATUS=UNSAT" not in out:
        return {"status": "ERROR", "stderr": p.stderr[-300:], "stdout": out[-300:], "sec": round(time.time() - t0, 4)}

    if not compute_lift:
        return {"status": "UNSAT", "verified_nullstellensatz": False, "sec": round(time.time() - t0, 4), "nvars": len(used_vids)}

    # Parse and independently replay EVERY cofactor in pure Python exact K[x]!
    cofactors: Dict[str, str] = {}
    acc = poly_zero()
    cert_bytes = 0
    for ln in out.splitlines():
        if ln.startswith("COF:"):
            body = ln[4:]
            k_str, expr = body.split("=", 1)
            orig_idx = nz_indices[int(k_str) - 1]
            cofactors[str(orig_idx)] = expr.strip()
            cert_bytes += len(expr)
            cp = parse_singular_poly(expr, vmap_full, mode)
            acc = poly_add(acc, poly_mul(cp, polys[orig_idx]))

    assert acc == poly_const(q_one(mode)), f"PURE-PYTHON NULLSTELLENSATZ REPLAY FAILED! got {len(acc)} terms"
    return {
        "status": "UNSAT",
        "verified_nullstellensatz": True,
        "sec": round(time.time() - t0, 4),
        "nvars": len(used_vids),
        "num_cofactors": len(cofactors),
        "cert_bytes": cert_bytes,
        "cofactors": cofactors,
    }


def prove_mset_linearized_charts(
    fams: List[COrbitFamily],
    reps: List[Tuple[int, int, int]],
    mode: str,
    mset: Tuple[int, ...],
    direct_timeout_s: int = 8,
    chart_timeout_s: int = 20,
    max_depth: int = 3,
    save_certs: bool = True,
) -> Dict:
    """Prove V_C(I(mset)) == empty using 100%-lossless linearized auto-reduction + projective chart tree!"""
    t_all = time.time()
    vn0, ps0, splittable0 = build_linearized_chart_polys(fams, mset, reps, mode)
    r0 = prove_unsat_singular_fast(vn0, ps0, mode, timeout_s=direct_timeout_s, use_slimgb=True, compute_lift=True)
    if r0["status"] in ("UNSAT", "UNSAT_CONST"):
        out = {
            "mset": list(mset),
            "orbit_sizes": [fams[i].orbit_size for i in mset],
            "method": "linearized_direct",
            "status": "UNSAT",
            "verified_nullstellensatz": True,
            "sec": r0["sec"],
            "nvars": r0.get("nvars", len(vn0)),
            "num_cofactors": r0.get("num_cofactors", 1),
            "cert_bytes": r0.get("cert_bytes", 0),
        }
        if save_certs and "cofactors" in r0 and r0.get("cert_bytes", 0) <= 500_000:
            out["cofactors"] = r0["cofactors"]
        return out
    if r0["status"] == "NON_EMPTY_OVER_C":
        return {
            "mset": list(mset),
            "orbit_sizes": [fams[i].orbit_size for i in mset],
            "method": "linearized_direct",
            "status": "NON_EMPTY_OVER_C",
            "dim": r0.get("dim"),
            "sec": r0["sec"],
            "nvars": len(vn0),
        }

    # Recursive 100%-lossless projective chart splitting across ALL block types (C3, S3, Z2, 1)!
    def rec(choices: Dict[Tuple[int, int], int], depth: int) -> Tuple[bool, List[Dict]]:
        vn, ps, spl = build_linearized_chart_polys(fams, mset, reps, mode, chart_choices=choices)
        if depth > 0:
            tmo = chart_timeout_s if depth < max_depth else chart_timeout_s * 2
            r = prove_unsat_singular_fast(vn, ps, mode, timeout_s=tmo, use_slimgb=True, compute_lift=True)
            if r["status"] in ("UNSAT", "UNSAT_CONST"):
                entry = {
                    "charts": {f"{si}:{bi}": k for (si, bi), k in sorted(choices.items())},
                    "status": r["status"],
                    "sec": r["sec"],
                    "nvars": r.get("nvars", len(vn)),
                    "cert_bytes": r.get("cert_bytes", 0),
                }
                if save_certs and "cofactors" in r and r.get("cert_bytes", 0) <= 300_000:
                    entry["cofactors"] = r["cofactors"]
                return True, [entry]
            if r["status"] == "NON_EMPTY_OVER_C":
                return False, [{
                    "charts": {f"{si}:{bi}": k for (si, bi), k in sorted(choices.items())},
                    "status": "NON_EMPTY_OVER_C",
                    "dim": r.get("dim"),
                    "sec": r["sec"],
                }]
            if depth >= max_depth or not spl:
                return False, [{
                    "charts": {f"{si}:{bi}": k for (si, bi), k in sorted(choices.items())},
                    "status": "TIMEOUT",
                    "sec": r["sec"],
                }]

        if not spl:
            return False, [{"charts": {}, "status": "TIMEOUT_NO_SPLIT", "sec": round(time.time() - t_all, 4)}]

        si, bi, dim, qt = spl[0]
        leaves: List[Dict] = []
        for k in range(dim):
            c2 = dict(choices)
            c2[(si, bi)] = k
            ok, sub = rec(c2, depth + 1)
            leaves.extend(sub)
            if not ok:
                return False, leaves
        return True, leaves

    ok, leaves = rec({}, 0)
    if ok:
        return {
            "mset": list(mset),
            "orbit_sizes": [fams[i].orbit_size for i in mset],
            "method": "projective_chart_tree",
            "status": "UNSAT",
            "verified_nullstellensatz": True,
            "num_charts": len(leaves),
            "charts": leaves,
            "sec": round(time.time() - t_all, 4),
            "cert_bytes": sum(c.get("cert_bytes", 0) for c in leaves),
        }
    return {
        "mset": list(mset),
        "orbit_sizes": [fams[i].orbit_size for i in mset],
        "method": "projective_chart_tree",
        "status": leaves[-1]["status"],
        "charts": leaves,
        "sec": round(time.time() - t_all, 4),
    }


if __name__ == "__main__":
    # Example run on cases of A4_x_C3, C4_x_S3, S3diag_x_S3 that timed out without charts.
    from r3_complex_certify import named_group_r3_all_k
    from r2_complex_classify import brent_orbit_reps_k, classify_complex_orbit_families, deduplicate_complex_families

    tests = [
        ("A4_x_C3", [(10, 22, 32), (10, 21, 32), (11, 20, 28, 35), (10, 19, 31, 35), (11, 22, 28, 32)]),
        ("C4_x_S3", [(6, 20, 28), (5, 20, 28), (6, 20, 24), (6, 16, 22)]),
        ("S3diag_x_S3", [(13, 24, 32, 34, 35), (13, 24, 29, 35, 35)]),
    ]
    for gname, msets in tests:
        G, mode = named_group_r3_all_k(gname)
        reps, _ = brent_orbit_reps_k(G)
        fams = deduplicate_complex_families(G, classify_complex_orbit_families(G, mode), reps)
        print(f"\n=== R4 LINEARIZED PILOT: {gname} (|G|={len(G)}, mode={mode}) ===", flush=True)
        for ms in msets:
            r = prove_mset_linearized_charts(fams, reps, mode, ms, direct_timeout_s=5, chart_timeout_s=15, max_depth=3, save_certs=False)
            print(f"  {ms} (sz={[fams[i].orbit_size for i in ms]}) -> {r['status']} in {r['sec']}s ({r['method']}, charts={r.get('num_charts', 1)})", flush=True)
