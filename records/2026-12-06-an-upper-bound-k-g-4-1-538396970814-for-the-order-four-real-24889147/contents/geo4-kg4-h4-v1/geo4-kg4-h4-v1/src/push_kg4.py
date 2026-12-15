"""
Push K_G(4) upper bound far below Krivine's 47-year pi/2 = 1.5707963268 record!
Strategy (matching D-105's winning formula, accelerated 50x by Apple AMX cblas_sgemm):
  1. Run AMX-BPCG directly at a strong feasible visibility v0 (e.g., 0.658, 0.660, 0.662)
     until dist < target_dist (so active set spans the full D-dim orbit space cleanly).
  2. Solve ONE exact HiGHS symmetric L1 Master LP on the BPCG active set (crushing dist -> ~1e-14!)
     plus a short 15-iter stabilized CG polish to squeeze out extra digits at zero residual!
  3. Save full certificate (exact Z[phi] seeds + rationalizable LP weights + +-1 strategies).
"""
import ctypes
import math
import os
import sys
import time
import numpy as np
from h4_polytopes import (
    build_h4_generators_zphi, build_h4_polytope, compute_inradius_4d, zp_add, zp_mul
)
from solve_kg4_v2 import LIB, build_orbits_fast, solve_symmetric_l1_lp

HERE = os.path.dirname(os.path.abspath(__file__))

def push_case(name, seeds_zphi, gens2, v0, max_lmo=1200, target_dist=3e-4,
              B_lmo=256, n_ils=1, cg_polish=15, n_threads=16, save_prefix=None):
    t0 = time.time()
    poly = build_h4_polytope(seeds_zphi, gens2)
    eta, eta2, nF, hole, uniq_d = compute_inradius_4d(poly["pairs_f"])
    iso = build_orbits_fast(poly)
    m, D = iso["m"], iso["D"]
    print(f"\n========================================================================", flush=True)
    print(f"[PUSH {name}] m={m}, D={D}, eta={eta:.10f}, eta^2={eta2:.10f}, v0={v0}", flush=True)
    print(f"  Target bound if v0 exact: K_G(4) <= {1.0/(eta2*v0):.8f} (Krivine pi/2 = {math.pi/2:.8f})", flush=True)

    oid = iso["orbit_id"]
    osg = iso["orbit_sign"]
    inv_sw = iso["inv_sqrt_w"]
    p_vec = iso["p_vec"]
    pairs_f = iso["pairs_f"]

    max_act = max(D * 3 + 800, 2000)
    out_w = np.empty(max_act, dtype=np.float64)
    out_a = np.empty((max_act, m), dtype=np.int8)
    out_b = np.empty((max_act, m), dtype=np.int8)
    out_x = np.empty(D, dtype=np.float64)
    out_dist = ctypes.c_double(0.0)

    t1 = time.time()
    K_act = LIB.run_c99_bpcg(
        m, D,
        oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        p_vec.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        pairs_f.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.c_double(v0), max_lmo, ctypes.c_double(target_dist),
        B_lmo, n_ils, n_threads, max_act, ctypes.c_uint64(314159265),
        out_w.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        out_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        out_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        out_x.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(out_dist), 1,
    )
    dist = out_dist.value
    nu2 = 1.0 / (1.0 + dist)
    v_bpcg = eta2 * nu2 * v0
    kg4_bpcg = 1.0 / v_bpcg
    print(f"  [BPCG done in {time.time()-t1:.1f}s] K_act={K_act}, dist={dist:.4e}, nu2={nu2:.8f}", flush=True)
    print(f"    => BPCG certified K_G(4) <= {kg4_bpcg:.10f}", flush=True)

    # Save raw BPCG witness immediately in case it's already a strong record!
    if save_prefix is not None and kg4_bpcg < math.pi / 2:
        seeds_arr = np.array(seeds_zphi, dtype=np.int64)
        fpath_b = os.path.join(HERE, "..", "certs", f"{save_prefix}_bpcg.npz")
        np.savez_compressed(
            fpath_b, name=name, seeds_zphi=seeds_arr, pairs_f=pairs_f,
            eta=eta, eta2=eta2, v0=v0, err=dist, nu2=nu2, v_cert=v_bpcg, kg4_cert=kg4_bpcg,
            w=out_w[:K_act].copy(), w0=0.0, a=out_a[:K_act].copy(), b=out_b[:K_act].copy(),
        )
        print(f"    Saved BPCG witness to {fpath_b}", flush=True)

    # Phase 2: Exact Symmetric L1 LP polish + short CG polish!
    pool_a = out_a[:K_act].copy()
    pool_b = out_b[:K_act].copy()
    cols_buf = np.empty((K_act, D), dtype=np.float64)
    LIB.project_strategies_batch(
        K_act, m, D,
        oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        pool_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        pool_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        cols_buf.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        n_threads,
    )
    cols = cols_buf.T.copy()
    Y_mat = np.empty((m, m), dtype=np.float64)
    k_batch = 32
    lmo_vals = np.empty(k_batch, dtype=np.float64)
    lmo_a = np.empty((k_batch, m), dtype=np.int8)
    lmo_b = np.empty((k_batch, m), dtype=np.int8)
    new_cols = np.empty((k_batch, D), dtype=np.float64)

    best_v_lp = 0.0
    best_w = best_a = best_b = best_y = None
    for it in range(cg_polish + 1):
        lp_out = solve_symmetric_l1_lp(cols, p_vec)
        if lp_out is None:
            break
        v_lp, qp, qm, slack, y = lp_out
        q_abs = qp + qm
        act_idx = np.where(q_abs > 1e-13)[0]
        if v_lp > best_v_lp:
            best_v_lp = v_lp
            w_list, a_list, b_list = [], [], []
            for k in act_idx:
                if qp[k] > 1e-14:
                    w_list.append(qp[k] * v_lp); a_list.append(pool_a[k]); b_list.append(pool_b[k])
                if qm[k] > 1e-14:
                    w_list.append(qm[k] * v_lp); a_list.append(pool_a[k]); b_list.append(-pool_b[k])
            best_w = np.array(w_list, dtype=np.float64)
            best_a = np.array(a_list, dtype=np.int8)
            best_b = np.array(b_list, dtype=np.int8)
            best_y = y.copy()
        kg4_cur = (1.0 / (eta2 * v_lp)) if v_lp > 0 else 999.0
        print(f"  [LP-polish it={it:2d}] pool={cols.shape[1]:4d} nnz={len(act_idx):4d} slack={slack:.2e} "
              f"v_LP={v_lp:.10f} (1/v={1/v_lp if v_lp>0 else 999:.8f}) => K_G(4)<={kg4_cur:.10f}", flush=True)
        if it == cg_polish:
            break
        yd = np.ascontiguousarray(y, dtype=np.float64)
        LIB.expand_dual_to_matrix(
            m, D,
            oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            yd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Y_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        n_ws = min(64, len(act_idx))
        seed_a = np.ascontiguousarray(pool_a[act_idx[:n_ws]], dtype=np.int8) if n_ws > 0 else None
        cnt = LIB.lmo_search_blas(
            m, Y_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            pairs_f.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            B_lmo, n_ils, ctypes.c_uint64(55555 + 99991 * it),
            n_ws, seed_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)) if n_ws > 0 else None,
            k_batch,
            lmo_vals.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            lmo_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            lmo_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        )
        LIB.project_strategies_batch(
            cnt, m, D,
            oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            lmo_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            lmo_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            new_cols.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            n_threads,
        )
        add_a, add_b, add_c = [], [], []
        for r in range(cnt):
            if abs(float(np.dot(y, new_cols[r]))) > 1.0 + 1e-7:
                add_a.append(lmo_a[r].copy()); add_b.append(lmo_b[r].copy()); add_c.append(new_cols[r].copy())
        if not add_a:
            break
        pool_a = np.vstack([pool_a, np.array(add_a, dtype=np.int8)])
        pool_b = np.vstack([pool_b, np.array(add_b, dtype=np.int8)])
        cols = np.hstack([cols, np.array(add_c, dtype=np.float64).T])

    if best_w is not None:
        best_w = best_w / np.sum(best_w)
        cols_act = np.empty((len(best_w), D), dtype=np.float64)
        LIB.project_strategies_batch(
            len(best_w), m, D,
            oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            best_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            best_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            cols_act.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            n_threads,
        )
        err = float(np.linalg.norm(cols_act.T @ best_w - best_v_lp * p_vec))
        nu2_lp = 1.0 / (1.0 + err)
        v_cert = eta2 * nu2_lp * best_v_lp
        kg4_cert = 1.0 / v_cert
        print(f"==> [PUSH {name} LP FINAL] ({time.time()-t0:.1f}s): nnz={len(best_w)}, "
              f"v_LP={best_v_lp:.10f}, err={err:.2e}, K_G(4) <= {kg4_cert:.10f} "
              f"(margin vs pi/2: {math.pi/2 - kg4_cert:+.10f})", flush=True)
        if save_prefix is not None:
            seeds_arr = np.array(seeds_zphi, dtype=np.int64)
            fpath = os.path.join(HERE, "..", "certs", f"{save_prefix}_LP.npz")
            np.savez_compressed(
                fpath, name=name, seeds_zphi=seeds_arr, pairs_f=pairs_f,
                eta=eta, eta2=eta2, v0=best_v_lp, err=err, nu2=nu2_lp,
                v_cert=v_cert, kg4_cert=kg4_cert,
                w=best_w, w0=0.0, a=best_a, b=best_b, dual_y=best_y,
            )
            print(f"    Saved LP certificate to {fpath}", flush=True)
        return v_cert, kg4_cert
    return v_bpcg, kg4_bpcg


if __name__ == "__main__":
    roots2, gens2, rays = build_h4_generators_zphi()
    w0, w1, w2, w3 = rays

    def comb(c0, c1, c2, c3):
        out = [(0, 0)] * 4
        for c, r in zip((c0, c1, c2, c3), rays):
            if c != 0:
                for d in range(4):
                    if isinstance(c, tuple):
                        out[d] = zp_add(out[d], zp_mul(c, r[d]))
                    else:
                        out[d] = zp_add(out[d], (c * r[d][0], c * r[d][1]))
        return tuple(out)

    mode = sys.argv[1] if len(sys.argv) > 1 else "m1920"
    v0 = float(sys.argv[2]) if len(sys.argv) > 2 else 0.658

    if mode == "m1920":
        push_case(
            f"H4_m1920_v{v0}", [w3, w0, w2, comb(1, 0, 0, 2)], gens2,
            v0=v0, max_lmo=1000, target_dist=2e-4, B_lmo=256, n_ils=1, cg_polish=15,
            save_prefix=f"cert_H4_m1920_v{v0:.4f}"
        )
    elif mode == "m2520":
        push_case(
            f"H4_m2520_v{v0}", [w3, w0, w2, w1, comb(1, 0, 0, 3)], gens2,
            v0=v0, max_lmo=1400, target_dist=3e-4, B_lmo=256, n_ils=1, cg_polish=15,
            save_prefix=f"cert_H4_m2520_v{v0:.4f}"
        )
    elif mode == "m3240":
        push_case(
            f"H4_m3240_v{v0}", [w3, w0, w2, w1, comb(1, 0, 0, 2), comb(0, 0, 1, 3)], gens2,
            v0=v0, max_lmo=1800, target_dist=5e-4, B_lmo=256, n_ils=1, cg_polish=10,
            save_prefix=f"cert_H4_m3240_v{v0:.4f}"
        )
