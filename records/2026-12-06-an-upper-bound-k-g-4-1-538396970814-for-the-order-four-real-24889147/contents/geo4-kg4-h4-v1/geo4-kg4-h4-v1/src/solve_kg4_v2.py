"""
AMX-accelerated H_4 x Z_2^swap BPCG + Symmetric L1 Master-LP Stabilized Column Generation for K_G(4).
"""
import ctypes
import math
import os
import sys
import time
import numpy as np
from scipy.optimize import linprog
from h4_polytopes import (
    build_h4_generators_zphi, build_h4_polytope, compute_inradius_4d, zp_add
)

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = ctypes.CDLL(os.path.join(HERE, "libh4_bpcg.dylib"))

LIB.build_orbits_c99.argtypes = [
    ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int8),
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int8),
    ctypes.POINTER(ctypes.c_int64), ctypes.POINTER(ctypes.c_int32),
]
LIB.build_orbits_c99.restype = ctypes.c_int

LIB.lmo_search_blas.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    ctypes.c_int, ctypes.POINTER(ctypes.c_int8), ctypes.c_int,
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int8), ctypes.POINTER(ctypes.c_int8),
]
LIB.lmo_search_blas.restype = ctypes.c_int

LIB.project_strategies_batch.argtypes = [
    ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int8),
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int8), ctypes.POINTER(ctypes.c_int8),
    ctypes.POINTER(ctypes.c_double), ctypes.c_int,
]
LIB.project_strategies_batch.restype = None

LIB.expand_dual_to_matrix.argtypes = [
    ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int8),
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_double),
]
LIB.expand_dual_to_matrix.restype = None

LIB.run_c99_bpcg.argtypes = [
    ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int8),
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_double),
    ctypes.c_double, ctypes.c_int, ctypes.c_double,
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int8), ctypes.POINTER(ctypes.c_int8),
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.c_int,
]
LIB.run_c99_bpcg.restype = ctypes.c_int


def build_orbits_fast(poly):
    m = poly["m"]
    gp = np.ascontiguousarray(poly["gen_perm"], dtype=np.int32)
    gs = np.ascontiguousarray(poly["gen_sign"], dtype=np.int8)
    oid = np.empty((m, m), dtype=np.int32)
    osg = np.empty((m, m), dtype=np.int8)
    ow = np.empty(m * m, dtype=np.int64)
    oreps = np.empty(2 * m * m, dtype=np.int32)

    D = LIB.build_orbits_c99(
        m, 4,
        gp.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        gs.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        ow.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        oreps.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
    )
    ow = ow[:D].copy()
    oreps = oreps[:2 * D].reshape(D, 2).copy()
    pairs_f = np.ascontiguousarray(poly["pairs_f"], dtype=np.float64)
    p_vec = np.empty(D, dtype=np.float64)
    for o in range(D):
        i0, j0 = int(oreps[o, 0]), int(oreps[o, 1])
        p_vec[o] = float(np.dot(pairs_f[i0], pairs_f[j0])) * math.sqrt(float(ow[o]))

    return {
        "m": m,
        "D": D,
        "orbit_id": oid,
        "orbit_sign": osg,
        "orbit_weight": ow,
        "inv_sqrt_w": np.ascontiguousarray(1.0 / np.sqrt(ow.astype(np.float64)), dtype=np.float64),
        "orbit_reps": oreps,
        "p_vec": np.ascontiguousarray(p_vec, dtype=np.float64),
        "pairs_f": pairs_f,
    }


def solve_symmetric_l1_lp(cols, p_vec, phase1_M=1e4):
    """
    Symmetric Master LP (automatically includes both +c_k and -c_k via (a, +b) and (a, -b)!):
      min  sum_k (q_k^+ + q_k^-) + M * sum_d (s_d^+ + s_d^-)
      s.t. C (q^+ - q^-) + (s^+ - s^-) = p_vec,   q^+, q^-, s^+, s^- >= 0.
    If slack s == 0, then v_LP = 1 / sum(q^+ + q^-) is EXACT with ||C (v q) - v p|| ~ 1e-15!
    Dual y satisfies: max y^T p_vec s.t. |y^T c_k| <= 1, |y_d| <= M!
    Any column c_new with |y^T c_new| > 1 strictly improves the LP!
    """
    D, K = cols.shape
    # Variables: [q^+ (K), q^- (K), s^+ (D), s^- (D)]
    n_vars = 2 * K + 2 * D
    c_obj = np.empty(n_vars, dtype=np.float64)
    c_obj[:2 * K] = 1.0
    c_obj[2 * K:] = phase1_M

    A_eq = np.empty((D, n_vars), dtype=np.float64)
    A_eq[:, :K] = cols
    A_eq[:, K:2 * K] = -cols
    A_eq[:, 2 * K:2 * K + D] = np.eye(D)
    A_eq[:, 2 * K + D:] = -np.eye(D)

    res = linprog(c_obj, A_eq=A_eq, b_eq=p_vec, bounds=(0.0, None), method="highs")
    if not res.success:
        return None
    x = res.x
    qp = x[:K]
    qm = x[K:2 * K]
    sp = x[2 * K:2 * K + D]
    sm = x[2 * K + D:]
    slack = float(np.sum(sp) + np.sum(sm))
    l1_q = float(np.sum(qp) + np.sum(qm))
    v_lp = (1.0 / l1_q) if (slack < 1e-9 and l1_q > 0) else 0.0

    # Dual vector y = marginals of A_eq x = p_vec
    y = np.asarray(res.eqlin.marginals, dtype=np.float64).copy()
    # Verify dual sign: y^T p_vec should equal +res.fun!
    if float(np.dot(y, p_vec)) < 0:
        y = -y
    return v_lp, qp, qm, slack, y


def solve_polytope_kg4_v2(
    name, seeds_zphi, gens2,
    bpcg_v0=0.655, bpcg_lmo=250, cg_iters=120,
    B_lmo=256, n_ils_rounds=1, n_threads=16, save_prefix=None
):
    t0 = time.time()
    poly = build_h4_polytope(seeds_zphi, gens2)
    eta, eta2, nF, hole, uniq_d = compute_inradius_4d(poly["pairs_f"])
    iso = build_orbits_fast(poly)
    m, D = iso["m"], iso["D"]
    print(f"\n========================================================================", flush=True)
    print(f"[{name}] m={m} pairs (2m={2*m}), D={D} orbits, nF={nF}", flush=True)
    print(f"  eta={eta:.10f}, eta^2={eta2:.10f}, 1/eta^2={1/eta2:.6f} (setup {time.time()-t0:.2f}s)", flush=True)

    oid = iso["orbit_id"]
    osg = iso["orbit_sign"]
    inv_sw = iso["inv_sqrt_w"]
    p_vec = iso["p_vec"]
    pairs_f = iso["pairs_f"]

    # Phase 1: Fast AMX BPCG warm-start at a feasible v0
    max_act = max(D * 3 + 500, 1500)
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
        ctypes.c_double(bpcg_v0), bpcg_lmo, ctypes.c_double(2e-4),
        B_lmo, n_ils_rounds, n_threads, max_act, ctypes.c_uint64(123456789),
        out_w.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        out_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        out_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        out_x.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(out_dist), 1,
    )
    dist = out_dist.value
    nu2 = 1.0 / (1.0 + dist)
    print(f"  [Phase 1 AMX-BPCG done in {time.time()-t1:.1f}s] K_act={K_act}, dist={dist:.3e}, "
          f"v_bpcg={eta2*nu2*bpcg_v0:.8f}, K_G(4)<={1/(eta2*nu2*bpcg_v0):.8f}", flush=True)

    # Seed pool from BPCG active set + 256 random 4D hyperplane cuts!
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
    cols = cols_buf.T.copy()  # (D, K)

    # Phase 2: Symmetric L1 Master-LP + Stabilized AMX Dual Pricing!
    Y_mat = np.empty((m, m), dtype=np.float64)
    k_batch = 32
    lmo_vals = np.empty(k_batch, dtype=np.float64)
    lmo_a = np.empty((k_batch, m), dtype=np.int8)
    lmo_b = np.empty((k_batch, m), dtype=np.int8)
    new_cols = np.empty((k_batch, D), dtype=np.float64)

    best_v_lp = 0.0
    best_a = None
    best_b = None
    best_w = None
    best_y = None
    y_smooth = None
    stall_cnt = 0

    for it in range(cg_iters):
        t_it = time.time()
        lp_out = solve_symmetric_l1_lp(cols, p_vec)
        if lp_out is None:
            print(f"  [CG it={it}] LP failed!", flush=True)
            break
        v_lp, qp, qm, slack, y = lp_out
        q_abs = qp + qm
        act_idx = np.where(q_abs > 1e-13)[0]

        if v_lp > best_v_lp:
            best_v_lp = v_lp
            # Build exact positive-weight strategy list (flipping b where qm > 0!)
            w_list = []
            a_list = []
            b_list = []
            for k in act_idx:
                if qp[k] > 1e-14:
                    w_list.append(qp[k] * v_lp)
                    a_list.append(pool_a[k])
                    b_list.append(pool_b[k])
                if qm[k] > 1e-14:
                    w_list.append(qm[k] * v_lp)
                    a_list.append(pool_a[k])
                    b_list.append(-pool_b[k])
            best_w = np.array(w_list, dtype=np.float64)
            best_a = np.array(a_list, dtype=np.int8)
            best_b = np.array(b_list, dtype=np.int8)
            best_y = y.copy()

        # Stabilized dual pricing: alternate / combine exact y and Wentges-smoothed y_smooth!
        if y_smooth is None:
            y_smooth = y.copy()
        else:
            y_smooth = 0.65 * y + 0.35 * y_smooth

        price_dirs = [y]
        if it >= 1 and stall_cnt == 0:
            price_dirs.append(y_smooth)

        # Warm-start seeds from current active basis (up to 64)
        n_ws = min(64, len(act_idx))
        seed_a = np.ascontiguousarray(pool_a[act_idx[:n_ws]], dtype=np.int8) if n_ws > 0 else None

        add_a = []
        add_b = []
        add_c = []
        max_dual_score = 0.0

        B_cur = B_lmo if stall_cnt == 0 else min(B_lmo * 2, 1024)
        ils_cur = n_ils_rounds if stall_cnt == 0 else n_ils_rounds + 2

        for d_idx, y_dir in enumerate(price_dirs):
            yd = np.ascontiguousarray(y_dir, dtype=np.float64)
            LIB.expand_dual_to_matrix(
                m, D,
                oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
                inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                yd.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                Y_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            )
            cnt = LIB.lmo_search_blas(
                m, Y_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                pairs_f.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                B_cur, ils_cur, ctypes.c_uint64(900001 + 100003 * it + 7919 * d_idx),
                n_ws if d_idx == 0 else 0,
                seed_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)) if (d_idx == 0 and n_ws > 0) else None,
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
            for r in range(cnt):
                sc = abs(float(np.dot(y, new_cols[r])))
                if sc > max_dual_score:
                    max_dual_score = sc
                if sc > 1.0 + 1e-7:
                    add_a.append(lmo_a[r].copy())
                    add_b.append(lmo_b[r].copy())
                    add_c.append(new_cols[r].copy())

        kg4_cur = (1.0 / (eta2 * v_lp)) if v_lp > 0 else 999.0
        inv_v = (1.0 / v_lp) if v_lp > 0 else 999.0
        if it % 5 == 0 or len(add_a) == 0 or it == cg_iters - 1 or (it < 10):
            print(f"  [CG it={it:3d} {time.time()-t_it:.2f}s] pool={cols.shape[1]:5d} nnz={len(act_idx):4d} "
                  f"slack={slack:.1e} v_LP={v_lp:.9f} (1/v={inv_v:.7f}) max|y.c|={max_dual_score:.6f} "
                  f"add={len(add_a):2d} => K_G(4)<={kg4_cur:.8f}", flush=True)

        if len(add_a) == 0:
            stall_cnt += 1
            if stall_cnt >= 3:
                print(f"  [CG CONVERGED] No improving column found after heavy AMX search!", flush=True)
                break
        else:
            stall_cnt = 0
            pool_a = np.vstack([pool_a, np.array(add_a, dtype=np.int8)])
            pool_b = np.vstack([pool_b, np.array(add_b, dtype=np.int8)])
            cols = np.hstack([cols, np.array(add_c, dtype=np.float64).T])
            # Prune old inactive columns to keep LP blazing fast
            max_pool = max(8 * D, 5000)
            if cols.shape[1] > max_pool:
                tail = np.arange(max(0, cols.shape[1] - 2000), cols.shape[1])
                idx_keep = np.unique(np.concatenate([act_idx, tail]))
                pool_a = pool_a[idx_keep]
                pool_b = pool_b[idx_keep]
                cols = cols[:, idx_keep]

    # Final exact residual check
    if best_w is None:
        print(f"==> [{name}] FAILED to find feasible LP solution!", flush=True)
        return 0.0, 999.0, 0.0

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
    print(f"==> [{name} FINAL] ({time.time()-t0:.1f}s): m={m}, D={D}, nnz={len(best_w)}, "
          f"v_LP={best_v_lp:.10f} (1/v_LP={1/best_v_lp:.8f}), err={err:.2e}", flush=True)
    print(f"    eta={eta:.10f}, eta^2={eta2:.10f}, v_cert={v_cert:.10f}, K_G(4) <= {kg4_cert:.10f} "
          f"(Krivine pi/2 = {math.pi/2:.10f})", flush=True)

    if save_prefix is not None:
        seeds_arr = np.array(seeds_zphi, dtype=np.int64)
        fpath = os.path.join(HERE, "..", "certs", f"{save_prefix}.npz")
        np.savez_compressed(
            fpath,
            name=name,
            seeds_zphi=seeds_arr,
            pairs_f=pairs_f,
            eta=eta,
            eta2=eta2,
            v0=best_v_lp,
            err=err,
            nu2=nu2_lp,
            v_cert=v_cert,
            kg4_cert=kg4_cert,
            w=best_w,
            w0=0.0,
            a=best_a,
            b=best_b,
            dual_y=best_y,
        )
        print(f"    Saved certificate to {fpath}", flush=True)

    return v_cert, kg4_cert, best_v_lp


if __name__ == "__main__":
    roots2, gens2, rays = build_h4_generators_zphi()
    w0, w1, w2, w3 = rays

    def comb(c0, c1, c2, c3):
        out = [(0, 0)] * 4
        for c, r in zip((c0, c1, c2, c3), rays):
            if c != 0:
                for d in range(4):
                    out[d] = zp_add(out[d], (c * r[d][0], c * r[d][1]))
        return tuple(out)

    which = sys.argv[1] if len(sys.argv) > 1 else "all"

    if which in ("all", "m720"):
        solve_polytope_kg4_v2(
            "H4_m720 (w3+w0+w2)", [w3, w0, w2], gens2,
            bpcg_v0=0.655, bpcg_lmo=200, cg_iters=100, B_lmo=256, n_ils_rounds=1,
            save_prefix="cert_H4_m720"
        )

    if which in ("all", "m1920"):
        solve_polytope_kg4_v2(
            "H4_m1920 (w3+w0+w2+(w0+2w3))", [w3, w0, w2, comb(1, 0, 0, 2)], gens2,
            bpcg_v0=0.650, bpcg_lmo=400, cg_iters=140, B_lmo=256, n_ils_rounds=1,
            save_prefix="cert_H4_m1920"
        )

    if which in ("all", "m2520"):
        solve_polytope_kg4_v2(
            "H4_m2520 (w3+w0+w2+w1+(w0+3w3))", [w3, w0, w2, w1, comb(1, 0, 0, 3)], gens2,
            bpcg_v0=0.648, bpcg_lmo=500, cg_iters=180, B_lmo=256, n_ils_rounds=1,
            save_prefix="cert_H4_m2520"
        )
