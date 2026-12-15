"""
Symmetry-collapsed H_4 x Z_2^swap BPCG + Exact Master-LP Column Generation solver for K_G(4).
Uses libh4_bpcg.dylib for:
  - exact C99 BFS orbit collapse
  - multithreaded NEON-friendly LMO with 4D hyperplane/cubic/random/warm seeds
  - Gram-cached BPCG warm-start
  - HiGHS Master-LP + dual-pricing column generation for exact zero-residual v_LP!
"""
import ctypes
import math
import os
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

LIB.lmo_search_batch.argtypes = [
    ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_uint64,
    ctypes.c_int, ctypes.POINTER(ctypes.c_int8), ctypes.c_int,
    ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int8), ctypes.POINTER(ctypes.c_int8),
]
LIB.lmo_search_batch.restype = ctypes.c_int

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
    max_D = m * m
    ow = np.empty(max_D, dtype=np.int64)
    oreps = np.empty(2 * max_D, dtype=np.int32)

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

    # Fast sanity check on 200 random entries
    rng = np.random.default_rng(42)
    for _ in range(200):
        i = int(rng.integers(0, m))
        j = int(rng.integers(0, m))
        dot = float(np.dot(pairs_f[i], pairs_f[j]))
        o = int(oid[i, j])
        val = (float(osg[i, j]) * p_vec[o] / math.sqrt(float(ow[o]))) if o >= 0 else 0.0
        assert abs(val - dot) < 1e-11, f"Orbit invariance mismatch at ({i},{j}): {val} vs {dot}"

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


def solve_master_lp(cols, p_vec):
    """
    Solve exact LP:
      max v   s.t.  cols @ q - v * p_vec = 0,  sum(q) <= 1,  q >= 0, v >= 0.
    Equivalently:
      min -v  s.t.  -v * p_vec + cols @ q = 0,  1^T q + q0 = 1,  q >= 0, q0 >= 0.
    Returns (v_lp, q, q0, dual_y, dual_lam) where dual_y is the dual of (-v*p + cols@q = 0)
    and dual_lam is the dual of (1^T q <= 1).
    Let's check sign convention of scipy.optimize.linprog(highs) marginals:
    For min c^T x s.t. A_eq x = b_eq, A_ub x <= b_ub, x >= 0:
      L(x, y, lam) = c^T x + y^T (b_eq - A_eq x) ... wait:
      Let's compute the dual directly by verifying y^T p_vec and max_k y^T c_k!
    """
    D, K = cols.shape
    # Variables: [v, q0, q_1, ..., q_K]
    c_obj = np.zeros(2 + K, dtype=np.float64)
    c_obj[0] = -1.0
    A_eq = np.zeros((D + 1, 2 + K), dtype=np.float64)
    A_eq[:D, 0] = -p_vec
    A_eq[:D, 2:] = cols
    A_eq[D, 1:] = 1.0
    b_eq = np.zeros(D + 1, dtype=np.float64)
    b_eq[D] = 1.0

    res = linprog(c_obj, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    if not res.success:
        return None
    v_lp = float(res.x[0])
    q0 = float(res.x[1])
    q = res.x[2:].copy()
    # Extract dual of equality constraints: res.eqlin.marginals
    # Check signs: in HiGHS for min -v s.t. A_eq x = b_eq, x >= 0, dual satisfies A_eq^T u <= c_obj, max b_eq^T u!
    # Since b_eq = [0,...,0, 1], b_eq^T u = u[D] = -v_lp!
    # Column 0: -p_vec^T u[:D] <= -1 => p_vec^T u[:D] >= 1 (equality when v > 0!).
    # Column 2+k: c_k^T u[:D] + u[D] <= 0 => c_k^T u[:D] <= -u[D] = v_lp!!
    # So y = u[:D] has y^T p_vec = 1 and y^T c_k <= v_lp for ALL k in the current pool!!
    # Wait: if we find a NEW strategy with y^T c_new > v_lp, adding it STRICTLY INCREASES v_lp!
    u = np.asarray(res.eqlin.marginals, dtype=np.float64)
    y = u[:D].copy()
    # Double-check sign orientation automatically
    yp = float(np.dot(y, p_vec))
    if yp < 0:
        y = -y
        yp = -yp
    if abs(yp) > 1e-12:
        y /= yp
    lam_pool = float(np.max(cols.T @ y)) if K > 0 else 0.0
    return v_lp, q, q0, y, lam_pool


def solve_polytope_kg4(name, seeds_zphi, gens2, bpcg_v0=0.67, bpcg_lmo=1500, cg_iters=80,
                       n_restarts=144, n_ils=3, n_threads=16, save_prefix=None):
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

    # Phase 1: Gram-cached C99 BPCG warm-start to build a rich basis of strategies
    max_act = max(D * 3 + 500, 1000)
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
        ctypes.c_double(bpcg_v0), bpcg_lmo, ctypes.c_double(1e-5),
        n_restarts, n_ils, n_threads, max_act, ctypes.c_uint64(123456789),
        out_w.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        out_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        out_b.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        out_x.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(out_dist), 1,
    )
    dist = out_dist.value
    nu2 = 1.0 / (1.0 + dist)
    print(f"  [Phase 1 BPCG done in {time.time()-t1:.1f}s] K_act={K_act}, dist={dist:.3e}, "
          f"v_bpcg={eta2*nu2*bpcg_v0:.8f}, K_G(4)<={1/(eta2*nu2*bpcg_v0):.8f}", flush=True)

    # Phase 2: Exact Master-LP + Dual Pricing Column Generation!
    pool_a = out_a[:K_act].copy()
    pool_b = out_b[:K_act].copy()
    # Project initial pool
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

    Y_mat = np.empty((m, m), dtype=np.float64)
    k_batch = 16
    lmo_vals = np.empty(k_batch, dtype=np.float64)
    lmo_a = np.empty((k_batch, m), dtype=np.int8)
    lmo_b = np.empty((k_batch, m), dtype=np.int8)
    new_cols = np.empty((k_batch, D), dtype=np.float64)

    best_v_lp = 0.0
    best_q = None
    best_q0 = 0.0
    best_pool_a = None
    best_pool_b = None
    best_y = None
    stall_cnt = 0

    for it in range(cg_iters):
        lp_out = solve_master_lp(cols, p_vec)
        if lp_out is None:
            print(f"  [CG it={it}] LP failed!", flush=True)
            break
        v_lp, q, q0, y, lam_pool = lp_out
        if v_lp > best_v_lp:
            best_v_lp = v_lp
            best_q = q.copy()
            best_q0 = q0
            best_pool_a = pool_a.copy()
            best_pool_b = pool_b.copy()
            best_y = y.copy()

        # Price with dual y (and also try stabilized mix with p_vec every few iters if stalled!)
        price_y = np.ascontiguousarray(y, dtype=np.float64)
        LIB.expand_dual_to_matrix(
            m, D,
            oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
            osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
            inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            price_y.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            Y_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        )
        # Try BOTH +Y and -Y? Note (a, -b) gives -Y! So maximizing a^T Y b over +-1 ALREADY equals max |a^T Y b|!
        restarts_it = n_restarts if stall_cnt < 2 else n_restarts * 3
        ils_it = n_ils if stall_cnt < 2 else n_ils + 4
        cnt = LIB.lmo_search_batch(
            m, Y_mat.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            pairs_f.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            restarts_it, ils_it, n_threads, ctypes.c_uint64(7777777 + 100003 * it),
            0, None, k_batch,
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
        # Keep strictly improving columns (y^T c_new > v_lp + 1e-10)
        # Note: if y^T c_new < -v_lp - 1e-10, flip b -> -b to negate c_new!
        add_a = []
        add_b = []
        add_c = []
        max_score = 0.0
        for r in range(cnt):
            sc = float(np.dot(y, new_cols[r]))
            ca = lmo_a[r].copy()
            cb = lmo_b[r].copy()
            cc = new_cols[r].copy()
            if sc < 0:
                sc = -sc
                cb = -cb
                cc = -cc
            if sc > max_score:
                max_score = sc
            if sc > v_lp + 1e-9:
                add_a.append(ca)
                add_b.append(cb)
                add_c.append(cc)

        kg4_cur = 1.0 / (eta2 * v_lp) if v_lp > 0 else 999.0
        inv_v = 1.0 / v_lp if v_lp > 0 else 999.0
        if it % 5 == 0 or len(add_a) == 0 or it == cg_iters - 1:
            print(f"  [CG it={it:3d}] pool={cols.shape[1]:5d} nnz={int(np.sum(q>1e-12)):4d} "
                  f"v_LP={v_lp:.10f} (1/v={inv_v:.8f}) max_dual={max_score:.10f} "
                  f"gap={max_score-v_lp:.2e} add={len(add_a):2d} => K_G(4)<={kg4_cur:.8f}", flush=True)

        if len(add_a) == 0:
            stall_cnt += 1
            if stall_cnt >= 3:
                print(f"  [CG CONVERGED] No improving column found after heavy search!", flush=True)
                break
        else:
            stall_cnt = 0
            pool_a = np.vstack([pool_a, np.array(add_a, dtype=np.int8)])
            pool_b = np.vstack([pool_b, np.array(add_b, dtype=np.int8)])
            cols = np.hstack([cols, np.array(add_c, dtype=np.float64).T])
            # Prune inactive columns if pool grows huge
            if cols.shape[1] > max(6 * D, 4000):
                # Keep active columns + last 1000 added
                keep = np.where(q > 1e-13)[0]
                tail = np.arange(max(0, cols.shape[1] - 1000), cols.shape[1])
                idx_keep = np.unique(np.concatenate([keep, tail]))
                pool_a = pool_a[idx_keep]
                pool_b = pool_b[idx_keep]
                cols = cols[:, idx_keep]

    # Final exact residual check
    keep = np.where(best_q > 1e-14)[0]
    q_act = best_q[keep]
    a_act = best_pool_a[keep]
    b_act = best_pool_b[keep]
    cols_act = np.empty((len(keep), D), dtype=np.float64)
    LIB.project_strategies_batch(
        len(keep), m, D,
        oid.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
        osg.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        inv_sw.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        a_act.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        b_act.ctypes.data_as(ctypes.POINTER(ctypes.c_int8)),
        cols_act.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        n_threads,
    )
    err = float(np.linalg.norm(cols_act.T @ q_act - best_v_lp * p_vec))
    nu2_lp = 1.0 / (1.0 + err)
    v_cert = eta2 * nu2_lp * best_v_lp
    kg4_cert = 1.0 / v_cert
    print(f"==> [{name} FINAL] ({time.time()-t0:.1f}s): m={m}, D={D}, nnz={len(keep)}, "
          f"v_LP={best_v_lp:.10f} (1/v_LP={1/best_v_lp:.8f}), err={err:.2e}", flush=True)
    print(f"    eta^2={eta2:.10f}, v_cert={v_cert:.10f}, K_G(4) <= {kg4_cert:.10f}", flush=True)

    if save_prefix is not None:
        # Save exact Z[phi] seeds as int64 array (n_seeds, 4, 2)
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
            w=q_act,
            w0=best_q0,
            a=a_act,
            b=b_act,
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

    # 1. Calibration: 600-cell (m=60, D=4) -> must match DVP26 exact 100*(16+15*sqrt(5))/3361 = 1.4740066086!
    exact_600 = 100.0 * (16.0 + 15.0 * math.sqrt(5.0)) / 3361.0
    print(f"DVP26 exact 600-cell ratio = {exact_600:.10f} (1/ratio = {1/exact_600:.10f})")
    solve_polytope_kg4("V120 (600-cell)", [w3], gens2, bpcg_v0=0.68, bpcg_lmo=200, cg_iters=30,
                       n_restarts=144, n_ils=3, save_prefix="cert_V120_m60")

    # 2. Calibration: 120-cell (m=300, D=17) -> DVP26 heuristic 1.49956* (1/ratio = 0.666862)
    solve_polytope_kg4("V600 (120-cell)", [w0], gens2, bpcg_v0=0.67, bpcg_lmo=400, cg_iters=40,
                       n_restarts=144, n_ils=3, save_prefix="cert_V600_m300")

    # 3. V120 + V600 + V720 (m=720, D=82, eta^2=0.962759) -> FIRST SHOT AT BEATING KRIVINE pi/2!
    solve_polytope_kg4("V120+V600+V720", [w3, w0, w2], gens2, bpcg_v0=0.668, bpcg_lmo=800, cg_iters=60,
                       n_restarts=144, n_ils=3, save_prefix="cert_H4_m720")
