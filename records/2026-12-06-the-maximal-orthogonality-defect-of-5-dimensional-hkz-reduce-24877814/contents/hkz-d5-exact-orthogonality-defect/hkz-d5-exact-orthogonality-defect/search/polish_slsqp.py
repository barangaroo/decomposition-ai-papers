#!/usr/bin/env python3
"""
Cutting-plane active-set SLSQP polisher for HKZ orthogonality defect maximization.
Calls compiled C++20 libhkz.dylib for exact Fincke-Pohst / Schnorr-Euchner projected-SVP.
"""

import ctypes
import math
import os
import pathlib
import numpy as np
from scipy.optimize import minimize

HERE = pathlib.Path(__file__).resolve().parent
LIB_PATH = HERE / "libhkz.dylib"

_lib = None

def get_lib():
    global _lib
    if _lib is None:
        _lib = ctypes.CDLL(str(LIB_PATH))
        _lib.hkz_eval.argtypes = [
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double),
            ctypes.POINTER(ctypes.c_double),
        ]
        _lib.hkz_enum_short.argtypes = [
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_double),
            ctypes.c_int,
            ctypes.c_double,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_double),
        ]
        _lib.hkz_enum_short.restype = ctypes.c_int
        _lib.hkz_canon_signs.argtypes = [
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_double),
        ]
        _lib.hkz_theta_fp.argtypes = [
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_double),
            ctypes.c_double,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.POINTER(ctypes.c_int),
        ]
        _lib.hkz_theta_fp.restype = ctypes.c_int
    return _lib


def num_vars(dim):
    return (dim - 1) + (dim * (dim - 1)) // 2


def mu_index(dim, i, j):
    """Index in flat parameter vector p of mu[i, j] (0 <= j < i < dim)."""
    return (dim - 1) + (i * (i - 1)) // 2 + j


def unpack(dim, p):
    r = np.empty(dim, dtype=np.float64)
    r[0] = 1.0
    r[1:] = p[:dim - 1]
    mu = np.zeros((dim, dim), dtype=np.float64)
    idx = dim - 1
    for i in range(1, dim):
        for j in range(i):
            mu[i, j] = p[idx]
            idx += 1
    return r, mu


def pack(dim, r, mu):
    p = np.empty(num_vars(dim), dtype=np.float64)
    p[:dim - 1] = r[1:]
    idx = dim - 1
    for i in range(1, dim):
        for j in range(i):
            p[idx] = mu[i, j]
            idx += 1
    return p


def eval_exact(dim, p):
    lib = get_lib()
    arr = np.ascontiguousarray(p, dtype=np.float64)
    defect = ctypes.c_double()
    min_ratio = ctypes.c_double()
    max_viol = ctypes.c_double()
    sum_viol = ctypes.c_double()
    lvl = (ctypes.c_double * (dim - 1))()
    lib.hkz_eval(
        dim,
        arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(defect),
        ctypes.byref(min_ratio),
        ctypes.byref(max_viol),
        ctypes.byref(sum_viol),
        lvl,
    )
    return {
        "defect": defect.value,
        "min_ratio": min_ratio.value,
        "max_viol": max_viol.value,
        "sum_viol": sum_viol.value,
        "level_ratios": [lvl[k] for k in range(dim - 1)],
    }


def enum_short(dim, p, k, max_ratio, max_out=20000):
    lib = get_lib()
    arr = np.ascontiguousarray(p, dtype=np.float64)
    out_v = np.empty(max_out * dim, dtype=np.int32)
    out_r = np.empty(max_out, dtype=np.float64)
    cnt = lib.hkz_enum_short(
        dim,
        arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        k,
        float(max_ratio),
        max_out,
        out_v.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        out_r.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    vecs = out_v[:cnt * dim].reshape(cnt, dim)
    ratios = out_r[:cnt]
    return [(tuple(int(v) for v in vecs[i]), float(ratios[i])) for i in range(cnt)]


def canon_signs(dim, p):
    lib = get_lib()
    arr = np.ascontiguousarray(np.array(p, dtype=np.float64, copy=True))
    lib.hkz_canon_signs(dim, arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)))
    return arr


def theta_fingerprint(dim, p, max_norm_sq=3.2):
    lib = get_lib()
    arr = np.ascontiguousarray(p, dtype=np.float64)
    max_shells = 256
    keys = np.empty(max_shells, dtype=np.int64)
    counts = np.empty(max_shells, dtype=np.int32)
    cnt = lib.hkz_theta_fp(
        dim,
        arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        float(max_norm_sq),
        max_shells,
        keys.ctypes.data_as(ctypes.POINTER(ctypes.c_int64)),
        counts.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
    )
    return [(int(keys[i]), int(counts[i])) for i in range(cnt)]


def neg_log_defect_and_grad(dim, p):
    r, mu = unpack(dim, p)
    nv = len(p)
    grad = np.zeros(nv, dtype=np.float64)
    N = np.empty(dim, dtype=np.float64)
    N[0] = 1.0
    val = 0.0
    for i in range(1, dim):
        s = r[i]
        for j in range(i):
            s += mu[i, j] * mu[i, j] * r[j]
        N[i] = s
        val += math.log(s) - math.log(r[i])

    # d(-log Delta)/d(r_m) for m = 1..dim-1
    for m in range(1, dim):
        g = (1.0 / N[m] - 1.0 / r[m])
        for i in range(m + 1, dim):
            g += (mu[i, m] * mu[i, m]) / N[i]
        grad[m - 1] = -g

    # d(-log Delta)/d(mu_{i,j})
    idx = dim - 1
    for i in range(1, dim):
        invN = 2.0 / N[i]
        for j in range(i):
            grad[idx] = -(invN * mu[i, j] * r[j])
            idx += 1

    return -val, grad


def constraints_val_and_jac(dim, p, active_list):
    """
    active_list: list of (k, x_tuple) where x_tuple has length dim (entries < k are 0).
    Returns (vals, jac) for g_{k,x}(p) = Q_k(x) / r[k] - 1 >= 0.
    """
    r, mu = unpack(dim, p)
    nv = len(p)
    m_con = len(active_list)
    vals = np.empty(m_con, dtype=np.float64)
    jac = np.zeros((m_con, nv), dtype=np.float64)

    for row, (k, x) in enumerate(active_list):
        c = np.zeros(dim, dtype=np.float64)
        q = 0.0
        for m in range(k, dim):
            cm = float(x[m])
            for i in range(m + 1, dim):
                if x[i] != 0:
                    cm += x[i] * mu[i, m]
            c[m] = cm
            q += r[m] * cm * cm
        inv_rk = 1.0 / r[k]
        ratio = q * inv_rk
        vals[row] = ratio - 1.0

        # d/dr_m
        if k >= 1:
            jac[row, k - 1] = (c[k] * c[k] - ratio) * inv_rk
        for m in range(k + 1, dim):
            jac[row, m - 1] = (c[m] * c[m]) * inv_rk

        # d/dmu_{i,j} for k <= j < i
        for i in range(k + 1, dim):
            xi = x[i]
            if xi == 0:
                continue
            base = (dim - 1) + (i * (i - 1)) // 2
            for j in range(k, i):
                jac[row, base + j] = (2.0 * r[j] * c[j] * xi) * inv_rk

    return vals, jac


def polish_slsqp(
    dim,
    p_init,
    bounds=None,
    fixed_indices=None,
    max_rounds=25,
    init_margin=0.08,
    feas_tol=1e-13,
    verbose=False,
):
    """
    Exact cutting-plane active-set SLSQP polisher.
    fixed_indices: optional dict {var_idx: fixed_value} to lock specific variables (e.g. mu corners).
    Returns dict with polished p, defect, min_ratio, tight_vectors, active_mu_faces, converged.
    """
    nv = num_vars(dim)
    p = np.array(p_init, dtype=np.float64, copy=True)

    # Default generous bounds (strictly wider than any feasible HKZ basis)
    if bounds is None:
        bounds = []
        r_lows = [0.65, 0.55, 0.42, 0.30, 0.20, 0.15, 0.10]
        for i in range(dim - 1):
            bounds.append((r_lows[i], 5.0))
        for _ in range(nv - (dim - 1)):
            bounds.append((-0.5, 0.5))
    else:
        bounds = list(bounds)

    if fixed_indices:
        for idx, val in fixed_indices.items():
            bounds[idx] = (val, val)
            p[idx] = val

    # Clamp initial p into bounds
    for idx, (lo, hi) in enumerate(bounds):
        p[idx] = min(max(p[idx], lo), hi)

    working_set = {}  # (k, x_tuple) -> True

    def add_nearby_vectors(pt, margin):
        added = 0
        for k in range(dim - 1):
            ev = eval_exact(dim, pt)
            # Ensure we capture all violated vectors AND all vectors within 1+margin
            thresh = max(1.0 + margin, ev["level_ratios"][k] + 0.02)
            sv = enum_short(dim, pt, k, thresh, max_out=5000)
            for x_tup, rat in sv:
                key = (k, x_tup)
                if key not in working_set:
                    working_set[key] = True
                    added += 1
        return added

    add_nearby_vectors(p, init_margin)

    best_feasible_p = None
    best_feasible_defect = -1.0

    # Check if starting point is already feasible
    ev0 = eval_exact(dim, p)
    if ev0["min_ratio"] >= 1.0 - feas_tol:
        best_feasible_p = p.copy()
        best_feasible_defect = ev0["defect"]

    for rnd in range(max_rounds):
        active_list = list(working_set.keys())

        # Prune working set if it grows huge (> 250 constraints): keep all with ratio < 1.25
        if len(active_list) > 250:
            vals_now, _ = constraints_val_and_jac(dim, p, active_list)
            keep = [active_list[i] for i in range(len(active_list)) if vals_now[i] < 0.25]
            if len(keep) >= 20:
                working_set = {k: True for k in keep}
                active_list = keep

        # Single vectorized constraint object for SLSQP, filtering out constraints
        # that are constant (zero gradient) on the free variables!
        free_mask = np.array([lo < hi - 1e-15 for lo, hi in bounds], dtype=bool)
        _, j_check = constraints_val_and_jac(dim, p, active_list)
        if active_list:
            row_norms = np.linalg.norm(j_check[:, free_mask], axis=1)
            active_list = [active_list[i] for i in range(len(active_list)) if row_norms[i] > 1e-12]
        if not active_list:
            break

        def con_fun(x):
            v, _ = constraints_val_and_jac(dim, x, active_list)
            return v

        def con_jac(x):
            _, j = constraints_val_and_jac(dim, x, active_list)
            return j

        res = minimize(
            lambda x: neg_log_defect_and_grad(dim, x),
            p,
            method="SLSQP",
            jac=True,
            bounds=bounds,
            constraints=[{"type": "ineq", "fun": con_fun, "jac": con_jac}],
            options={"ftol": 1e-15, "maxiter": 400, "disp": False},
        )
        p_new = np.array(res.x, dtype=np.float64)
        for idx, (lo, hi) in enumerate(bounds):
            p_new[idx] = min(max(p_new[idx], lo), hi)

        ev = eval_exact(dim, p_new)
        if verbose:
            print(
                f"  round {rnd}: ncon={len(active_list)} Delta={ev['defect']:.14f} "
                f"min_ratio={ev['min_ratio']:.14f} status={res.status} ({res.message})"
            )

        if ev["min_ratio"] >= 1.0 - feas_tol and ev["defect"] > best_feasible_defect:
            best_feasible_defect = ev["defect"]
            best_feasible_p = p_new.copy()

        # Check for any violated or newly tight vectors outside working_set
        added = 0
        for k in range(dim - 1):
            sv = enum_short(dim, p_new, k, 1.03, max_out=5000)
            for x_tup, rat in sv:
                key = (k, x_tup)
                if key not in working_set:
                    working_set[key] = True
                    added += 1

        step_norm = float(np.linalg.norm(p_new - p))
        p = p_new

        if added == 0 and ev["min_ratio"] >= 1.0 - feas_tol and step_norm < 1e-12:
            break

        # If SLSQP failed with singular/rank-deficient active constraints (e.g. status 4/8),
        # trim inactive constraints (> 0.02) and re-solve from slightly jittered point if stuck
        if not res.success and added == 0 and ev["min_ratio"] < 1.0 - 1e-11:
            vals_now, _ = constraints_val_and_jac(dim, p, active_list)
            keep = [active_list[i] for i in range(len(active_list)) if vals_now[i] < 0.05]
            if keep:
                working_set = {k: True for k in keep}

    # Final selection: prefer best feasible point found
    p_final = best_feasible_p if best_feasible_p is not None else p
    # Re-try one ultra-tight SLSQP polish using ONLY tight/near-tight constraints (< 0.03)
    # to eliminate rank-deficiency noise and snap to 1e-15!
    near_list = []
    for k in range(dim - 1):
        for x_tup, rat in enum_short(dim, p_final, k, 1.05, max_out=2000):
            near_list.append((k, x_tup))
    if near_list:
        free_mask = np.array([lo < hi - 1e-15 for lo, hi in bounds], dtype=bool)
        _, j_check2 = constraints_val_and_jac(dim, p_final, near_list)
        row_norms2 = np.linalg.norm(j_check2[:, free_mask], axis=1)
        near_list = [near_list[i] for i in range(len(near_list)) if row_norms2[i] > 1e-12]
    if near_list:
        def con_fun2(x):
            return constraints_val_and_jac(dim, x, near_list)[0]
        def con_jac2(x):
            return constraints_val_and_jac(dim, x, near_list)[1]
        res2 = minimize(
            lambda x: neg_log_defect_and_grad(dim, x),
            p_final,
            method="SLSQP",
            jac=True,
            bounds=bounds,
            constraints=[{"type": "ineq", "fun": con_fun2, "jac": con_jac2}],
            options={"ftol": 1e-15, "maxiter": 400, "disp": False},
        )
        p2 = np.array(res2.x, dtype=np.float64)
        for idx, (lo, hi) in enumerate(bounds):
            p2[idx] = min(max(p2[idx], lo), hi)
        ev2 = eval_exact(dim, p2)
        if ev2["min_ratio"] >= 1.0 - feas_tol and ev2["defect"] >= best_feasible_defect - 1e-14:
            p_final = p2

    # Final exact diagnostics
    ev_f = eval_exact(dim, p_final)
    r_f, mu_f = unpack(dim, p_final)
    tight_vecs = {}
    for k in range(dim - 1):
        sv = enum_short(dim, p_final, k, 1.0 + 1e-8, max_out=1000)
        tight_vecs[f"S_{k+1}"] = [
            {"x": list(x[k:]), "ratio": rat} for x, rat in sv
        ]
    active_mu = []
    interior_mu = []
    for i in range(1, dim):
        for j in range(i):
            val = float(mu_f[i, j])
            if abs(abs(val) - 0.5) < 1e-7:
                active_mu.append({"i": i + 1, "j": j + 1, "sign": 1 if val > 0 else -1, "val": val})
            else:
                interior_mu.append({"i": i + 1, "j": j + 1, "val": val})

    return {
        "dim": dim,
        "p": [float(v) for v in p_final],
        "r": [float(v) for v in r_f],
        "mu": [[float(mu_f[i, j]) for j in range(i)] for i in range(1, dim)],
        "defect": ev_f["defect"],
        "min_ratio": ev_f["min_ratio"],
        "max_viol": ev_f["max_viol"],
        "level_ratios": ev_f["level_ratios"],
        "feasible_1e12": bool(ev_f["min_ratio"] >= 1.0 - 1e-12),
        "n_active_mu": len(active_mu),
        "active_mu_faces": active_mu,
        "interior_mu": interior_mu,
        "tight_vectors": tight_vecs,
        "theta_fp": theta_fingerprint(dim, p_final, 3.2),
    }


def self_test():
    # Verify analytical gradients against central finite differences
    rng = np.random.default_rng(42)
    for dim in (2, 3, 4, 5):
        nv = num_vars(dim)
        p = np.concatenate([rng.uniform(0.6, 1.4, dim - 1), rng.uniform(-0.45, 0.45, nv - (dim - 1))])
        f0, g0 = neg_log_defect_and_grad(dim, p)
        eps = 1e-7
        g_fd = np.zeros(nv)
        for idx in range(nv):
            pp = p.copy(); pp[idx] += eps
            pm = p.copy(); pm[idx] -= eps
            g_fd[idx] = (neg_log_defect_and_grad(dim, pp)[0] - neg_log_defect_and_grad(dim, pm)[0]) / (2 * eps)
        err_obj = float(np.max(np.abs(g0 - g_fd)))
        assert err_obj < 1e-8, f"Obj grad mismatch dim={dim}: {err_obj}"

        con_list = []
        for k in range(dim - 1):
            for x_tup, _ in enum_short(dim, p, k, 1.5, max_out=10):
                con_list.append((k, x_tup))
        v0, J0 = constraints_val_and_jac(dim, p, con_list)
        J_fd = np.zeros_like(J0)
        for idx in range(nv):
            pp = p.copy(); pp[idx] += eps
            pm = p.copy(); pm[idx] -= eps
            J_fd[:, idx] = (
                constraints_val_and_jac(dim, pp, con_list)[0]
                - constraints_val_and_jac(dim, pm, con_list)[0]
            ) / (2 * eps)
        err_con = float(np.max(np.abs(J0 - J_fd)))
        assert err_con < 1e-8, f"Con jac mismatch dim={dim}: {err_con}"
    print("Analytical gradient & Jacobian self-test (dims 2..5): PASS")

    # Quick polish test on perturbed Li D4
    p_d4 = np.array([0.82, 0.77, 0.62, -0.46, 0.45, -0.47, 0.44, -0.46, -0.45])
    out = polish_slsqp(4, p_d4, verbose=True)
    print(f"Polished D4: Delta={out['defect']:.15f} (exact 4375/1024 = {4375/1024:.15f}), min_ratio={out['min_ratio']:.15f}")
    assert abs(out["defect"] - 4375.0 / 1024.0) < 1e-13
    assert out["min_ratio"] >= 1.0 - 1e-13
    print("D4 SLSQP polish test: PASS")


if __name__ == "__main__":
    self_test()
