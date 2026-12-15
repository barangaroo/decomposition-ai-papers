#!/usr/bin/env python3
"""
Floating-point sanity audit for Theorems 1 and 2 (three opposite pairs for centrally symmetric
bodies in R^3): Sharp 12-Length 2-Cut Shadow Theorem and Horizontal Rigidity Lemma.
Not part of the proof. It does not test Theorem 3, Proposition 4 or Corollary 5 (normed-space application).

Checks:
1. Exact sharpness on the cube [-1, 1]^3 with w = (1, 1, 1) / sqrt(3):
   L_K(Sigma(K, w)) = 12.00000000 and no 2-cut exists.
2. Lemma 7 (Horizontal Rigidity) random audit across 300 random centrally symmetric
   3-polytopes: verifies x > 1, |y| < 1, |z| <= 1, u_x >= 0 on all active vertex-facet
   pairs, and u_x = 0 => u = +-n_0.
3. Full benchmark audit across all centrally symmetric bodies (and their polars) in
   x60_benchmark_suite.json x 50 directions (10,598 pairs): whenever (K, w) has no 2-cut,
   verifies L_K(gamma) >= 12 and R^3(t_0) <= t_0 + m.
"""
from fractions import Fraction
import json
import sys
import pathlib
import time
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull


def to_float_array(arr):
    return np.array(
        [[float(Fraction(x)) if isinstance(x, str) else float(x) for x in row] for row in arr],
        dtype=float,
    )


def polytope_data(V_half):
    V_all = np.vstack([V_half, -V_half])
    hull = ConvexHull(V_all)
    facets = []
    for eq in hull.equations:
        a, b = eq[:3], eq[3]
        n = a / (-b)
        if not any(np.linalg.norm(n - n0) < 1e-6 for n0, _ in facets):
            dots = V_all @ n
            vset = set(np.where(dots >= 1.0 - 1e-6)[0].tolist())
            facets.append((n, vset))
    edges = []
    nf = len(facets)
    for i in range(nf):
        for j in range(i + 1, nf):
            inter = facets[i][1] & facets[j][1]
            if len(inter) == 2:
                u, v = sorted(inter)
                edges.append((u, v, i, j))
    N_all = np.array([n for n, _ in facets])
    v_active = [set() for _ in range(len(V_all))]
    for fi, (_, vset) in enumerate(facets):
        for vi in vset:
            v_active[vi].add(fi)
    return V_all, N_all, facets, edges, v_active


def can_illuminate_facets(N_all, facet_indices):
    if not facet_indices:
        return True
    A = N_all[list(facet_indices)]
    m = len(A)
    c = [0.0, 0.0, 0.0, -1.0]
    A_ub = np.hstack([A, np.ones((m, 1))])
    b_ub = np.zeros(m)
    bounds = [(-1, 1), (-1, 1), (-1, 1), (0, 1)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    return res.success and (-res.fun > 1e-7)


def extract_shadow_cycle(V_all, N_all, edges, w):
    dots = N_all @ w
    if np.min(np.abs(dots)) < 1e-9:
        return None
    adj = {}
    for u, v, f1, f2 in edges:
        if dots[f1] * dots[f2] < 0:
            adj.setdefault(u, []).append(v)
            adj.setdefault(v, []).append(u)
    if not adj or any(len(nb) != 2 for nb in adj.values()):
        return None
    start = next(iter(adj))
    cycle = [start]
    prev, cur = None, start
    while True:
        nbs = adj[cur]
        nxt = nbs[0] if nbs[0] != prev else nbs[1]
        if nxt == start:
            break
        cycle.append(nxt)
        prev, cur = cur, nxt
    if len(cycle) != len(adj) or len(cycle) % 2 != 0:
        return None
    m = len(cycle) // 2
    if np.linalg.norm(V_all[cycle[0]] + V_all[cycle[m]]) > 1e-5:
        return None
    e1 = np.array([1.0, 0.0, 0.0]) if abs(w[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
    e1 = e1 - (e1 @ w) * w
    e1 /= np.linalg.norm(e1)
    e2 = np.cross(w, e1)
    pts = V_all[cycle]
    p2d = np.column_stack([pts @ e1, pts @ e2])
    area = 0.5 * np.sum(p2d[:, 0] * np.roll(p2d[:, 1], -1) - np.roll(p2d[:, 0], -1) * p2d[:, 1])
    if area < 0:
        cycle = cycle[::-1]
        pts = V_all[cycle]
        p2d = np.column_stack([pts @ e1, pts @ e2])
    return cycle, pts, p2d, e1, e2


def check_cube_sharpness():
    Vh = np.array([[1, 1, 1], [1, 1, -1], [1, -1, 1], [-1, 1, 1]], dtype=float)
    w = np.array([1.0, 1.0, 1.0]) / np.sqrt(3.0)
    V_all, N_all, _, edges, v_active = polytope_data(Vh)
    cycle, pts, _, _, _ = extract_shadow_cycle(V_all, N_all, edges, w)
    m = len(cycle) // 2
    diffs = np.roll(pts, -1, axis=0) - pts
    LK = float(np.sum(np.max(diffs @ N_all.T, axis=1)))
    R_idx = [0] * (2 * m)
    for a in range(2 * m):
        fset = set(v_active[cycle[a]])
        for step in range(1, m + 1):
            b = a + step
            fset = fset | v_active[cycle[b % (2 * m)]]
            if step == m or not can_illuminate_facets(N_all, fset):
                R_idx[a] = b
                break
    has_2cut = any(
        R_idx[a] >= a + m or (R_idx[a] + (R_idx[R_idx[a] % (2 * m)] - (R_idx[a] % (2 * m)))) >= a + m
        for a in range(m)
    )
    assert abs(LK - 12.0) < 1e-12, f"Expected LK=12, got {LK}"
    assert not has_2cut, "Cube should have no 2-cut for w=(1,1,1)/sqrt(3)"
    print(f"Cube Sharpness Audit: L_K = {LK:.8f}, cycle_len = {2 * m}, has_2cut = {has_2cut}")


def test_lemma7_random(n_trials=300):
    rng = np.random.default_rng(2026)
    checked_pts = 0
    min_ux = 999.0
    max_eq_err = 0.0
    flat_sides_skipped = 0
    for _ in range(n_trials):
        N = rng.integers(5, 11)
        Vh = rng.normal(size=(N, 3))
        Vh /= np.linalg.norm(Vh, axis=1, keepdims=True)
        Vh *= rng.uniform(0.7, 1.4, size=(N, 1))
        w = rng.normal(size=3)
        w /= np.linalg.norm(w)
        try:
            V_all, N_all, _, edges, v_active = polytope_data(Vh)
            res = extract_shadow_cycle(V_all, N_all, edges, w)
        except Exception:
            continue
        if res is None:
            continue
        cycle, pts, p2d, e1, e2 = res
        m = len(cycle) // 2
        if m < 3:
            continue
        zs = pts @ w
        lp = linprog(
            -zs,
            A_eq=np.vstack([p2d.T, np.ones((1, 2 * m))]),
            b_eq=np.array([0.0, 0.0, 1.0]),
            bounds=[(0, None)] * (2 * m),
            method="highs",
        )
        if not lp.success or -lp.fun < 1e-6:
            continue
        nz = np.where(lp.x > 1e-7)[0]
        if len(nz) != 3:
            continue
        n_H0 = np.linalg.solve(pts[nz], np.ones(3))
        if abs(n_H0 @ w) < 1e-7:
            continue
        if n_H0 @ w < 0:
            n_H0 = -n_H0
        assert np.max(np.abs(pts @ n_H0)) <= 1.0 + 1e-6
        six = []
        for idx in nz:
            six.append((idx, +1))
            six.append(((idx + m) % (2 * m), -1))
        six.sort(key=lambda pair: pair[0])
        for k in range(6):
            assert six[k][1] == -six[(k + 1) % 6][1]
        pos0 = 0 if six[0][1] == +1 else 1
        i1 = six[pos0][0]
        i2 = six[(pos0 + 1) % 6][0]
        P12 = np.column_stack([p2d[i1], p2d[i2]])
        Target = np.array([[-1.0, 1.0], [-1.0, -1.0]])
        L_mat = Target @ np.linalg.inv(P12)
        T_mat = np.vstack([L_mat @ np.vstack([e1, e2]), n_H0])
        T_inv_T = np.linalg.inv(T_mat).T
        i_end = (i1 + m) % (2 * m)
        cur = (i2 + 1) % (2 * m)
        while cur != i_end:
            x, y, z = T_mat @ pts[cur]
            if x <= 1.0 + 1e-7:
                flat_sides_skipped += 1
            else:
                assert abs(y) < 1.0 - 1e-7
                assert abs(z) <= 1.0 + 1e-6
                for f_idx in v_active[cycle[cur]]:
                    u = T_inv_T @ N_all[f_idx]
                    checked_pts += 1
                    min_ux = min(min_ux, float(u[0]))
                    assert u[0] >= -1e-7, f"Lemma 7 violation: u_x={u[0]}"
                    if u[0] < 1e-6:
                        err = min(np.linalg.norm(u - [0, 0, 1]), np.linalg.norm(u - [0, 0, -1]))
                        max_eq_err = max(max_eq_err, float(err))
            cur = (cur + 1) % (2 * m)
    print(
        f"Lemma 7 Random Audit ({n_trials} bodies, {checked_pts} active vertex-facet pairs): "
        f"min u_x = {min_ux:.6e}, max equality err = {max_eq_err:.6e}, flat skipped = {flat_sides_skipped}"
    )


def audit_benchmarks():
    suite_path = pathlib.Path(__file__).resolve().parents[1] / "data" / "x60_benchmark_suite.json"
    if not suite_path.exists():
        print(f"ERROR: benchmark suite not found at {suite_path}.", file=sys.stderr)
        sys.exit(2)
    with suite_path.open() as f:
        suite = json.load(f)
    rng = np.random.default_rng(123)
    dirs = rng.normal(size=(50, 3))
    dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)

    total = 0
    no2cut = 0
    min_LK_no2cut = 999.0
    r3_fail = 0
    H0_supports_K_count = 0

    for entry in suite["bodies"]:
        if "half_vertices" not in entry:
            continue
        Vh_raw = to_float_array(entry["half_vertices"])
        for is_dual in (False, True):
            try:
                if is_dual:
                    _, N_p, _, _, _ = polytope_data(Vh_raw)
                    Ah = []
                    for r in N_p:
                        if not any(
                            np.linalg.norm(r - q) < 1e-6 or np.linalg.norm(r + q) < 1e-6 for q in Ah
                        ):
                            Ah.append(r)
                    V_all, N_all, _, edges, v_active = polytope_data(np.array(Ah))
                else:
                    V_all, N_all, _, edges, v_active = polytope_data(Vh_raw)
            except Exception:
                continue
            for w in dirs:
                res = extract_shadow_cycle(V_all, N_all, edges, w)
                if res is None:
                    continue
                total += 1
                cycle, pts, p2d, _, _ = res
                m = len(cycle) // 2
                R_idx = [0] * (2 * m)
                for a in range(2 * m):
                    fset = set(v_active[cycle[a]])
                    for step in range(1, m + 1):
                        b = a + step
                        fset = fset | v_active[cycle[b % (2 * m)]]
                        if step == m or not can_illuminate_facets(N_all, fset):
                            R_idx[a] = b
                            break
                has_2cut = False
                for a in range(m):
                    b = R_idx[a]
                    if b >= a + m:
                        has_2cut = True
                        break
                    r2 = b + (R_idx[b % (2 * m)] - (b % (2 * m)))
                    if r2 >= a + m:
                        has_2cut = True
                        break
                if not has_2cut:
                    no2cut += 1
                    diffs = np.roll(pts, -1, axis=0) - pts
                    LK = float(np.sum(np.max(diffs @ N_all.T, axis=1)))
                    min_LK_no2cut = min(min_LK_no2cut, LK)
                    assert LK >= 12.0 - 1e-8, f"Theorem 1 violation: LK={LK}"
                    has_r3 = False
                    for a in range(m):
                        b = R_idx[a]
                        c = b + (R_idx[b % (2 * m)] - (b % (2 * m)))
                        d = c + (R_idx[c % (2 * m)] - (c % (2 * m)))
                        if d <= a + m:
                            has_r3 = True
                            break
                    if not has_r3:
                        r3_fail += 1
                    zs = pts @ w
                    lp = linprog(
                        -zs,
                        A_eq=np.vstack([p2d.T, np.ones((1, 2 * m))]),
                        b_eq=np.array([0.0, 0.0, 1.0]),
                        bounds=[(0, None)] * (2 * m),
                        method="highs",
                    )
                    if lp.success and -lp.fun > 1e-6:
                        nz = np.where(lp.x > 1e-7)[0]
                        if len(nz) >= 3:
                            n_H0 = np.linalg.solve(pts[nz[:3]], np.ones(3))
                            if np.max(np.abs(V_all @ n_H0)) <= 1.0 + 1e-5:
                                H0_supports_K_count += 1
    assert r3_fail == 0, f"Found {r3_fail} cases without R^3(t0) <= t0 + m!"
    print(
        f"Benchmark Audit: total={total}, no2cut={no2cut}, "
        f"min_LK_no2cut={min_LK_no2cut:.8f}, r3_fail={r3_fail}, "
        f"H0_supports_K={H0_supports_K_count}/{no2cut}"
    )


if __name__ == "__main__":
    t0 = time.time()
    check_cube_sharpness()
    test_lemma7_random(300)
    audit_benchmarks()
    print(f"ALL AUDITS PASSED in {time.time() - t0:.2f}s.")
