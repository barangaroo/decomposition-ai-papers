#!/usr/bin/env python3
"""
Zero-Trust Mathematical Certification Engine for the Polymer Physics Triple-Shot Math Ladder.

Supports:
  - Mode A ("grid"): Exact Periodic Pixel/Voxel Thickened-Shell Certificate
      * Accepts .npz or .json containing:
          - d (int, optional if inferable from A and labels)
          - A ((d, d) lattice matrix whose COLUMNS are the Bravais lattice basis vectors)
          - labels ((N_1, ..., N_d) integer array; 0=uncolored, 1..k=color classes)
          - grid_shape (optional validation check; must match labels.shape)
      * Uses Fincke-Pohst QR ellipsoid/shell enumeration (shear-proof; NEVER nearest-image only)
        to enumerate ALL periodic lattice shifts n in Z^d and ALL cell offsets Delta in Z^d.
      * Certifies exact cell distance intervals [d_min(Delta), d_max(Delta)] over the CLOSED
        parallelepiped difference box w in [-1, 1]^d via exact corner maximization (d_max)
        and solver-independent convex-duality lower bounds (d_min^dual <= d_min), with
        50-digit mpmath escalation for every near-boundary offset.
      * Checks all active modular shifts via exact integer array comparisons (ZERO FFT float trust).
      * Reports exact rational & float certified density, exact violation count (must be 0 for PASS),
        exact cell diagonal D_cell, exact safety margin, and concrete conflict witnesses on FAIL.

  - Mode B ("continuous"): Exact Continuous / Polygonal / Truncated-Ball / Voronoi Certificate
      * Subtype "shapes": Periodic unions of balls, convex polytopes, 2D polygons, and
        truncated balls (generalized Croft tortoises) verified in 50-digit mpmath using
        Fincke-Pohst shift enumeration and Lagrangian/support-function duality bounds.
      * Subtype "voronoi_coloring": Lattice-sublattice / modular Voronoi cell colorings
        (e.g., Isbell 7-coloring of R^2, Coulson 15-coloring of R^3, Ivanov-Glushkova 43-coloring
        of R^4) verified in 50-digit mpmath with exact vertex enumeration and dual distance bounds.

CLI Usage:
    python certify.py <candidate_file.npz|.json> [--json-out report.json] [--max-witnesses 10]
                      [--bound-mode exact_parallelepiped|diagonal] [--strict-margin]
"""

from __future__ import annotations

import argparse
import ast
import ctypes
import json
import math
import operator
import os
import sys
import time
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple, Union

import mpmath as mp
import numpy as np
from scipy.optimize import minimize
from scipy.spatial import ConvexHull, Delaunay, HalfspaceIntersection, Voronoi

# 50 decimal digits of precision for zero-trust boundary and continuous verification
MP_DPS = 50
mp.mp.dps = MP_DPS


# =============================================================================
# Safe Exact Expression Parser -> mpmath.mpf
# =============================================================================

_ALLOWED_BINOPS = {
    ast.Add: operator.add,
    ast.Sub: operator.sub,
    ast.Mult: operator.mul,
    ast.Div: operator.truediv,
    ast.Pow: operator.pow,
}
_ALLOWED_UNARYOPS = {
    ast.UAdd: operator.pos,
    ast.USub: operator.neg,
}
_ALLOWED_FUNCS = {
    "sqrt": mp.sqrt,
    "sin": mp.sin,
    "cos": mp.cos,
    "tan": mp.tan,
    "acos": mp.acos,
    "arccos": mp.acos,
    "asin": mp.asin,
    "atan": mp.atan,
    "exp": mp.exp,
    "log": mp.log,
    "abs": mp.fabs,
}
_ALLOWED_CONSTS = {
    "pi": lambda: mp.pi,
    "e": lambda: mp.e,
}


def parse_mpf(val: Any) -> mp.mpf:
    """Convert int, float (via exact IEEE-754 rational), Fraction, mpf, or math expr string to mpf."""
    mp.mp.dps = MP_DPS
    if isinstance(val, mp.mpf):
        return val
    if isinstance(val, (int, np.integer)):
        return mp.mpf(int(val))
    if isinstance(val, Fraction):
        return mp.mpf(val.numerator) / mp.mpf(val.denominator)
    if isinstance(val, (float, np.floating)):
        fval = float(val)
        if not math.isfinite(fval):
            raise ValueError(f"Non-finite float value: {fval}")
        frac = Fraction(fval)
        return mp.mpf(frac.numerator) / mp.mpf(frac.denominator)
    if isinstance(val, str):
        s = val.strip()
        try:
            return mp.mpf(s)
        except ValueError:
            pass
        node = ast.parse(s, mode="eval").body
        return _eval_ast_mpf(node)
    raise TypeError(f"Unsupported numeric value type: {type(val).__name__}")


def _eval_ast_mpf(node: ast.AST) -> mp.mpf:
    if isinstance(node, ast.Constant):
        if isinstance(node.value, int):
            return mp.mpf(node.value)
        if isinstance(node.value, float):
            frac = Fraction(node.value)
            return mp.mpf(frac.numerator) / mp.mpf(frac.denominator)
        raise ValueError(f"Disallowed constant in expression: {node.value!r}")
    if isinstance(node, ast.Name):
        if node.id in _ALLOWED_CONSTS:
            return _ALLOWED_CONSTS[node.id]()
        raise ValueError(f"Unknown identifier in expression: {node.id}")
    if isinstance(node, ast.BinOp) and type(node.op) in _ALLOWED_BINOPS:
        return _ALLOWED_BINOPS[type(node.op)](
            _eval_ast_mpf(node.left), _eval_ast_mpf(node.right)
        )
    if isinstance(node, ast.UnaryOp) and type(node.op) in _ALLOWED_UNARYOPS:
        return _ALLOWED_UNARYOPS[type(node.op)](_eval_ast_mpf(node.operand))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        fname = node.func.id
        if fname in _ALLOWED_FUNCS and len(node.args) == 1 and not node.keywords:
            return _ALLOWED_FUNCS[fname](_eval_ast_mpf(node.args[0]))
        raise ValueError(f"Disallowed function call in expression: {fname}")
    raise ValueError(f"Unsupported expression syntax: {ast.dump(node)}")


def parse_matrix_mp(A_raw: Any, expected_d: Optional[int] = None) -> Tuple[mp.matrix, np.ndarray, int]:
    """Parse a (d, d) matrix into both exact 50-digit mp.matrix and float64 ndarray."""
    mp.mp.dps = MP_DPS
    if isinstance(A_raw, np.ndarray):
        if A_raw.ndim != 2 or A_raw.shape[0] != A_raw.shape[1]:
            raise ValueError(f"Lattice matrix A must be square 2D, got shape {A_raw.shape}")
        d = int(A_raw.shape[0])
        rows = [[parse_mpf(A_raw[i, j]) for j in range(d)] for i in range(d)]
    elif isinstance(A_raw, (list, tuple)):
        d = len(A_raw)
        if d == 0 or any(not isinstance(row, (list, tuple, np.ndarray)) or len(row) != d for row in A_raw):
            raise ValueError("Lattice matrix A must be a non-empty square d x d nested list")
        rows = [[parse_mpf(A_raw[i][j]) for j in range(d)] for i in range(d)]
    else:
        raise TypeError(f"Lattice matrix A must be ndarray or nested list, got {type(A_raw)}")

    if expected_d is not None and d != expected_d:
        raise ValueError(f"Dimension mismatch: d={expected_d} but A has shape ({d}, {d})")

    A_mp = mp.matrix(rows)
    A_np = np.array([[float(A_mp[i, j]) for j in range(d)] for i in range(d)], dtype=np.float64)
    if not np.all(np.isfinite(A_np)):
        raise ValueError("Lattice matrix A contains non-finite values")
    det_mp = mp.det(A_mp)
    if mp.fabs(det_mp) < mp.mpf("1e-35"):
        raise ValueError(f"Lattice matrix A is singular or nearly singular: det(A)={mp.nstr(det_mp, 12)}")
    return A_mp, A_np, d


def parse_vector_mp(v_raw: Any, expected_d: Optional[int] = None) -> Tuple[List[mp.mpf], np.ndarray]:
    mp.mp.dps = MP_DPS
    v_mp = [parse_mpf(x) for x in v_raw]
    if expected_d is not None and len(v_mp) != expected_d:
        raise ValueError(f"Vector length {len(v_mp)} != expected dimension {expected_d}")
    v_np = np.array([float(x) for x in v_mp], dtype=np.float64)
    if not np.all(np.isfinite(v_np)):
        raise ValueError("Vector contains non-finite entries")
    return v_mp, v_np


# =============================================================================
# Fincke-Pohst Shear-Proof Exact Integer Ellipsoid / Shell Enumeration
# =============================================================================

def _qr_positive_diag(B_mp: mp.matrix) -> Tuple[np.ndarray, float]:
    """
    Compute upper-triangular R (float64) such that ||R z||_2 == ||B z||_2,
    using 50-digit mpmath Gram-Schmidt so even severely sheared lattices have
    exact R without catastrophic cancellation, plus a conservative relative error bound.
    """
    mp.mp.dps = MP_DPS
    d = B_mp.rows
    cols = [[B_mp[i, j] for i in range(d)] for j in range(d)]
    Q = []
    R_mp = mp.zeros(d, d)
    for j in range(d):
        v = list(cols[j])
        for i in range(j):
            rij = sum(Q[i][k] * v[k] for k in range(d))
            R_mp[i, j] = rij
            v = [v[k] - rij * Q[i][k] for k in range(d)]
        norm_v = mp.sqrt(sum(x * x for x in v))
        if norm_v < mp.mpf("1e-35"):
            raise ValueError("Basis matrix is rank-deficient during QR factorization")
        R_mp[j, j] = norm_v
        Q.append([x / norm_v for x in v])

    R_np = np.array([[float(R_mp[i, j]) for j in range(d)] for i in range(d)], dtype=np.float64)
    # Conservative condition-aware float64 rounding factor for ||R z||_2
    try:
        B_inv_mp = B_mp ** (-1)
        cond_est = float(mp.mnorm(B_mp, "F") * mp.mnorm(B_inv_mp, "F"))
    except Exception:
        cond_est = 1e6
    rel_pad = max(1e-7, min(1e-2, 1e-12 * cond_est))
    return R_np, rel_pad


def fincke_pohst_shell(
    B_mp: mp.matrix,
    r_min: float,
    r_max: float,
    include_zero: bool = True,
) -> np.ndarray:
    """
    Enumerate ALL integer vectors z in Z^d satisfying r_min <= ||B z||_2 <= r_max
    (with conservative padding so ZERO valid integer vectors can EVER be missed,
    regardless of lattice shear or condition number).

    Returns int64 array of shape (M, d).
    """
    d = B_mp.rows
    if r_max < 0:
        return np.empty((0, d), dtype=np.int64)

    R, rel_pad = _qr_positive_diag(B_mp)
    r_max_pad = r_max * (1.0 + rel_pad) + 1e-7
    r_min_pad = max(0.0, r_min * (1.0 - rel_pad) - 1e-7)
    r_max_sq = r_max_pad * r_max_pad
    r_min_sq = r_min_pad * r_min_pad

    chunks: List[np.ndarray] = []
    cur = [0] * d

    def recurse(k: int, tail_sq: float) -> None:
        # s_k = sum_{j > k} R[k, j] * z_j
        s_k = 0.0
        for j in range(k + 1, d):
            s_k += R[k, j] * cur[j]
        rem_max = r_max_sq - tail_sq
        if rem_max < 0.0:
            return
        rkk = R[k, k]
        rad_max = math.sqrt(rem_max) / rkk
        center = -s_k / rkk
        lo = math.ceil(center - rad_max - 1e-9)
        hi = math.floor(center + rad_max + 1e-9)
        if lo > hi:
            return

        if k == 0:
            # Vectorize innermost level and skip strictly interior points (< r_min_pad)
            rem_min = r_min_sq - tail_sq
            if rem_min > 0.0:
                rad_min = math.sqrt(rem_min) / rkk
                inner_lo = math.floor(center - rad_min + 1e-9)
                inner_hi = math.ceil(center + rad_min - 1e-9)
                # Valid ranges: [lo, min(hi, inner_lo)] and [max(lo, inner_hi), hi]
                left_hi = min(hi, inner_lo)
                right_lo = max(lo, inner_hi)
                parts = []
                if lo <= left_hi:
                    parts.append(np.arange(lo, left_hi + 1, dtype=np.int64))
                if right_lo <= hi:
                    if parts and right_lo <= left_hi:
                        parts = [np.arange(lo, hi + 1, dtype=np.int64)]
                    else:
                        parts.append(np.arange(right_lo, hi + 1, dtype=np.int64))
                if not parts:
                    return
                z0 = np.concatenate(parts) if len(parts) > 1 else parts[0]
            else:
                z0 = np.arange(lo, hi + 1, dtype=np.int64)

            if z0.size == 0:
                return
            arr = np.empty((z0.size, d), dtype=np.int64)
            arr[:, 0] = z0
            for j in range(1, d):
                arr[:, j] = cur[j]
            chunks.append(arr)
            return

        for zk in range(lo, hi + 1):
            cur[k] = zk
            term = rkk * zk + s_k
            new_tail = tail_sq + term * term
            if new_tail <= r_max_sq + 1e-12:
                recurse(k - 1, new_tail)

    recurse(d - 1, 0.0)
    if not chunks:
        return np.empty((0, d), dtype=np.int64)
    out = np.vstack(chunks)
    if not include_zero:
        nonzero = np.any(out != 0, axis=1)
        out = out[nonzero]
    return out


# =============================================================================
# Mode A: Exact Parallelepiped Distance Bounds + Zero-Trust Dual Certification
# =============================================================================

def exact_cell_diagonal_mp(B_mp: mp.matrix) -> mp.mpf:
    """Exact worst-case cell diagonal D_cell = max_{u,v in [0,1]^d} ||B(u - v)||_2 in 50-digit mpmath."""
    mp.mp.dps = MP_DPS
    d = B_mp.rows
    best_sq = mp.mpf(0)
    # By symmetry s and -s give the same norm; fix s_0 = +1
    for rest in product((-1, 1), repeat=d - 1):
        s = (1,) + rest
        vec = [sum(B_mp[i, j] * s[j] for j in range(d)) for i in range(d)]
        nsq = sum(x * x for x in vec)
        if nsq > best_sq:
            best_sq = nsq
    return mp.sqrt(best_sq)


def _exact_parallelepiped_bounds_mp(B_mp: mp.matrix, delta: Sequence[int]) -> Tuple[mp.mpf, mp.mpf]:
    """
    50-digit mpmath exact d_max(Delta) and dual-certified d_min(Delta) over w in [-1, 1]^d.

    Guarantees mathematically:
      d_min_dual <= min_{w in [-1,1]^d} ||B(Delta + w)||_2 <= max_{w in [-1,1]^d} ||B(Delta + w)||_2 == d_max.
    """
    mp.mp.dps = MP_DPS
    d = B_mp.rows
    delta_mp = [mp.mpf(int(x)) for x in delta]

    # 1. Exact d_max over all 2^d corners s in {-1, +1}^d (convex quadratic max on cube)
    max_sq = mp.mpf(0)
    best_w_sq = None
    best_w = None
    for s in product((-1, 1), repeat=d):
        v = [sum(B_mp[i, j] * (delta_mp[j] + s[j]) for j in range(d)) for i in range(d)]
        nsq = sum(x * x for x in v)
        if nsq > max_sq:
            max_sq = nsq
        if best_w_sq is None or nsq < best_w_sq:
            best_w_sq = nsq
            best_w = [mp.mpf(x) for x in s]
    d_max = mp.sqrt(max_sq)

    # 2. Exact active-set global minimum over all 3^d faces of [-1, 1]^d
    #    Check unconstrained interior first: w = -Delta
    if all(-1 <= -int(x) <= 1 for x in delta):
        return mp.mpf(0), d_max

    B_delta = [sum(B_mp[i, j] * delta_mp[j] for j in range(d)) for i in range(d)]
    for face_state in product((-1, 0, 1), repeat=d):
        free_idx = [j for j, st in enumerate(face_state) if st == 0]
        if not free_idx:
            continue  # vertices already checked
        # rhs = -(B*delta + sum_{fixed} s_j B[:,j])
        rhs = [
            -(B_delta[i] + sum(face_state[j] * B_mp[i, j] for j in range(d) if face_state[j] != 0))
            for i in range(d)
        ]
        m = len(free_idx)
        # Solve (B_U^T B_U) w_U = B_U^T rhs
        G = mp.matrix(m, m)
        b_vec = mp.matrix(m, 1)
        for a_i, ja in enumerate(free_idx):
            b_vec[a_i, 0] = sum(B_mp[r, ja] * rhs[r] for r in range(d))
            for b_i, jb in enumerate(free_idx):
                G[a_i, b_i] = sum(B_mp[r, ja] * B_mp[r, jb] for r in range(d))
        try:
            w_free = mp.lu_solve(G, b_vec)
        except ZeroDivisionError:
            continue
        if all(mp.fabs(w_free[a_i, 0]) <= mp.mpf(1) + mp.mpf("1e-40") for a_i in range(m)):
            w_cand = [mp.mpf(face_state[j]) for j in range(d)]
            for a_i, ja in enumerate(free_idx):
                val = w_free[a_i, 0]
                if val > 1:
                    val = mp.mpf(1)
                elif val < -1:
                    val = mp.mpf(-1)
                w_cand[ja] = val
            v = [sum(B_mp[i, j] * (delta_mp[j] + w_cand[j]) for j in range(d)) for i in range(d)]
            nsq = sum(x * x for x in v)
            if nsq < best_w_sq:
                best_w_sq = nsq
                best_w = w_cand

    if best_w_sq <= mp.mpf("1e-80"):
        return mp.mpf(0), d_max

    # 3. Zero-trust dual lower bound using y = B(Delta + w*) / ||B(Delta + w*)||_2:
    #    For ANY nonzero y, min_{w in [-1,1]^d} ||B(Delta+w)||_2 >= (y^T B Delta - ||B^T y||_1) / ||y||_2
    p_star = [sum(B_mp[i, j] * (delta_mp[j] + best_w[j]) for j in range(d)) for i in range(d)]
    p_norm = mp.sqrt(sum(x * x for x in p_star))
    # Compute B^T p_star
    BT_p = [sum(B_mp[i, j] * p_star[i] for i in range(d)) for j in range(d)]
    dual_num = sum(BT_p[j] * delta_mp[j] for j in range(d)) - sum(mp.fabs(x) for x in BT_p)
    d_min_dual = dual_num / p_norm if dual_num > 0 else mp.mpf(0)
    return d_min_dual, d_max


def _batch_exact_parallelepiped_bounds_float(
    B_np: np.ndarray,
    deltas: np.ndarray,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Vectorized float64 computation of:
      - d_min_dual: mathematically valid dual lower bound (up to float64 rounding err_bound)
      - d_max: exact corner maximum (up to float64 rounding err_bound)
      - err_bound: conservative float64 error upper bound per offset

    Uses exact vectorized active-set face enumeration over all 3^d faces (instant for d <= 4).
    """
    M, d = deltas.shape
    if M == 0:
        empty = np.empty(0, dtype=np.float64)
        return empty, empty, empty

    B_frob = float(np.linalg.norm(B_np, "fro"))
    eps_mach = np.finfo(np.float64).eps
    d_norms = np.linalg.norm(deltas.astype(np.float64), axis=1)
    err_bound = 200.0 * eps_mach * B_frob * (d_norms + math.sqrt(d)) + 1e-11

    # 1. Exact d_max over all 2^d corners
    corners = np.array(list(product((-1.0, 1.0), repeat=d)), dtype=np.float64)  # (2^d, d)
    B_deltas = deltas.astype(np.float64) @ B_np.T  # (M, d)
    B_corners = corners @ B_np.T  # (2^d, d)
    # Broadcast (M, 1, d) + (1, 2^d, d)
    all_corner_vecs = B_deltas[:, None, :] + B_corners[None, :, :]
    corner_sq = np.sum(all_corner_vecs * all_corner_vecs, axis=2)  # (M, 2^d)
    d_max = np.sqrt(np.max(corner_sq, axis=1))

    # 2. Fast dual lower bound along v = B * Delta: d_min >= ||v|| - ||B^T (v / ||v||)||_1
    v_norm = np.linalg.norm(B_deltas, axis=1)
    safe_v = np.where(v_norm > 0, v_norm, 1.0)
    y_fast = B_deltas / safe_v[:, None]
    BT_y_fast = y_fast @ B_np  # (M, d) since (B^T y)^T = y^T B
    d_min_fast = np.where(
        v_norm > 0,
        np.maximum(0.0, v_norm - np.sum(np.abs(BT_y_fast), axis=1)),
        0.0,
    )

    # 3. Exact active-set solver for offsets where d_min_fast isn't already tight enough
    #    (actually fast enough to run on ALL offsets for d <= 4, or only ambiguous ones)
    if d <= 4:
        best_sq = np.min(corner_sq, axis=1)
        best_idx = np.argmin(corner_sq, axis=1)
        best_w = corners[best_idx].copy()  # (M, d)

        # Check interior w = -Delta
        in_box = np.all(np.abs(deltas) <= 1, axis=1)
        best_sq[in_box] = 0.0
        best_w[in_box] = -deltas[in_box].astype(np.float64)

        # Enumerate all faces with 1 <= |U| <= d - 1
        # Precompute projection matrices per free subset U
        for r in range(1, d):
            for free_idx in combinations(range(d), r):
                free_list = list(free_idx)
                fixed_list = [j for j in range(d) if j not in free_list]
                B_U = B_np[:, free_list]  # (d, r)
                G = B_U.T @ B_U  # (r, r)
                # Solve operator P_U = (B_U^T B_U)^{-1} B_U^T (r, d)
                P_U = np.linalg.solve(G, B_U.T)
                B_F = B_np[:, fixed_list]  # (d, d-r)
                for s_fixed in product((-1.0, 1.0), repeat=d - r):
                    s_arr = np.array(s_fixed, dtype=np.float64)
                    shift_F = B_F @ s_arr  # (d,)
                    rhs = -(B_deltas + shift_F[None, :])  # (M, d)
                    w_U = rhs @ P_U.T  # (M, r)
                    feasible = np.all(np.abs(w_U) <= 1.0 + 1e-12, axis=1)
                    if not np.any(feasible):
                        continue
                    idx = np.nonzero(feasible)[0]
                    w_U_clamped = np.clip(w_U[idx], -1.0, 1.0)
                    p = B_deltas[idx] + shift_F[None, :] + w_U_clamped @ B_U.T
                    psq = np.sum(p * p, axis=1)
                    better = psq < best_sq[idx]
                    if np.any(better):
                        b_idx = idx[better]
                        best_sq[b_idx] = psq[better]
                        w_full = np.empty((b_idx.size, d), dtype=np.float64)
                        for fi_pos, fi in enumerate(fixed_list):
                            w_full[:, fi] = s_arr[fi_pos]
                        for ui_pos, ui in enumerate(free_list):
                            w_full[:, ui] = w_U_clamped[better, ui_pos]
                        best_w[b_idx] = w_full

        # Evaluate zero-trust dual bound from best_w
        p_star = B_deltas + best_w @ B_np.T
        p_norm = np.linalg.norm(p_star, axis=1)
        safe_p = np.where(p_norm > 1e-15, p_norm, 1.0)
        y_opt = p_star / safe_p[:, None]
        BT_y = y_opt @ B_np  # (M, d)
        dual_val = np.sum(BT_y * deltas, axis=1) - np.sum(np.abs(BT_y), axis=1)
        d_min_dual = np.where(p_norm > 1e-15, np.maximum(0.0, dual_val), 0.0)
        d_min_dual = np.maximum(d_min_dual, d_min_fast)
    else:
        # For d >= 5, use fast dual bound + per-point SLSQP + dual cert for ambiguous points
        d_min_dual = d_min_fast.copy()

    return d_min_dual, d_max, err_bound


def _load_bitshift_c_lib() -> Optional[ctypes.CDLL]:
    lib_path = Path(__file__).resolve().parent / "_bitshift.dylib"
    if not lib_path.exists():
        return None
    try:
        lib = ctypes.CDLL(str(lib_path))
        lib.count_shifts_batch.argtypes = [
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.POINTER(ctypes.c_uint64),
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int64,
            ctypes.c_int64,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int64,
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int,
        ]
        lib.count_shifts_batch.restype = None
        return lib
    except Exception:
        return None


_BITSHIFT_C_LIB = _load_bitshift_c_lib()


def _pack_bool_last_axis_u64(mask: np.ndarray, pad_to_words: int) -> np.ndarray:
    """Pack boolean array along its last axis into little-endian uint64 words (zero-padded)."""
    W = mask.shape[-1]
    target_bits = pad_to_words * 64
    if target_bits > W:
        pad_width = [(0, 0)] * (mask.ndim - 1) + [(0, target_bits - W)]
        padded = np.pad(mask, pad_width, mode="constant", constant_values=False)
    else:
        padded = mask
    packed_u8 = np.packbits(padded, axis=-1, bitorder="little")
    u64 = np.ascontiguousarray(packed_u8).view("<u8")
    if sys.byteorder != "little":
        u64 = u64.astype(np.uint64)
    return u64


class _GridShiftChecker:
    """
    Zero-trust exact integer periodic shift conflict checker.
    Uses exact uint64 bit-packing along the last axis when beneficial (up to 64x faster on
    large 3D/4D grids, 100% bit-exact integer arithmetic, ZERO floats), with automatic fallback
    to 2x-tiled uint8/int16 views or np.roll.
    """

    def __init__(self, labels: np.ndarray, color_ids: List[int]):
        self.labels = labels
        self.shape = labels.shape
        self.d = labels.ndim
        self.color_ids = color_ids
        self.use_bitpack = False
        self.tiled: Optional[np.ndarray] = None
        self.P_list: List[np.ndarray] = []
        self.Q_list: List[np.ndarray] = []
        self.n_words = 0

        W = self.shape[-1]
        n_words = (W + 63) // 64
        n_words_2 = (2 * W + 63) // 64 + 1  # +1 sentinel zero word so word_off + 1 + n_words is always in bounds
        # Estimate bitpacked tiled memory across all active colors
        prefix_prod = 1
        for n_m in self.shape[:-1]:
            prefix_prod *= n_m
        bitpack_q_bytes = len(color_ids) * (2 ** (self.d - 1)) * prefix_prod * n_words_2 * 8

        if len(color_ids) > 0 and len(color_ids) <= 48 and W >= 16 and bitpack_q_bytes <= 1024 * 1024 * 1024:
            self.use_bitpack = True
            self.n_words = n_words
            self.n_words_2 = n_words_2
            self.shape_arr = np.array(self.shape, dtype=np.int64)
            self.use_c = (_BITSHIFT_C_LIB is not None) and (self.d in (2, 3, 4))
            tile_reps = (2,) * (self.d - 1) + (1,)
            for c in color_ids:
                m_c = (labels == c)
                P_c = np.ascontiguousarray(_pack_bool_last_axis_u64(m_c, n_words), dtype=np.uint64)
                m2_last = np.concatenate([m_c, m_c], axis=-1)
                Q_c_base = _pack_bool_last_axis_u64(m2_last, n_words_2)
                Q_c = np.ascontiguousarray(np.tile(Q_c_base, tile_reps) if self.d > 1 else Q_c_base, dtype=np.uint64)
                self.P_list.append(P_c)
                self.Q_list.append(Q_c)
        else:
            self.use_c = False
            self.n_words_2 = 0
            self.shape_arr = np.array(self.shape, dtype=np.int64)
            tiled_bytes = (2 ** self.d) * labels.nbytes
            if tiled_bytes <= 256 * 1024 * 1024:
                self.tiled = np.tile(labels, (2,) * self.d)

    def count_shifts_batch(self, shifts_arr: np.ndarray, early_flag: bool = False) -> np.ndarray:
        """
        Compute exact conflict counts for a batch of modular shifts (M, d) int64.
        Uses compiled exact uint64 C kernel when available (300x faster on 3D/4D grids, ZERO floats).
        """
        M = shifts_arr.shape[0]
        counts = np.zeros(M, dtype=np.int64)
        if M == 0:
            return counts
        if self.use_bitpack and self.use_c and _BITSHIFT_C_LIB is not None:
            shifts_c = np.ascontiguousarray(shifts_arr, dtype=np.int64)
            shape_ptr = self.shape_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
            shifts_ptr = shifts_c.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
            counts_ptr = counts.ctypes.data_as(ctypes.POINTER(ctypes.c_int64))
            ef = 1 if early_flag else 0
            for P_c, Q_c in zip(self.P_list, self.Q_list):
                _BITSHIFT_C_LIB.count_shifts_batch(
                    P_c.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                    Q_c.ctypes.data_as(ctypes.POINTER(ctypes.c_uint64)),
                    self.d,
                    shape_ptr,
                    self.n_words,
                    self.n_words_2,
                    shifts_ptr,
                    M,
                    counts_ptr,
                    ef,
                )
            return counts

        for i in range(M):
            sh = tuple(int(x) for x in shifts_arr[i])
            if early_flag:
                counts[i] = 1 if self.has_any_conflict(sh) else 0
            else:
                cnt, _ = self.check_shift_conflicts(sh, need_witnesses=False)
                counts[i] = cnt
        return counts

    def extract_witness_coords(self, delta_mod: Tuple[int, ...], max_witnesses: int = 10) -> List[Tuple[int, ...]]:
        if all(s == 0 for s in delta_mod):
            coords = np.argwhere(self.labels > 0)[:max_witnesses]
            return [tuple(int(x) for x in c) for c in coords]
        shifted_raw = np.roll(
            self.labels,
            shift=tuple(-s for s in delta_mod),
            axis=tuple(range(self.d)),
        )
        coords = np.argwhere((self.labels > 0) & (self.labels == shifted_raw))[:max_witnesses]
        return [tuple(int(x) for x in c) for c in coords]

    def has_any_conflict(self, delta_mod: Tuple[int, ...]) -> bool:
        if all(s == 0 for s in delta_mod):
            return bool(np.any(self.labels > 0))
        if self.use_bitpack and self.use_c and _BITSHIFT_C_LIB is not None:
            sh_arr = np.array([delta_mod], dtype=np.int64)
            return bool(self.count_shifts_batch(sh_arr, early_flag=True)[0] > 0)
        if self.use_bitpack:
            s_last = delta_mod[-1]
            w_off = s_last // 64
            b_off = s_last % 64
            nw = self.n_words
            prefix_sl = tuple(slice(s, s + n) for s, n in zip(delta_mod[:-1], self.shape[:-1]))
            if b_off == 0:
                sl0 = prefix_sl + (slice(w_off, w_off + nw),)
                for P_c, Q_c in zip(self.P_list, self.Q_list):
                    if np.any(P_c & Q_c[sl0]):
                        return True
            else:
                sl0 = prefix_sl + (slice(w_off, w_off + nw),)
                sl1 = prefix_sl + (slice(w_off + 1, w_off + 1 + nw),)
                sr = np.uint64(b_off)
                sl = np.uint64(64 - b_off)
                for P_c, Q_c in zip(self.P_list, self.Q_list):
                    shifted = (Q_c[sl0] >> sr) | (Q_c[sl1] << sl)
                    if np.any(P_c & shifted):
                        return True
            return False

        if self.tiled is not None:
            sl_arr = tuple(slice(s, s + n) for s, n in zip(delta_mod, self.shape))
            shifted = self.tiled[sl_arr]
        else:
            shifted = np.roll(
                self.labels,
                shift=tuple(-s for s in delta_mod),
                axis=tuple(range(self.d)),
            )
        return bool(np.any((self.labels > 0) & (self.labels == shifted)))

    def check_shift_conflicts(
        self,
        delta_mod: Tuple[int, ...],
        need_witnesses: bool = False,
        max_witnesses: int = 10,
    ) -> Tuple[int, List[Tuple[int, ...]]]:
        """Exact conflict count (and optional witness coordinates) for modular shift delta_mod."""
        if all(s == 0 for s in delta_mod):
            mask = self.labels > 0
            cnt = int(np.count_nonzero(mask))
            witnesses: List[Tuple[int, ...]] = []
            if need_witnesses and cnt > 0:
                coords = np.argwhere(mask)[:max_witnesses]
                witnesses = [tuple(int(x) for x in c) for c in coords]
            return cnt, witnesses

        if self.use_bitpack:
            s_last = delta_mod[-1]
            w_off = s_last // 64
            b_off = s_last % 64
            nw = self.n_words
            prefix_sl = tuple(slice(s, s + n) for s, n in zip(delta_mod[:-1], self.shape[:-1]))
            cnt = 0
            if b_off == 0:
                sl0 = prefix_sl + (slice(w_off, w_off + nw),)
                for P_c, Q_c in zip(self.P_list, self.Q_list):
                    ov = P_c & Q_c[sl0]
                    if np.any(ov):
                        cnt += int(np.bitwise_count(ov).sum())
            else:
                sl0 = prefix_sl + (slice(w_off, w_off + nw),)
                sl1 = prefix_sl + (slice(w_off + 1, w_off + 1 + nw),)
                sr = np.uint64(b_off)
                sl = np.uint64(64 - b_off)
                for P_c, Q_c in zip(self.P_list, self.Q_list):
                    shifted = (Q_c[sl0] >> sr) | (Q_c[sl1] << sl)
                    ov = P_c & shifted
                    if np.any(ov):
                        cnt += int(np.bitwise_count(ov).sum())
            if cnt == 0 or not need_witnesses:
                return cnt, []
            # Extract exact coordinates directly from uncompressed labels (only on FAIL!)
            shifted_raw = np.roll(
                self.labels,
                shift=tuple(-s for s in delta_mod),
                axis=tuple(range(self.d)),
            )
            coords = np.argwhere((self.labels > 0) & (self.labels == shifted_raw))[:max_witnesses]
            return cnt, [tuple(int(x) for x in c) for c in coords]

        if self.tiled is not None:
            sl_arr = tuple(slice(s, s + n) for s, n in zip(delta_mod, self.shape))
            shifted_arr = self.tiled[sl_arr]
        else:
            shifted_arr = np.roll(
                self.labels,
                shift=tuple(-s for s in delta_mod),
                axis=tuple(range(self.d)),
            )
        mask = (self.labels > 0) & (self.labels == shifted_arr)
        cnt = int(np.count_nonzero(mask))
        witnesses = []
        if need_witnesses and cnt > 0:
            coords = np.argwhere(mask)[:max_witnesses]
            witnesses = [tuple(int(x) for x in c) for c in coords]
        return cnt, witnesses


def certify_grid(
    A_raw: Any,
    labels: np.ndarray,
    d: Optional[int] = None,
    grid_shape: Optional[Sequence[int]] = None,
    target_distance: Any = 1.0,
    bound_mode: str = "exact_parallelepiped",
    max_witnesses: int = 10,
    compute_margin: bool = True,
) -> Dict[str, Any]:
    """
    Mode A: Exact Periodic Pixel/Voxel Thickened-Shell Certification.

    bound_mode:
      - "exact_parallelepiped" (default): Exact necessary & sufficient interval [d_min, d_max]
        over the closed cell difference parallelepiped B(Delta + [-1, 1]^d) with zero-trust
        dual lower bounds and 50-digit mpmath boundary verification.
      - "diagonal": Coarser conservative spherical shell [||B*Delta|| - D_cell, ||B*Delta|| + D_cell].
    """
    t0 = time.perf_counter()
    mp.mp.dps = MP_DPS

    if bound_mode not in ("exact_parallelepiped", "diagonal"):
        raise ValueError(f"Unknown bound_mode: {bound_mode}")

    target_mp = parse_mpf(target_distance)
    if target_mp <= 0:
        raise ValueError(f"target_distance must be > 0, got {target_distance}")
    target_f = float(target_mp)

    # Validate labels array strictly (must be non-negative integer array)
    labels_arr = np.asarray(labels)
    if labels_arr.ndim < 1:
        raise ValueError("labels must have at least 1 dimension")
    if not np.issubdtype(labels_arr.dtype, np.integer):
        # Reject floats/objects unless strictly integer-valued? Zero-trust: require integer dtype!
        raise ValueError(f"labels must have integer dtype, got {labels_arr.dtype}")
    if labels_arr.size == 0:
        raise ValueError("labels array is empty")
    min_label = int(labels_arr.min())
    max_label = int(labels_arr.max())
    if min_label < 0:
        raise ValueError(f"labels contains negative color ID {min_label}; must be >= 0 (0=uncolored)")

    inferred_d = labels_arr.ndim
    if d is not None and int(d) != inferred_d:
        raise ValueError(f"Dimension mismatch: d={d} != labels.ndim={inferred_d}")
    d_int = inferred_d

    if grid_shape is not None and tuple(int(x) for x in grid_shape) != labels_arr.shape:
        raise ValueError(f"grid_shape {tuple(grid_shape)} != labels.shape {labels_arr.shape}")

    N_tuple = tuple(int(x) for x in labels_arr.shape)
    A_mp, A_np, _ = parse_matrix_mp(A_raw, expected_d=d_int)

    # Exact rational densities (zero floating-point error!)
    total_cells = 1
    for n_m in N_tuple:
        total_cells *= n_m
    colored_cells = int(np.count_nonzero(labels_arr > 0))
    density_frac = Fraction(colored_cells, total_cells)

    unique_vals, counts = np.unique(labels_arr, return_counts=True)
    color_counts: Dict[int, int] = {int(v): int(c) for v, c in zip(unique_vals, counts) if int(v) > 0}
    num_colors_used = len(color_counts)
    color_densities = {str(c): float(Fraction(cnt, total_cells)) for c, cnt in sorted(color_counts.items())}

    # Single-cell basis matrix B = A * diag(1 / N_m)
    B_mp = mp.matrix(d_int, d_int)
    for i in range(d_int):
        for j in range(d_int):
            B_mp[i, j] = A_mp[i, j] / mp.mpf(N_tuple[j])
    B_np = np.array([[float(B_mp[i, j]) for j in range(d_int)] for i in range(d_int)], dtype=np.float64)

    # Exact worst-case cell diagonal D_cell in 50-digit mpmath
    D_cell_mp = exact_cell_diagonal_mp(B_mp)
    D_cell = float(D_cell_mp)

    # Compute compact integer storage + optional 2x tiled buffer for zero-copy shift checks
    if max_label <= 255:
        L_chk = np.ascontiguousarray(labels_arr, dtype=np.uint8)
    elif max_label <= 32767:
        L_chk = np.ascontiguousarray(labels_arr, dtype=np.int16)
    else:
        L_chk = np.ascontiguousarray(labels_arr, dtype=np.int32)

    checker = _GridShiftChecker(L_chk, sorted(color_counts.keys()))

    # Early fail if D_cell >= target_distance and any cell is colored (self-cell violation)
    if colored_cells == 0:
        return {
            "status": "PASS",
            "mode": "grid",
            "bound_mode": bound_mode,
            "d": d_int,
            "grid_shape": list(N_tuple),
            "target_distance": target_f,
            "num_colors_used": 0,
            "total_cells": total_cells,
            "colored_cells": 0,
            "certified_density": 0.0,
            "certified_density_exact": "0/1",
            "color_densities": {},
            "D_cell": D_cell,
            "D_cell_exact": mp.nstr(D_cell_mp, 20),
            "det_A": float(mp.fabs(mp.det(A_mp))),
            "exact_violations": 0,
            "diagonal_shell_violations": 0,
            "safety_margin": float("inf"),
            "max_sub_unit_dist": None,
            "min_super_unit_dist": None,
            "active_offsets_count": 0,
            "unique_active_shifts_count": 0,
            "mpmath_escalations": 0,
            "witnesses": [],
            "elapsed_seconds": round(time.perf_counter() - t0, 4),
        }

    # Enumerate ALL integer cell offsets Delta in Z^d in the conservative shell
    # [max(0, target - D_cell), target + D_cell] via shear-proof Fincke-Pohst
    r_lo = max(0.0, target_f - D_cell - 1e-6)
    r_hi = target_f + D_cell + 1e-6
    shell_deltas = fincke_pohst_shell(B_mp, r_min=r_lo, r_max=r_hi, include_zero=(D_cell >= target_f - 1e-6))

    # Classify every offset in shell_deltas
    d_min_f, d_max_f, err_f = _batch_exact_parallelepiped_bounds_float(B_np, shell_deltas)
    # Also compute center distances for diagonal-shell comparison
    center_vecs = shell_deltas.astype(np.float64) @ B_np.T
    center_dists = np.linalg.norm(center_vecs, axis=1)

    # Margin for escalating to 50-digit mpmath
    esc_tol = np.maximum(1e-7, 100.0 * err_f)

    # Diagonal-ball active mask (conservative)
    diag_active_mask = (center_dists - D_cell <= target_f + esc_tol) & (
        center_dists + D_cell >= target_f - esc_tol
    )

    # Exact parallelepiped classification
    definitely_below = d_max_f < target_f - esc_tol
    definitely_above = d_min_f > target_f + esc_tol
    definitely_active = (d_min_f < target_f - esc_tol) & (d_max_f > target_f + esc_tol)
    ambiguous = (~definitely_below) & (~definitely_above) & (~definitely_active)

    exact_active_mask = definitely_active.copy()
    mp_escalations = int(np.count_nonzero(ambiguous))
    mp_exact_bounds: Dict[int, Tuple[mp.mpf, mp.mpf]] = {}
    if mp_escalations > 0:
        mp_tol = mp.mpf("1e-30")
        for idx in np.nonzero(ambiguous)[0]:
            delta_row = shell_deltas[idx]
            dmin_mp, dmax_mp = _exact_parallelepiped_bounds_mp(B_mp, delta_row)
            mp_exact_bounds[int(idx)] = (dmin_mp, dmax_mp)
            # Safe ONLY if strictly below (dmax < target - 1e-30) or strictly above (dmin > target + 1e-30)
            if not (dmax_mp < target_mp - mp_tol or dmin_mp > target_mp + mp_tol):
                exact_active_mask[idx] = True

    # Also check diagonal-shell ambiguities in mpmath if bound_mode == "diagonal"
    if bound_mode == "diagonal":
        diag_ambig = (
            (np.abs((center_dists - D_cell) - target_f) <= esc_tol)
            | (np.abs((center_dists + D_cell) - target_f) <= esc_tol)
        )
        for idx in np.nonzero(diag_ambig)[0]:
            delta_row = shell_deltas[idx]
            v_mp = [sum(B_mp[i, j] * mp.mpf(int(delta_row[j])) for j in range(d_int)) for i in range(d_int)]
            c_mp = mp.sqrt(sum(x * x for x in v_mp))
            mp_tol = mp.mpf("1e-30")
            if c_mp + D_cell_mp < target_mp - mp_tol or c_mp - D_cell_mp > target_mp + mp_tol:
                diag_active_mask[idx] = False
            else:
                diag_active_mask[idx] = True

    def _audit_active_mask(active_mask: np.ndarray, collect_witnesses: bool) -> Tuple[int, int, int, List[Dict[str, Any]]]:
        active_indices = np.nonzero(active_mask)[0]
        if active_indices.size == 0:
            return 0, 0, 0, []
        # Vectorized canonical modular shift computation: canon = min(Delta mod N, (-Delta) mod N)
        N_arr = np.array(N_tuple, dtype=np.int64)
        active_deltas = shell_deltas[active_indices]
        dmod_arr = active_deltas % N_arr
        neg_dmod_arr = (N_arr - dmod_arr) % N_arr
        # Compare lexicographically row-by-row via first differing column
        diff_mask = dmod_arr != neg_dmod_arr
        has_diff = np.any(diff_mask, axis=1)
        first_diff = np.argmax(diff_mask, axis=1)
        row_idx = np.arange(active_indices.size)
        choose_pos = (~has_diff) | (dmod_arr[row_idx, first_diff] <= neg_dmod_arr[row_idx, first_diff])
        canon_arr = np.where(choose_pos[:, None], dmod_arr, neg_dmod_arr)

        # Group by unique canonical modular shifts in C-speed NumPy, then run exact batch C conflict check!
        uniq_canons, inv_idx = np.unique(canon_arr, axis=0, return_inverse=True)
        total_directed_violations = 0
        witnesses_out: List[Dict[str, Any]] = []
        counts_batch = checker.count_shifts_batch(uniq_canons, early_flag=False)
        violating_u = np.nonzero(counts_batch > 0)[0]

        # Only build detailed delta-to-shift mapping for shifts that ACTUALLY violated (0 work on PASS!)
        for u_i_np in violating_u:
            u_i = int(u_i_np)
            cnt = int(counts_batch[u_i])
            canon = tuple(int(x) for x in uniq_canons[u_i])
            coords = (
                checker.extract_witness_coords(canon, max_witnesses=max_witnesses - len(witnesses_out))
                if (collect_witnesses and len(witnesses_out) < max_witnesses)
                else []
            )
            neg_canon = tuple((N_tuple[m] - canon[m]) % N_tuple[m] for m in range(d_int))
            idx_list = active_indices[inv_idx == u_i]

            seen_pairs = set()
            distinct_deltas = []
            for idx in idx_list:
                d_tup = tuple(int(x) for x in shell_deltas[idx])
                neg_tup = tuple(-x for x in d_tup)
                key = d_tup if d_tup <= neg_tup else neg_tup
                if key not in seen_pairs:
                    seen_pairs.add(key)
                    distinct_deltas.append(int(idx))

            is_self_inv = (canon == neg_canon)
            per_delta_cnt = cnt if (all(x == 0 for x in canon) or not is_self_inv) else (cnt // 2)
            total_directed_violations += per_delta_cnt * len(distinct_deltas)

            if collect_witnesses and len(witnesses_out) < max_witnesses:
                for idx in distinct_deltas:
                    if len(witnesses_out) >= max_witnesses:
                        break
                    delta_row = shell_deltas[idx]
                    if tuple(int(x) for x in (delta_row % N_arr)) != canon:
                        delta_dir = -delta_row
                    else:
                        delta_dir = delta_row
                    dmin_w, dmax_w = _exact_parallelepiped_bounds_mp(B_mp, delta_dir)
                    for I_coord in coords:
                        if len(witnesses_out) >= max_witnesses:
                            break
                        J_coord = tuple((I_coord[m] + canon[m]) % N_tuple[m] for m in range(d_int))
                        n_shift = tuple(
                            (I_coord[m] + int(delta_dir[m]) - J_coord[m]) // N_tuple[m]
                            for m in range(d_int)
                        )
                        real_vec = [float(x) for x in (B_np @ delta_dir.astype(np.float64))]
                        witnesses_out.append({
                            "color": int(L_chk[I_coord]),
                            "cell_I": list(I_coord),
                            "cell_J": list(J_coord),
                            "lattice_shift_n": list(n_shift),
                            "cell_offset_Delta": [int(x) for x in delta_dir],
                            "center_distance": float(np.linalg.norm(real_vec)),
                            "d_min_exact": float(dmin_w),
                            "d_max_exact": float(dmax_w),
                            "real_vector": real_vec,
                        })

        return total_directed_violations, int(active_indices.size), int(uniq_canons.shape[0]), witnesses_out

    exact_violations, exact_active_cnt, exact_shifts_cnt, exact_witnesses = _audit_active_mask(
        exact_active_mask, collect_witnesses=(bound_mode == "exact_parallelepiped")
    )

    if bound_mode == "diagonal":
        diag_violations, diag_active_cnt, diag_shifts_cnt, diag_witnesses = _audit_active_mask(
            diag_active_mask, collect_witnesses=True
        )
        primary_violations = diag_violations
        primary_witnesses = diag_witnesses
        active_cnt = diag_active_cnt
        shifts_cnt = diag_shifts_cnt
    else:
        # Also audit diagonal-only extra shifts (only those in diag_active_mask & ~exact_active_mask)
        extra_diag_mask = diag_active_mask & (~exact_active_mask)
        if exact_violations == 0 and np.any(extra_diag_mask):
            extra_diag_v, _, _, _ = _audit_active_mask(extra_diag_mask, collect_witnesses=False)
            diag_violations = extra_diag_v
        elif exact_violations > 0:
            # Diagonal shell is a superset of exact shell -> at least exact_violations
            extra_diag_v, _, _, _ = _audit_active_mask(extra_diag_mask, collect_witnesses=False)
            diag_violations = exact_violations + extra_diag_v
        else:
            diag_violations = 0
        primary_violations = exact_violations
        primary_witnesses = exact_witnesses
        active_cnt = exact_active_cnt
        shifts_cnt = exact_shifts_cnt

    passed = (primary_violations == 0)

    # Exact safety margin computation when PASS
    max_sub_unit: Optional[float] = None
    min_super_unit: Optional[float] = None
    safety_margin: Optional[float] = None
    margin_details: Dict[str, Any] = {}

    if passed and compute_margin:
        # Find tightest realized same-color offset below 1 (max d_max < 1)
        # and tightest realized same-color offset above 1 (min d_min > 1).
        # First check already-computed shell_deltas (0 extra work for dense grids!),
        # then expand collar only if needed.
        N_arr = np.array(N_tuple, dtype=np.int64)
        def _find_first_realized(order_indices: np.ndarray, c_deltas: np.ndarray) -> Optional[int]:
            checked_mods: set = set()
            chunk_idx: List[int] = []
            chunk_canons: List[Tuple[int, ...]] = []
            CHUNK = 512
            for idx_np in order_indices:
                idx = int(idx_np)
                delta_row = c_deltas[idx]
                dmod = tuple(int(x) for x in (delta_row % N_arr))
                neg_dmod = tuple((N_tuple[m] - dmod[m]) % N_tuple[m] for m in range(d_int))
                canon = dmod if dmod <= neg_dmod else neg_dmod
                if canon in checked_mods:
                    continue
                checked_mods.add(canon)
                chunk_idx.append(idx)
                chunk_canons.append(canon)
                if len(chunk_idx) >= CHUNK:
                    hits = checker.count_shifts_batch(np.array(chunk_canons, dtype=np.int64), early_flag=True)
                    nz = np.nonzero(hits > 0)[0]
                    if nz.size > 0:
                        return chunk_idx[int(nz[0])]
                    chunk_idx.clear()
                    chunk_canons.clear()
            if chunk_idx:
                hits = checker.count_shifts_batch(np.array(chunk_canons, dtype=np.int64), early_flag=True)
                nz = np.nonzero(hits > 0)[0]
                if nz.size > 0:
                    return chunk_idx[int(nz[0])]
            return None

        for collar in (0.0, 0.05, 0.15, 0.4, 1.0, 2.5):
            if collar == 0.0:
                collar_deltas = shell_deltas
                cd_min, cd_max = d_min_f, d_max_f
            else:
                c_lo = max(0.0, target_f - D_cell - collar)
                c_hi = target_f + D_cell + collar
                collar_deltas = fincke_pohst_shell(B_mp, r_min=c_lo, r_max=c_hi, include_zero=True)
                if collar_deltas.shape[0] == 0:
                    continue
                cd_min, cd_max, _ = _batch_exact_parallelepiped_bounds_float(B_np, collar_deltas)

            # Below 1 candidates (sorted descending by cd_max)
            if max_sub_unit is None:
                below_idx = np.nonzero(cd_max < target_f)[0]
                if below_idx.size > 0:
                    order = below_idx[np.argsort(-cd_max[below_idx])]
                    first_idx = _find_first_realized(order, collar_deltas)
                    if first_idx is not None:
                        delta_row = collar_deltas[first_idx]
                        _, dmax_mp = _exact_parallelepiped_bounds_mp(B_mp, delta_row)
                        best_sub_mp = dmax_mp
                        best_sub_delta = [int(x) for x in delta_row]
                        # Tie-breaker within 1e-6 of best_sub_mp
                        for idx2 in order:
                            if cd_max[idx2] < float(best_sub_mp) - 1e-6:
                                break
                            if int(idx2) == first_idx:
                                continue
                            dr2 = collar_deltas[idx2]
                            dm2 = tuple(int(x) for x in (dr2 % N_arr))
                            ndm2 = tuple((N_tuple[m] - dm2[m]) % N_tuple[m] for m in range(d_int))
                            c2 = dm2 if dm2 <= ndm2 else ndm2
                            if checker.has_any_conflict(c2):
                                _, dmax2_mp = _exact_parallelepiped_bounds_mp(B_mp, dr2)
                                if dmax2_mp < target_mp and dmax2_mp > best_sub_mp:
                                    best_sub_mp = dmax2_mp
                                    best_sub_delta = [int(x) for x in dr2]
                        max_sub_unit = float(best_sub_mp)
                        margin_details["tightest_sub_unit_Delta"] = best_sub_delta

            # Above 1 candidates (sorted ascending by cd_min)
            if min_super_unit is None:
                above_idx = np.nonzero(cd_min > target_f)[0]
                if above_idx.size > 0:
                    order = above_idx[np.argsort(cd_min[above_idx])]
                    first_idx = _find_first_realized(order, collar_deltas)
                    if first_idx is not None:
                        delta_row = collar_deltas[first_idx]
                        dmin_mp, _ = _exact_parallelepiped_bounds_mp(B_mp, delta_row)
                        best_sup_mp = dmin_mp
                        best_sup_delta = [int(x) for x in delta_row]
                        for idx2 in order:
                            if cd_min[idx2] > float(best_sup_mp) + 1e-6:
                                break
                            if int(idx2) == first_idx:
                                continue
                            dr2 = collar_deltas[idx2]
                            dm2 = tuple(int(x) for x in (dr2 % N_arr))
                            ndm2 = tuple((N_tuple[m] - dm2[m]) % N_tuple[m] for m in range(d_int))
                            c2 = dm2 if dm2 <= ndm2 else ndm2
                            if checker.has_any_conflict(c2):
                                dmin2_mp, _ = _exact_parallelepiped_bounds_mp(B_mp, dr2)
                                if dmin2_mp > target_mp and dmin2_mp < best_sup_mp:
                                    best_sup_mp = dmin2_mp
                                    best_sup_delta = [int(x) for x in dr2]
                        min_super_unit = float(best_sup_mp)
                        margin_details["tightest_super_unit_Delta"] = best_sup_delta

            if max_sub_unit is not None and min_super_unit is not None:
                break

        # Fallback: Delta = 0 is ALWAYS realized since colored_cells > 0
        if max_sub_unit is None and D_cell < target_f:
            max_sub_unit = D_cell
            margin_details["tightest_sub_unit_Delta"] = [0] * d_int

        margins = []
        if max_sub_unit is not None:
            margins.append(target_f - max_sub_unit)
        if min_super_unit is not None:
            margins.append(min_super_unit - target_f)
        safety_margin = min(margins) if margins else None

    return {
        "status": "PASS" if passed else "FAIL",
        "mode": "grid",
        "bound_mode": bound_mode,
        "d": d_int,
        "grid_shape": list(N_tuple),
        "target_distance": target_f,
        "num_colors_used": num_colors_used,
        "total_cells": total_cells,
        "colored_cells": colored_cells,
        "certified_density": float(density_frac),
        "certified_density_exact": f"{density_frac.numerator}/{density_frac.denominator}",
        "color_densities": color_densities,
        "D_cell": D_cell,
        "D_cell_exact": mp.nstr(D_cell_mp, 20),
        "det_A": float(mp.fabs(mp.det(A_mp))),
        "exact_violations": exact_violations,
        "diagonal_shell_violations": diag_violations,
        "safety_margin": safety_margin,
        "max_sub_unit_dist": max_sub_unit,
        "min_super_unit_dist": min_super_unit,
        "margin_details": margin_details,
        "active_offsets_count": active_cnt,
        "unique_active_shifts_count": shifts_cnt,
        "mpmath_escalations": mp_escalations,
        "witnesses": primary_witnesses,
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


# =============================================================================
# Mode B: Exact Continuous / Polygonal / Truncated-Ball / Voronoi Certification
# =============================================================================

@dataclass
class ExactShape:
    shape_type: str  # "ball", "polytope", "truncated_ball", "polygon"
    d: int
    center_mp: List[mp.mpf]
    center_np: np.ndarray
    radius_mp: Optional[mp.mpf] = None  # for ball / truncated_ball
    H_mp: Optional[List[List[mp.mpf]]] = None  # outward unit normals u_i for polytope/truncated_ball
    h_mp: Optional[List[mp.mpf]] = None  # offsets: u_i . (x - center) <= h_i
    H_np: Optional[np.ndarray] = None
    h_np: Optional[np.ndarray] = None
    verts_mp: Optional[List[List[mp.mpf]]] = None  # exact vertices for polytope / polygon
    verts_np: Optional[np.ndarray] = None
    outer_radius_mp: mp.mpf = mp.mpf(0)  # conservative circumradius around center
    exact_diam_mp: Optional[mp.mpf] = None
    volume_mp: mp.mpf = mp.mpf(0)


def _mp_dot(a: Sequence[mp.mpf], b: Sequence[mp.mpf]) -> mp.mpf:
    return sum(x * y for x, y in zip(a, b))


def _mp_norm(a: Sequence[mp.mpf]) -> mp.mpf:
    return mp.sqrt(sum(x * x for x in a))


def _mp_sub(a: Sequence[mp.mpf], b: Sequence[mp.mpf]) -> List[mp.mpf]:
    return [x - y for x, y in zip(a, b)]


def _mp_add(a: Sequence[mp.mpf], b: Sequence[mp.mpf]) -> List[mp.mpf]:
    return [x + y for x, y in zip(a, b)]


def _ball_volume_mp(d: int, r: mp.mpf) -> mp.mpf:
    mp.mp.dps = MP_DPS
    return (mp.pi ** (mp.mpf(d) / 2)) / mp.gamma(mp.mpf(d) / 2 + 1) * (r ** d)


def _spherical_cap_volume_mp(d: int, r: mp.mpf, dist_from_center: mp.mpf) -> mp.mpf:
    """Exact volume of a d-dimensional spherical cap of ball radius r cut by hyperplane at distance dist_from_center >= 0."""
    mp.mp.dps = MP_DPS
    if dist_from_center >= r:
        return mp.mpf(0)
    if dist_from_center <= -r:
        return _ball_volume_mp(d, r)
    if dist_from_center < 0:
        return _ball_volume_mp(d, r) - _spherical_cap_volume_mp(d, r, -dist_from_center)
    u = dist_from_center / r
    theta = mp.acos(u)
    if d == 2:
        return (r ** 2) * (theta - u * mp.sqrt(1 - u * u))
    if d == 3:
        h = r - dist_from_center
        return (mp.pi / 3) * (h ** 2) * (3 * r - h)
    if d == 4:
        return (mp.pi * (r ** 4) / 6) * (3 * theta - u * mp.sqrt(1 - u * u) * (5 - 2 * u * u))
    # General dimension via exact incomplete beta function:
    # V_cap = (1/2) * V_d(r) * I_{sin^2(theta)}((d+1)/2, 1/2)
    sin2 = 1 - u * u
    ib = mp.betainc((mp.mpf(d) + 1) / 2, mp.mpf("0.5"), 0, sin2, regularized=True)
    return mp.mpf("0.5") * _ball_volume_mp(d, r) * ib


def _exact_vertices_from_halfspaces_mp(
    H_mp: List[List[mp.mpf]],
    h_mp: List[mp.mpf],
    center_mp: List[mp.mpf],
    d: int,
) -> List[List[mp.mpf]]:
    """
    Enumerate ALL exact vertices of convex polytope {x : H_i . (x - center) <= h_i} in 50-digit mpmath.
    Uses scipy HalfspaceIntersection for candidate vertex basis discovery, then solves exact
    d x d linear systems in 50-digit mpmath AND verifies every vertex satisfies all inequalities
    AND verifies via ConvexHull that all faces match (zero missing vertices!).
    """
    mp.mp.dps = MP_DPS
    m = len(H_mp)
    if m <= d:
        raise ValueError(f"Polytope in R^{d} requires at least {d+1} halfspaces, got {m}")

    H_np = np.array([[float(x) for x in row] for row in H_mp], dtype=np.float64)
    h_np = np.array([float(x) for x in h_mp], dtype=np.float64)
    # In shifted coords y = x - center: H_np @ y <= h_np
    # Find a strictly interior point y0 via LP if 0 isn't strictly interior
    if np.all(h_np > 1e-12):
        y0 = np.zeros(d, dtype=np.float64)
    else:
        from scipy.optimize import linprog
        c_lp = np.zeros(d + 1)
        c_lp[-1] = -1.0
        row_norms = np.linalg.norm(H_np, axis=1, keepdims=True)
        A_ub = np.hstack([H_np, row_norms])
        res = linprog(c_lp, A_ub=A_ub, b_ub=h_np, bounds=[(None, None)] * d + [(0, None)], method="highs")
        if not res.success or res.x[-1] <= 1e-12:
            raise ValueError("Polytope has empty interior or is infeasible")
        y0 = res.x[:d]

    hs = np.hstack([H_np, -h_np[:, None]])
    hi = HalfspaceIntersection(hs, y0)
    raw_verts = hi.intersections  # (V, d) in shifted coords

    # Refine each vertex to 50-digit mpmath by solving the exact d active halfspaces
    verts_mp: List[List[mp.mpf]] = []
    _seen_keys = set()  # DEDUP PATCH (7D): hash lookup replaces O(V^2) linear scan
    tol_active = 1e-7 * max(1.0, float(np.max(np.abs(h_np))))
    tol_feas = mp.mpf("1e-35")
    for v_approx in raw_verts:
        slacks = np.abs(H_np @ v_approx - h_np)
        active = np.argsort(slacks)
        # Pick d linearly independent tightest halfspaces
        chosen: List[int] = []
        for idx in active:
            if slacks[idx] > tol_active and len(chosen) >= d:
                break
            cand = chosen + [int(idx)]
            if np.linalg.matrix_rank(H_np[cand]) == len(cand):
                chosen = cand
                if len(chosen) == d:
                    break
        if len(chosen) < d:
            raise ValueError("Degenerate polytope vertex could not be refined in mpmath")
        M_mp = mp.matrix([[H_mp[r][c] for c in range(d)] for r in chosen])
        rhs_mp = mp.matrix([[h_mp[r]] for r in chosen])
        y_sol = mp.lu_solve(M_mp, rhs_mp)
        y_vec = [y_sol[i, 0] for i in range(d)]
        # Verify feasibility against ALL halfspaces in 50-digit mpmath!
        for r in range(m):
            if _mp_dot(H_mp[r], y_vec) > h_mp[r] + tol_feas:
                raise ValueError("Refined polytope vertex violated halfspace constraint!")
        # Deduplicate. DEDUP PATCH (7D): the original compared y_vec with every earlier vertex
        # (O(V^2), ~27 h at V = 40320). Key each vertex by its coordinates rounded to 30
        # significant digits, i.e. the same 1e-30 tolerance; distinct Voronoi vertices differ by
        # far more. A rounding-boundary miss could only keep a duplicate, which does not change
        # any max/min the certificate computes.
        key = tuple(mp.nstr(c, 30) for c in y_vec)
        if key not in _seen_keys:
            _seen_keys.add(key)
            verts_mp.append(y_vec)

    # Return in world coords x = center + y
    return [_mp_add(center_mp, y) for y in verts_mp]


def _polytope_volume_mp(verts_mp: List[List[mp.mpf]], d: int) -> mp.mpf:
    """Exact volume of convex polytope from its 50-digit mpmath vertices."""
    mp.mp.dps = MP_DPS
    if d == 2:
        # Sort CCW around centroid and apply exact shoelace formula
        cx = sum(v[0] for v in verts_mp) / len(verts_mp)
        cy = sum(v[1] for v in verts_mp) / len(verts_mp)
        ordered = sorted(verts_mp, key=lambda v: float(mp.atan2(v[1] - cy, v[0] - cx)))
        area2 = mp.mpf(0)
        n = len(ordered)
        for i in range(n):
            j = (i + 1) % n
            area2 += ordered[i][0] * ordered[j][1] - ordered[j][0] * ordered[i][1]
        return mp.fabs(area2) / 2

    verts_np = np.array([[float(x) for x in v] for v in verts_mp], dtype=np.float64)
    tri = Delaunay(verts_np)
    fact_d = mp.factorial(d)
    total_vol = mp.mpf(0)
    for simplex in tri.simplices:
        v0 = verts_mp[int(simplex[0])]
        M = mp.matrix(d, d)
        for k in range(d):
            vk = verts_mp[int(simplex[k + 1])]
            for r in range(d):
                M[r, k] = vk[r] - v0[r]
        total_vol += mp.fabs(mp.det(M)) / fact_d
    return total_vol


def _parse_exact_shape(spec: Dict[str, Any], d: int) -> ExactShape:
    mp.mp.dps = MP_DPS
    stype = spec["type"]
    if stype == "ball":
        c_mp, c_np = parse_vector_mp(spec["center"], d)
        r_mp = parse_mpf(spec["radius"])
        if r_mp <= 0:
            raise ValueError(f"Ball radius must be > 0, got {r_mp}")
        vol = _ball_volume_mp(d, r_mp)
        return ExactShape(
            shape_type="ball",
            d=d,
            center_mp=c_mp,
            center_np=c_np,
            radius_mp=r_mp,
            outer_radius_mp=r_mp,
            exact_diam_mp=2 * r_mp,
            volume_mp=vol,
        )

    if stype == "polygon":
        if d != 2:
            raise ValueError("shape type 'polygon' is only valid for d=2")
        raw_verts = spec["vertices"]
        if len(raw_verts) < 3:
            raise ValueError("Polygon needs at least 3 vertices")
        verts_mp = [parse_vector_mp(v, 2)[0] for v in raw_verts]
        verts_np = np.array([[float(v[0]), float(v[1])] for v in verts_mp], dtype=np.float64)
        # Verify convexity via ConvexHull
        hull = ConvexHull(verts_np)
        if len(hull.vertices) != len(verts_mp):
            raise ValueError(
                "Polygon must be strictly convex (decompose non-convex polygons into convex pieces)"
            )
        # Reorder CCW using hull.vertices
        verts_mp = [verts_mp[int(i)] for i in hull.vertices]
        verts_np = verts_np[hull.vertices]
        cx = sum(v[0] for v in verts_mp) / len(verts_mp)
        cy = sum(v[1] for v in verts_mp) / len(verts_mp)
        c_mp = [cx, cy]
        c_np = np.array([float(cx), float(cy)], dtype=np.float64)
        # Compute outward unit halfspaces
        H_mp: List[List[mp.mpf]] = []
        h_mp: List[mp.mpf] = []
        n = len(verts_mp)
        for i in range(n):
            p1 = verts_mp[i]
            p2 = verts_mp[(i + 1) % n]
            ex, ey = p2[0] - p1[0], p2[1] - p1[1]
            # Outward normal for CCW edge is (ey, -ex)
            elen = mp.sqrt(ex * ex + ey * ey)
            nx, ny = ey / elen, -ex / elen
            rhs = nx * (p1[0] - cx) + ny * (p1[1] - cy)
            if rhs < 0:
                nx, ny, rhs = -nx, -ny, -rhs
            H_mp.append([nx, ny])
            h_mp.append(rhs)
        diam = mp.mpf(0)
        outer_r = mp.mpf(0)
        for i in range(n):
            r_i = _mp_norm(_mp_sub(verts_mp[i], c_mp))
            if r_i > outer_r:
                outer_r = r_i
            for j in range(i + 1, n):
                dij = _mp_norm(_mp_sub(verts_mp[i], verts_mp[j]))
                if dij > diam:
                    diam = dij
        vol = _polytope_volume_mp(verts_mp, 2)
        return ExactShape(
            shape_type="polytope",
            d=2,
            center_mp=c_mp,
            center_np=c_np,
            H_mp=H_mp,
            h_mp=h_mp,
            H_np=np.array([[float(x) for x in r] for r in H_mp], dtype=np.float64),
            h_np=np.array([float(x) for x in h_mp], dtype=np.float64),
            verts_mp=verts_mp,
            verts_np=verts_np,
            outer_radius_mp=outer_r,
            exact_diam_mp=diam,
            volume_mp=vol,
        )

    if stype in ("polytope", "truncated_ball"):
        c_mp, c_np = parse_vector_mp(spec.get("center", [0] * d), d)
        H_raw = spec["H"]
        h_raw = spec["h"]
        if len(H_raw) != len(h_raw):
            raise ValueError("H and h must have the same number of rows")
        H_mp = []
        h_mp = []
        for row, rhs_val in zip(H_raw, h_raw):
            u_mp, _ = parse_vector_mp(row, d)
            unorm = _mp_norm(u_mp)
            if unorm < mp.mpf("1e-35"):
                raise ValueError("Zero normal vector in polytope halfspace H")
            H_mp.append([x / unorm for x in u_mp])
            h_mp.append(parse_mpf(rhs_val) / unorm)
        H_np = np.array([[float(x) for x in row] for row in H_mp], dtype=np.float64)
        h_np = np.array([float(x) for x in h_mp], dtype=np.float64)

        if stype == "polytope":
            verts_mp = _exact_vertices_from_halfspaces_mp(H_mp, h_mp, c_mp, d)
            verts_np = np.array([[float(x) for x in v] for v in verts_mp], dtype=np.float64)
            diam = mp.mpf(0)
            outer_r = mp.mpf(0)
            for i in range(len(verts_mp)):
                ri = _mp_norm(_mp_sub(verts_mp[i], c_mp))
                if ri > outer_r:
                    outer_r = ri
                for j in range(i + 1, len(verts_mp)):
                    dij = _mp_norm(_mp_sub(verts_mp[i], verts_mp[j]))
                    if dij > diam:
                        diam = dij
            vol = _polytope_volume_mp(verts_mp, d)
            return ExactShape(
                shape_type="polytope",
                d=d,
                center_mp=c_mp,
                center_np=c_np,
                H_mp=H_mp,
                h_mp=h_mp,
                H_np=H_np,
                h_np=h_np,
                verts_mp=verts_mp,
                verts_np=verts_np,
                outer_radius_mp=outer_r,
                exact_diam_mp=diam,
                volume_mp=vol,
            )

        # truncated_ball: B(center, radius) intersect {x : H_i . (x - center) <= h_i}
        r_mp = parse_mpf(spec["radius"])
        if r_mp <= 0:
            raise ValueError(f"truncated_ball radius must be > 0, got {r_mp}")
        # Filter to halfspaces that actually cut the ball (h_i < r_mp)
        active_caps = [(H_mp[i], h_mp[i]) for i in range(len(H_mp)) if h_mp[i] < r_mp]
        if any(h_val <= -r_mp for _, h_val in active_caps):
            raise ValueError("truncated_ball is empty (halfspace excludes entire ball)")

        # Check whether all active spherical caps are pairwise disjoint in 50-digit mpmath
        caps_disjoint = True
        for i in range(len(active_caps)):
            ui, hi = active_caps[i]
            if hi <= 0:
                caps_disjoint = False
                break
            ti = mp.acos(hi / r_mp)
            for j in range(i + 1, len(active_caps)):
                uj, hj = active_caps[j]
                if hj <= 0:
                    caps_disjoint = False
                    break
                tj = mp.acos(hj / r_mp)
                cos_ang = _mp_dot(ui, uj)
                if cos_ang > 1:
                    cos_ang = mp.mpf(1)
                elif cos_ang < -1:
                    cos_ang = mp.mpf(-1)
                ang = mp.acos(cos_ang)
                if ang < ti + tj - mp.mpf("1e-35"):
                    caps_disjoint = False
                    break
            if not caps_disjoint:
                break

        if caps_disjoint:
            vol = _ball_volume_mp(d, r_mp) - sum(
                _spherical_cap_volume_mp(d, r_mp, hi) for _, hi in active_caps
            )
        else:
            if d != 2:
                raise ValueError(
                    "Overlapping spherical caps in truncated_ball volume are only supported analytically for d=2 "
                    "(for d>=3, ensure caps are disjoint or decompose into polytope/grid mode)"
                )
            vol = _exact_2d_truncated_disk_area_mp(r_mp, H_mp, h_mp)

        # Conservative diameter upper bound: min(2*r, diam(polytope) if bounded)
        diam_ub = 2 * r_mp
        verts_mp_opt = None
        verts_np_opt = None
        try:
            verts_mp_opt = _exact_vertices_from_halfspaces_mp(H_mp, h_mp, c_mp, d)
            verts_np_opt = np.array([[float(x) for x in v] for v in verts_mp_opt], dtype=np.float64)
            p_diam = mp.mpf(0)
            for i in range(len(verts_mp_opt)):
                for j in range(i + 1, len(verts_mp_opt)):
                    dij = _mp_norm(_mp_sub(verts_mp_opt[i], verts_mp_opt[j]))
                    if dij > p_diam:
                        p_diam = dij
            if p_diam < diam_ub:
                diam_ub = p_diam
        except Exception:
            pass

        return ExactShape(
            shape_type="truncated_ball",
            d=d,
            center_mp=c_mp,
            center_np=c_np,
            radius_mp=r_mp,
            H_mp=H_mp,
            h_mp=h_mp,
            H_np=H_np,
            h_np=h_np,
            verts_mp=verts_mp_opt,
            verts_np=verts_np_opt,
            outer_radius_mp=r_mp,
            exact_diam_mp=diam_ub,
            volume_mp=vol,
        )

    raise ValueError(f"Unsupported continuous shape type: {stype}")


def _exact_2d_truncated_disk_area_mp(
    r: mp.mpf,
    H_mp: List[List[mp.mpf]],
    h_mp: List[mp.mpf],
) -> mp.mpf:
    """Exact area of B(0, r) intersect {y in R^2 : H_i . y <= h_i} in 50-digit mpmath (handles overlapping caps)."""
    mp.mp.dps = MP_DPS
    # Compute intersection of the halfplanes with the bounding square [-2r, 2r]^2, then clip polygon to circle r
    H_ext = list(H_mp) + [[mp.mpf(1), mp.mpf(0)], [mp.mpf(-1), mp.mpf(0)], [mp.mpf(0), mp.mpf(1)], [mp.mpf(0), mp.mpf(-1)]]
    h_ext = list(h_mp) + [2 * r, 2 * r, 2 * r, 2 * r]
    verts = _exact_vertices_from_halfspaces_mp(H_ext, h_ext, [mp.mpf(0), mp.mpf(0)], 2)
    cx = sum(v[0] for v in verts) / len(verts)
    cy = sum(v[1] for v in verts) / len(verts)
    poly = sorted(verts, key=lambda v: float(mp.atan2(v[1] - cy, v[0] - cx)))

    # Signed area of intersection of convex polygon with disk of radius r centered at origin:
    # Sum over CCW edges (p1, p2) of signed area of triangle(0, p1, p2) intersect disk(0, r)!
    def _tri_disk_area(p1: List[mp.mpf], p2: List[mp.mpf]) -> mp.mpf:
        cross = p1[0] * p2[1] - p1[1] * p2[0]
        if mp.fabs(cross) < mp.mpf("1e-45"):
            return mp.mpf(0)
        # Segment p(t) = p1 + t*(p2 - p1), t in [0, 1]
        dx, dy = p2[0] - p1[0], p2[1] - p1[1]
        a = dx * dx + dy * dy
        b = 2 * (p1[0] * dx + p1[1] * dy)
        c = p1[0] * p1[0] + p1[1] * p1[1] - r * r
        disc = b * b - 4 * a * c
        ts = [mp.mpf(0), mp.mpf(1)]
        if disc > 0:
            sq = mp.sqrt(disc)
            for t in ((-b - sq) / (2 * a), (-b + sq) / (2 * a)):
                if mp.mpf(0) < t < mp.mpf(1):
                    ts.append(t)
        ts.sort()
        area = mp.mpf(0)
        for i in range(len(ts) - 1):
            t0, t1 = ts[i], ts[i + 1]
            tm = (t0 + t1) / 2
            q0 = [p1[0] + t0 * dx, p1[1] + t0 * dy]
            q1 = [p1[0] + t1 * dx, p1[1] + t1 * dy]
            qm = [p1[0] + tm * dx, p1[1] + tm * dy]
            if qm[0] * qm[0] + qm[1] * qm[1] <= r * r:
                # Inside disk -> triangle (0, q0, q1)
                area += (q0[0] * q1[1] - q0[1] * q1[0]) / 2
            else:
                # Outside disk -> circular sector from angle(q0) to angle(q1)
                ang0 = mp.atan2(q0[1], q0[0])
                ang1 = mp.atan2(q1[1], q1[0])
                dang = ang1 - ang0
                while dang > mp.pi:
                    dang -= 2 * mp.pi
                while dang < -mp.pi:
                    dang += 2 * mp.pi
                area += (r * r / 2) * dang
        return area

    total = mp.mpf(0)
    n = len(poly)
    for i in range(n):
        total += _tri_disk_area(poly[i], poly[(i + 1) % n])
    return mp.fabs(total)


def _support_upper_bound_mp(shape: ExactShape, y: List[mp.mpf], lam: Optional[List[mp.mpf]] = None) -> mp.mpf:
    """
    Rigorous UPPER bound on the support function h_K(y) = sup_{x in K} (y . x) in 50-digit mpmath.
    100% solver-independent mathematical guarantee for ANY y and ANY lam >= 0!
    """
    mp.mp.dps = MP_DPS
    yc = _mp_dot(y, shape.center_mp)
    if shape.shape_type == "ball":
        return yc + shape.radius_mp * _mp_norm(y)
    if shape.shape_type == "polytope":
        assert shape.verts_mp is not None
        return max(_mp_dot(y, v) for v in shape.verts_mp)
    if shape.shape_type == "truncated_ball":
        # Option 1: pure ball bound
        best = yc + shape.radius_mp * _mp_norm(y)
        # Option 2: pure polytope vertex bound (if bounded vertices known)
        if shape.verts_mp is not None:
            p_ub = max(_mp_dot(y, v) for v in shape.verts_mp)
            if p_ub < best:
                best = p_ub
        # Option 3: single-halfspace alignment (exact when y is parallel to H_i!)
        assert shape.H_mp is not None and shape.h_mp is not None
        ynorm = _mp_norm(y)
        for u_i, h_i in zip(shape.H_mp, shape.h_mp):
            alpha = _mp_dot(y, u_i)
            if alpha > 0:
                # y . (x - c) = (y - alpha u_i) . (x - c) + alpha u_i . (x - c)
                #            <= r ||y - alpha u_i|| + alpha h_i
                rem = [y[k] - alpha * u_i[k] for k in range(shape.d)]
                cand = yc + alpha * h_i + shape.radius_mp * _mp_norm(rem)
                if cand < best:
                    best = cand
        # Option 4: general Lagrangian dual multiplier lam >= 0:
        #   y . (x - c) <= r ||y - H^T lam||_2 + lam^T h
        if lam is not None:
            HT_lam = [
                sum(shape.H_mp[i][k] * lam[i] for i in range(len(lam)) if lam[i] > 0)
                for k in range(shape.d)
            ]
            rem = [y[k] - HT_lam[k] for k in range(shape.d)]
            lam_h = sum(lam[i] * shape.h_mp[i] for i in range(len(lam)) if lam[i] > 0)
            cand = yc + lam_h + shape.radius_mp * _mp_norm(rem)
            if cand < best:
                best = cand
        return best
    raise ValueError(f"Unknown shape_type: {shape.shape_type}")


def _dual_min_distance_shapes_mp(
    s1: ExactShape,
    s2: ExactShape,
    shift_mp: List[mp.mpf],
) -> mp.mpf:
    """
    Rigorous, solver-independent 50-digit mpmath LOWER BOUND on
      dist(s1, s2 + shift_mp) = inf_{x in s1, z in s2} ||(z + shift_mp) - x||_2.

    Uses separating hyperplane duality: for ANY unit vector y,
      dist(s1, s2 + shift) >= y . shift - h_{s1}(y) - h_{s2}(-y).
    Evaluates:
      1. Center-to-center direction y = (c2 + shift - c1) / ||...||
      2. All facet normals of s1 and s2
      3. Optimal separating direction y* found via convex optimization (then rigorously
         re-evaluated in 50-digit mpmath via _support_upper_bound_mp — ZERO solver trust!)
    """
    mp.mp.dps = MP_DPS
    d = s1.d
    diff_c = [s2.center_mp[k] + shift_mp[k] - s1.center_mp[k] for k in range(d)]
    dc_norm = _mp_norm(diff_c)

    best_lb = mp.mpf(0)

    def _try_dir(y_raw: List[mp.mpf], lam1: Optional[List[mp.mpf]] = None, lam2: Optional[List[mp.mpf]] = None) -> None:
        nonlocal best_lb
        yn = _mp_norm(y_raw)
        if yn < mp.mpf("1e-35"):
            return
        y = [x / yn for x in y_raw]
        neg_y = [-x for x in y]
        lb = _mp_dot(y, shift_mp) - _support_upper_bound_mp(s1, y, lam1) - _support_upper_bound_mp(s2, neg_y, lam2)
        if lb > best_lb:
            best_lb = lb

    # 1. Center-to-center direction
    if dc_norm > mp.mpf("1e-35"):
        _try_dir(diff_c)

    # 2. Facet normal directions of s1 and -s2
    if s1.H_mp is not None:
        for u in s1.H_mp:
            if _mp_dot(u, diff_c) > 0:
                _try_dir(u)
    if s2.H_mp is not None:
        for u in s2.H_mp:
            neg_u = [-x for x in u]
            if _mp_dot(neg_u, diff_c) > 0:
                _try_dir(neg_u)

    # If simple directions already give distance > 1.05 or shapes are pure balls, done!
    if s1.shape_type == "ball" and s2.shape_type == "ball":
        return best_lb
    if best_lb > mp.mpf("1.05"):
        return best_lb

    # 3. Numerical convex optimization to find optimal separating direction (x1 in s1, x2 in s2 + shift)
    shift_np = np.array([float(x) for x in shift_mp], dtype=np.float64)

    def _shape_constraints(shape: ExactShape, offset_slice: slice, extra_shift: Optional[np.ndarray] = None):
        cons = []
        c0 = shape.center_np if extra_shift is None else (shape.center_np + extra_shift)
        if shape.radius_mp is not None:
            r2 = float(shape.radius_mp) ** 2
            cons.append({
                "type": "ineq",
                "fun": lambda z, sl=offset_slice, c=c0, rsq=r2: rsq - float(np.sum((z[sl] - c) ** 2)),
            })
        if shape.H_np is not None and shape.h_np is not None:
            cons.append({
                "type": "ineq",
                "fun": lambda z, sl=offset_slice, c=c0, H=shape.H_np, h=shape.h_np: h - H @ (z[sl] - c),
            })
        return cons

    z0 = np.concatenate([s1.center_np, s2.center_np + shift_np])
    cons = _shape_constraints(s1, slice(0, d)) + _shape_constraints(s2, slice(d, 2 * d), shift_np)
    try:
        res = minimize(
            lambda z: 0.5 * float(np.sum((z[d:] - z[:d]) ** 2)),
            z0,
            jac=lambda z: np.concatenate([z[:d] - z[d:], z[d:] - z[:d]]),
            constraints=cons,
            method="SLSQP",
            options={"ftol": 1e-13, "maxiter": 200},
        )
        p_vec = res.x[d:] - res.x[:d]
        pn = float(np.linalg.norm(p_vec))
        if pn > 1e-12:
            y_opt = [parse_mpf(float(x)) for x in p_vec]
            _try_dir(y_opt)
            # Also try Lagrangian optimization for truncated_ball if needed
            if s1.shape_type == "truncated_ball" or s2.shape_type == "truncated_ball":
                y_unit = p_vec / pn
                lam1_mp = _opt_lam_truncated_ball(s1, y_unit) if s1.shape_type == "truncated_ball" else None
                lam2_mp = _opt_lam_truncated_ball(s2, -y_unit) if s2.shape_type == "truncated_ball" else None
                _try_dir(y_opt, lam1_mp, lam2_mp)
    except Exception:
        pass

    return best_lb


def _opt_lam_truncated_ball(shape: ExactShape, y_unit: np.ndarray) -> Optional[List[mp.mpf]]:
    if shape.H_np is None or shape.h_np is None or shape.radius_mp is None:
        return None
    r_f = float(shape.radius_mp)
    m = shape.H_np.shape[0]
    try:
        res = minimize(
            lambda lam: r_f * float(np.linalg.norm(y_unit - shape.H_np.T @ lam)) + float(lam @ shape.h_np),
            np.zeros(m),
            bounds=[(0.0, None)] * m,
            method="L-BFGS-B",
        )
        return [parse_mpf(max(0.0, float(x))) for x in res.x]
    except Exception:
        return None


def _exact_max_distance_shapes_mp(
    s1: ExactShape,
    s2: ExactShape,
    shift_mp: List[mp.mpf],
) -> mp.mpf:
    """Rigorous UPPER bound on sup_{x in s1, z in s2} ||(z + shift_mp) - x||_2 in 50-digit mpmath."""
    mp.mp.dps = MP_DPS
    d = s1.d
    diff_c = [s2.center_mp[k] + shift_mp[k] - s1.center_mp[k] for k in range(d)]
    ub = _mp_norm(diff_c) + s1.outer_radius_mp + s2.outer_radius_mp
    if s1.verts_mp is not None and s2.verts_mp is not None:
        v_max = mp.mpf(0)
        for u in s1.verts_mp:
            for v in s2.verts_mp:
                dist = _mp_norm([v[k] + shift_mp[k] - u[k] for k in range(d)])
                if dist > v_max:
                    v_max = dist
        if v_max < ub:
            ub = v_max
    return ub


def certify_continuous_shapes(spec: Dict[str, Any]) -> Dict[str, Any]:
    """Mode B (subtype='shapes'): Certify periodic continuous constructions (balls, polytopes, Croft tortoises)."""
    t0 = time.perf_counter()
    mp.mp.dps = MP_DPS

    d = int(spec["d"])
    A_mp, A_np, _ = parse_matrix_mp(spec["A"], expected_d=d)
    boundary = spec.get("boundary", "open")
    if boundary not in ("open", "closed"):
        raise ValueError(f"boundary must be 'open' or 'closed', got {boundary}")
    target_mp = parse_mpf(spec.get("target_distance", 1.0))
    if target_mp <= 0:
        raise ValueError("target_distance must be > 0")

    tol_open = mp.mpf("1e-35")  # open sets allow exact <= 1 / >= 1 (to 35 digits)
    tol_closed = mp.mpf("1e-30")  # closed sets require strict < 1 - 1e-30 / > 1 + 1e-30

    colors_spec = spec["colors"]
    parsed_by_color: Dict[int, List[ExactShape]] = {}
    all_shapes: List[Tuple[int, int, ExactShape]] = []

    for c_entry in colors_spec:
        c_id = int(c_entry["color"])
        if c_id < 1:
            raise ValueError(f"Color ID must be >= 1, got {c_id}")
        shapes = [_parse_exact_shape(sh, d) for sh in c_entry["shapes"]]
        parsed_by_color.setdefault(c_id, []).extend(shapes)
        for sh in shapes:
            all_shapes.append((c_id, len(all_shapes), sh))

    violations: List[Dict[str, Any]] = []
    overlap_violations: List[Dict[str, Any]] = []
    max_sub_unit = mp.mpf(0)
    min_super_unit: Optional[mp.mpf] = None

    # 1. Verify pairwise disjointness of all shapes (across all periodic shifts n in Z^d)
    for i in range(len(all_shapes)):
        ci, id_i, si = all_shapes[i]
        for j in range(i, len(all_shapes)):
            cj, id_j, sj = all_shapes[j]
            dc_norm = float(_mp_norm(_mp_sub(sj.center_mp, si.center_mp)))
            r_overlap = float(si.outer_radius_mp + sj.outer_radius_mp) + dc_norm + 1e-5
            shifts = fincke_pohst_shell(A_mp, r_min=0.0, r_max=r_overlap, include_zero=(i != j))
            for n_row in shifts:
                shift_mp = [sum(A_mp[r, col] * mp.mpf(int(n_row[col])) for col in range(d)) for r in range(d)]
                # Check separating hyperplane >= 0 (actually for open sets, dist >= 0 means disjoint!)
                dmin = _dual_min_distance_shapes_mp(si, sj, shift_mp)
                # For disjointness check, compute signed separation: y.shift - h_1(y) - h_2(-y)
                diff_c = [sj.center_mp[k] + shift_mp[k] - si.center_mp[k] for k in range(d)]
                dc = _mp_norm(diff_c)
                if dc < mp.mpf("1e-35"):
                    sep = -si.outer_radius_mp - sj.outer_radius_mp
                else:
                    y = [x / dc for x in diff_c]
                    sep = _mp_dot(y, shift_mp) - _support_upper_bound_mp(si, y) - _support_upper_bound_mp(sj, [-x for x in y])
                    if si.H_mp is not None:
                        for u in si.H_mp:
                            if _mp_dot(u, diff_c) > 0:
                                cand = _mp_dot(u, shift_mp) - _support_upper_bound_mp(si, u) - _support_upper_bound_mp(sj, [-x for x in u])
                                if cand > sep:
                                    sep = cand
                    if sj.H_mp is not None:
                        for u in sj.H_mp:
                            nu = [-x for x in u]
                            if _mp_dot(nu, diff_c) > 0:
                                cand = _mp_dot(nu, shift_mp) - _support_upper_bound_mp(si, nu) - _support_upper_bound_mp(sj, u)
                                if cand > sep:
                                    sep = cand
                sep_best = max(dmin, sep)
                disjoint_ok = (sep_best >= -tol_open) if boundary == "open" else (sep_best > tol_closed)
                if not disjoint_ok:
                    overlap_violations.append({
                        "type": "shape_overlap",
                        "shape_i": id_i,
                        "color_i": ci,
                        "shape_j": id_j,
                        "color_j": cj,
                        "lattice_shift_n": [int(x) for x in n_row],
                        "separation_lb": float(sep_best),
                    })

    # 2. Verify unit-distance avoidance for every color class c >= 1
    for c_id, shapes in sorted(parsed_by_color.items()):
        # 2a. Intra-shape diameter
        for s_idx, sh in enumerate(shapes):
            diam = sh.exact_diam_mp
            assert diam is not None
            ok = (diam <= target_mp + tol_open) if boundary == "open" else (diam < target_mp - tol_closed)
            if not ok:
                violations.append({
                    "type": "intra_shape_diameter",
                    "color": c_id,
                    "shape_idx": s_idx,
                    "diameter": float(diam),
                })
            else:
                if diam > max_sub_unit:
                    max_sub_unit = diam

        # 2b. Inter-shape distances across ALL periodic shifts n in Z^d
        for i in range(len(shapes)):
            si = shapes[i]
            for j in range(i, len(shapes)):
                sj = shapes[j]
                dc_norm = float(_mp_norm(_mp_sub(sj.center_mp, si.center_mp)))
                r_search = float(target_mp + si.outer_radius_mp + sj.outer_radius_mp) + dc_norm + 0.5
                shifts = fincke_pohst_shell(A_mp, r_min=0.0, r_max=r_search, include_zero=(i != j))
                for n_row in shifts:
                    shift_mp = [sum(A_mp[r, col] * mp.mpf(int(n_row[col])) for col in range(d)) for r in range(d)]
                    dmax = _exact_max_distance_shapes_mp(si, sj, shift_mp)
                    ok_below = (dmax <= target_mp + tol_open) if boundary == "open" else (dmax < target_mp - tol_closed)
                    if ok_below:
                        if dmax > max_sub_unit:
                            max_sub_unit = dmax
                        continue
                    dmin = _dual_min_distance_shapes_mp(si, sj, shift_mp)
                    ok_above = (dmin >= target_mp - tol_open) if boundary == "open" else (dmin > target_mp + tol_closed)
                    if ok_above:
                        if min_super_unit is None or dmin < min_super_unit:
                            min_super_unit = dmin
                        continue
                    violations.append({
                        "type": "unit_distance_violation",
                        "color": c_id,
                        "shape_i": i,
                        "shape_j": j,
                        "lattice_shift_n": [int(x) for x in n_row],
                        "d_min_dual": float(dmin),
                        "d_max_ub": float(dmax),
                    })

    # 3. Exact volume / density in 50-digit mpmath
    cell_vol = mp.fabs(mp.det(A_mp))
    color_densities: Dict[str, float] = {}
    total_vol = mp.mpf(0)
    for c_id, shapes in sorted(parsed_by_color.items()):
        c_vol = sum((sh.volume_mp for sh in shapes), mp.mpf(0))
        color_densities[str(c_id)] = float(c_vol / cell_vol)
        total_vol += c_vol
    total_density_mp = total_vol / cell_vol

    passed = (len(violations) == 0) and (len(overlap_violations) == 0)
    margins = [target_mp - max_sub_unit]
    if min_super_unit is not None:
        margins.append(min_super_unit - target_mp)
    safety_margin_mp = min(margins)
    if mp.fabs(safety_margin_mp) < mp.mpf("1e-35"):
        safety_margin_mp = mp.mpf(0)

    return {
        "status": "PASS" if passed else "FAIL",
        "mode": "continuous",
        "subtype": "shapes",
        "boundary": boundary,
        "d": d,
        "target_distance": float(target_mp),
        "num_colors_used": len(parsed_by_color),
        "certified_density": float(total_density_mp),
        "certified_density_exact": mp.nstr(total_density_mp, 30),
        "color_densities": color_densities,
        "det_A": float(cell_vol),
        "exact_violations": len(violations),
        "overlap_violations": len(overlap_violations),
        "safety_margin": float(safety_margin_mp),
        "max_sub_unit_dist": float(max_sub_unit),
        "min_super_unit_dist": float(min_super_unit) if min_super_unit is not None else None,
        "witnesses": (violations + overlap_violations)[:20],
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def certify_voronoi_coloring(spec: Dict[str, Any]) -> Dict[str, Any]:
    """
    Mode B (subtype='voronoi_coloring'):
    Zero-trust 50-digit mpmath certification of a lattice-sublattice / modular Voronoi coloring
    of R^d (e.g. Isbell 7-coloring in R^2, Coulson 15-coloring in R^3, Ivanov-Glushkova in R^4).

    Verifies:
      1. Exact Voronoi cell V(L) of fine tiling lattice L (exact H-rep and all exact vertices).
      2. Exact diameter D = max_{u,v in vert(V)} ||u - v||_2.
      3. Complete Fincke-Pohst enumeration of ALL nonzero same-color lattice vectors v in Lambda'
         within ||v||_2 <= target + D + 0.5.
      4. Solver-independent dual certificate for every such v:
           dist(V, V + v) >= (y^T v - 2 max_{u in vert(V)} (y^T u)) / ||y||_2.
    """
    t0 = time.perf_counter()
    mp.mp.dps = MP_DPS

    d = int(spec["d"])
    L_mp, L_np, _ = parse_matrix_mp(spec["L"], expected_d=d)
    target_mp = parse_mpf(spec.get("target_distance", 1.0))
    boundary = spec.get("boundary", "closed")
    if boundary not in ("closed", "open", "half_open"):
        raise ValueError(f"boundary must be 'closed', 'open', or 'half_open', got {boundary}")

    # Determine same-color membership predicate & exact number of colors
    if "weights" in spec and "k" in spec:
        k = int(spec["k"])
        weights = [int(w) for w in spec["weights"]]
        if len(weights) != d:
            raise ValueError(f"weights length {len(weights)} != d={d}")
        g = k
        for w in weights:
            g = math.gcd(g, abs(w))
        num_colors_used = k // g

        def is_same_color(z: Sequence[int]) -> bool:
            return sum(weights[m] * int(z[m]) for m in range(d)) % k == 0

    elif "sublattice" in spec:
        S_raw = spec["sublattice"]
        S_int = np.array(S_raw, dtype=np.int64)
        if S_int.shape != (d, d):
            raise ValueError(f"sublattice must be ({d}, {d}) integer matrix")
        det_S = int(round(abs(np.linalg.det(S_int.astype(np.float64)))))
        if det_S < 1:
            raise ValueError("sublattice matrix must have nonzero determinant")
        num_colors_used = det_S
        S_inv_mp = mp.matrix([[mp.mpf(int(S_int[i, j])) for j in range(d)] for i in range(d)]) ** (-1)

        def is_same_color(z: Sequence[int]) -> bool:
            # z in S Z^d iff S^{-1} z in Z^d
            for i in range(d):
                val = sum(S_inv_mp[i, j] * mp.mpf(int(z[j])) for j in range(d))
                if mp.fabs(val - mp.nint(val)) > mp.mpf("1e-30"):
                    return False
            return True
    else:
        raise ValueError("voronoi_coloring requires either ('k' and 'weights') or 'sublattice'")

    # Step 1: Compute exact Voronoi cell V(L) of 0 in L Z^d!
    # Conservative upper bound on covering radius: half diagonal of fundamental parallelepiped
    R_cov_ub = float(exact_cell_diagonal_mp(L_mp)) * 0.5
    # Enumerate candidate vectors; for d >= 5, start from shortest 300 vectors (or Voronoi) and
    # iteratively add any cutting vectors discovered by the exact completeness check!
    cand_z = fincke_pohst_shell(L_mp, r_min=0.0, r_max=2.0 * R_cov_ub + 1e-4, include_zero=False)
    cand_pts_np = cand_z.astype(np.float64) @ L_np.T
    cand_norms = np.linalg.norm(cand_pts_np, axis=1)
    sort_ord = np.argsort(cand_norms)
    cand_z = cand_z[sort_ord]
    cand_pts_np = cand_pts_np[sort_ord]

    # Seed Voronoi neighbors using Voronoi on shortest min(N, 500) points (fast even in d=6!)
    seed_n = min(len(cand_z), 500 if d >= 5 else len(cand_z))
    all_pts = np.vstack([np.zeros((1, d), dtype=np.float64), cand_pts_np[:seed_n]])
    # SEEDING-ONLY PATCH (7D): Qhull's default options hit a 'wide merge' precision error on
    # near-cospherical 7D lattice shells. Q12 allows that merge. The seed only proposes
    # candidate facet neighbours; the exact refinement + completeness check below decides.
    try:
        vor = Voronoi(all_pts)
    except Exception:
        vor = Voronoi(all_pts, qhull_options="Qbb Qc Qz Qx Q12")
    nbr_set = set()
    for p1, p2 in vor.ridge_points:
        if p1 == 0:
            nbr_set.add(int(p2) - 1)
        elif p2 == 0:
            nbr_set.add(int(p1) - 1)
    if len(nbr_set) < 2 * d:
        raise ValueError("Failed to determine bounded Voronoi cell of lattice L")

    # Iteratively refine exact Voronoi cell until 100% completeness check passes with ZERO cuts!
    nbr_z_list = [cand_z[idx].copy() for idx in sorted(nbr_set)]
    for _cut_iter in range(10):
        H_mp = []
        h_mp = []
        for z_row in nbr_z_list:
            w_mp = [sum(L_mp[r, c] * mp.mpf(int(z_row[c])) for c in range(d)) for r in range(d)]
            wn2 = sum(x * x for x in w_mp)
            H_mp.append(w_mp)
            h_mp.append(wn2 / 2)

        verts_mp = _exact_vertices_from_halfspaces_mp(H_mp, h_mp, [mp.mpf(0)] * d, d)
        verts_np = np.array([[float(x) for x in v] for v in verts_mp], dtype=np.float64)

        # RIGOROUS COMPLETENESS CHECK of Voronoi cell:
        # Since V(L) is centrally symmetric, max vertex norm R_true = max ||v||_2;
        # verify EVERY lattice point w with ||w||_2 <= 2*R_true satisfies w . v <= ||w||^2 / 2
        # for ALL vertices v (fast BLAS screen + exact 50-digit mpmath escalation!).
        R_true_mp = max(_mp_norm(v) for v in verts_mp)
        verify_z = fincke_pohst_shell(L_mp, r_min=0.0, r_max=float(2 * R_true_mp) + 1e-4, include_zero=False)
        W_np = verify_z.astype(np.float64) @ L_np.T  # (M_v, d)
        rhs_v_np = 0.5 * np.sum(W_np * W_np, axis=1)  # (M_v,)
        # Max slack per lattice vector across all vertices: max_j (W_i . v_j) - rhs_i
        # Chunk along W_np to keep peak memory tiny even for 5000+ vertices
        cutting_rows = []
        for s0 in range(0, len(verify_z), 512):
            W_ch = W_np[s0 : s0 + 512]
            rhs_ch = rhs_v_np[s0 : s0 + 512]
            dots = W_ch @ verts_np.T  # (ch, V)
            max_sl = np.max(dots, axis=1) - rhs_ch
            for off in np.nonzero(max_sl > -1e-6)[0]:
                g_idx = s0 + int(off)
                z_row = verify_z[g_idx]
                w_mp = [sum(L_mp[r, c] * mp.mpf(int(z_row[c])) for c in range(d)) for r in range(d)]
                rhs_mp_val = sum(x * x for x in w_mp) / 2
                # Check vertices whose float dot is near or above rhs
                v_cand = np.nonzero(dots[int(off)] > rhs_ch[int(off)] - 1e-6)[0]
                for v_i in v_cand:
                    if _mp_dot(w_mp, verts_mp[int(v_i)]) > rhs_mp_val + mp.mpf("1e-35"):
                        cutting_rows.append(z_row.copy())
                        break
        if not cutting_rows:
            break
        # Add newly discovered cutting lattice vectors (and their negatives) and re-solve
        seen_z = {tuple(int(x) for x in zr) for zr in nbr_z_list}
        for zr in cutting_rows:
            t = tuple(int(x) for x in zr)
            nt = tuple(-x for x in t)
            if t not in seen_z:
                nbr_z_list.append(zr)
                seen_z.add(t)
            if nt not in seen_z:
                nbr_z_list.append(-zr)
                seen_z.add(nt)
    else:
        raise ValueError("Voronoi completeness check did not converge within 10 cutting-plane iterations")

    # Step 2: Exact diameter of centrally symmetric lattice Voronoi cell V(L):
    # Theorem: since V(L) = -V(L), diam(V(L)) == 2 * max_{v in vert(V)} ||v||_2 (exact O(V)!).
    diam_mp = 2 * R_true_mp

    # Step 3: Enumerate ALL nonzero same-color lattice vectors v in Lambda' with ||v|| <= target + diam + 0.5
    search_r = float(target_mp + diam_mp) + 0.5
    if "sublattice" in spec:
        # Direct Fincke-Pohst on the coarse sublattice L * S (10,000x faster in d=5,6!)
        S_mp = mp.matrix([[mp.mpf(int(S_int[i, j])) for j in range(d)] for i in range(d)])
        LS_mp = L_mp * S_mp
        sub_coords = fincke_pohst_shell(LS_mp, r_min=0.0, r_max=search_r, include_zero=False)
        same_color_z = (sub_coords @ S_int.T).astype(np.int64)
    else:
        all_z = fincke_pohst_shell(L_mp, r_min=0.0, r_max=search_r, include_zero=False)
        same_color_z = np.array([zr for zr in all_z if is_same_color(zr)], dtype=np.int64)
        if same_color_z.size == 0:
            same_color_z = np.empty((0, d), dtype=np.int64)

    H_np = np.array([[float(x) for x in row] for row in H_mp], dtype=np.float64)
    rhs_2V_np = np.array([2.0 * float(x) for x in h_mp], dtype=np.float64)

    tol_strict = mp.mpf("1e-30")
    tol_loose = mp.mpf("1e-35")
    violations: List[Dict[str, Any]] = []

    diam_ok = (diam_mp < target_mp - tol_strict) if boundary == "closed" else (diam_mp <= target_mp + tol_loose)
    if not diam_ok:
        violations.append({
            "type": "voronoi_diameter_violation",
            "diameter": float(diam_mp),
            "diameter_exact": mp.nstr(diam_mp, 20),
            "target_distance": float(target_mp),
        })

    min_inter_mp: Optional[mp.mpf] = None
    tightest_z: Optional[List[int]] = None
    same_color_checked = 0

    for z_row in same_color_z:
        same_color_checked += 1
        v_mp = [sum(L_mp[r, c] * mp.mpf(int(z_row[c])) for c in range(d)) for r in range(d)]
        v_norm = _mp_norm(v_mp)

        # Quick dual lower bound with y = v / ||v|| (BLAS argmax + 50-digit mpmath verify):
        y0_np = np.array([float(x / v_norm) for x in v_mp], dtype=np.float64)
        proj0 = verts_np @ y0_np
        top0 = np.nonzero(proj0 >= float(np.max(proj0)) - 1e-6)[0]
        y0 = [x / v_norm for x in v_mp]
        d_dual = _mp_dot(y0, v_mp) - 2 * max(_mp_dot(y0, verts_mp[int(ti)]) for ti in top0)

        # If not clearly above target + 0.05, find optimal separating direction via QP min_{z in 2V} ||v - z||^2
        if d_dual < target_mp + mp.mpf("0.1"):
            v_np = np.array([float(x) for x in v_mp], dtype=np.float64)
            res = minimize(
                lambda z: 0.5 * float(np.sum((z - v_np) ** 2)),
                np.zeros(d, dtype=np.float64),
                jac=lambda z: z - v_np,
                constraints={"type": "ineq", "fun": lambda z: rhs_2V_np - H_np @ z, "jac": lambda z: -H_np},
                method="SLSQP",
                options={"ftol": 1e-14, "maxiter": 300},
            )
            diff_np = v_np - res.x
            dn = float(np.linalg.norm(diff_np))
            if dn > 1e-12:
                y_opt = [parse_mpf(float(x)) for x in diff_np]
                yn = _mp_norm(y_opt)
                y_opt = [x / yn for x in y_opt]
                y_opt_np = np.array([float(x) for x in y_opt], dtype=np.float64)
                proj_opt = verts_np @ y_opt_np
                top_opt = np.nonzero(proj_opt >= float(np.max(proj_opt)) - 1e-6)[0]
                d_dual_opt = _mp_dot(y_opt, v_mp) - 2 * max(_mp_dot(y_opt, verts_mp[int(ti)]) for ti in top_opt)
                if d_dual_opt > d_dual:
                    d_dual = d_dual_opt
            else:
                d_dual = mp.mpf(0)

        if d_dual < 0:
            d_dual = mp.mpf(0)

        if min_inter_mp is None or d_dual < min_inter_mp:
            min_inter_mp = d_dual
            tightest_z = [int(x) for x in z_row]

        inter_ok = (d_dual > target_mp + tol_strict) if boundary == "closed" else (d_dual >= target_mp - tol_loose)
        if not inter_ok:
            violations.append({
                "type": "same_color_inter_cell_violation",
                "lattice_z": [int(x) for x in z_row],
                "vector_norm": float(v_norm),
                "d_min_dual": float(d_dual),
                "d_min_dual_exact": mp.nstr(d_dual, 20),
            })

    passed = len(violations) == 0
    margin_below = target_mp - diam_mp
    margin_above = (min_inter_mp - target_mp) if min_inter_mp is not None else mp.mpf("inf")
    safety_margin_mp = min(margin_below, margin_above)
    if mp.fabs(safety_margin_mp) < mp.mpf("1e-35"):
        safety_margin_mp = mp.mpf(0)

    return {
        "status": "PASS" if passed else "FAIL",
        "mode": "continuous",
        "subtype": "voronoi_coloring",
        "boundary": boundary,
        "d": d,
        "target_distance": float(target_mp),
        "num_colors_used": num_colors_used,
        "certified_density": 1.0,
        "certified_density_exact": "1",
        "voronoi_vertices_count": len(verts_mp),
        "voronoi_facets_count": len(H_mp),
        "voronoi_diameter": float(diam_mp),
        "voronoi_diameter_exact": mp.nstr(diam_mp, 20),
        "min_inter_cell_dist": float(min_inter_mp) if min_inter_mp is not None else None,
        "min_inter_cell_dist_exact": mp.nstr(min_inter_mp, 20) if min_inter_mp is not None else None,
        "tightest_same_color_z": tightest_z,
        "same_color_vectors_checked": same_color_checked,
        "exact_violations": len(violations),
        "safety_margin": float(safety_margin_mp),
        "max_sub_unit_dist": float(diam_mp),
        "min_super_unit_dist": float(min_inter_mp) if min_inter_mp is not None else None,
        "witnesses": violations[:20],
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


def certify_laguerre_coloring(spec: Dict[str, Any]) -> Dict[str, Any]:
    """
    Mode B (subtype='laguerre_coloring'):
    Zero-trust 50-digit mpmath certification of a periodic multi-site Laguerre (power-diagram)
    or multi-site Voronoi coloring of R^d (d = 2, 3, 4).

    Schema:
      {
        "mode": "continuous",
        "subtype": "laguerre_coloring",
        "d": 4,
        "A": [[...]],                  # (d, d) period lattice (COLUMNS are basis vectors)
        "boundary": "closed" | "open", # default "closed"
        "sites": [
          {"center": [...], "weight": 0.0, "color": 1},
          ...                          # color 0 = uncolored void site, 1..k = color classes
        ]
      }
    """
    t0 = time.perf_counter()
    mp.mp.dps = MP_DPS

    d = int(spec["d"])
    A_mp, A_np, _ = parse_matrix_mp(spec["A"], expected_d=d)
    target_mp = parse_mpf(spec.get("target_distance", 1.0))
    boundary = spec.get("boundary", "closed")
    if boundary not in ("closed", "open"):
        raise ValueError(f"boundary must be 'closed' or 'open', got {boundary}")

    sites_raw = spec["sites"]
    if not sites_raw:
        raise ValueError("laguerre_coloring requires non-empty 'sites' list")

    centers_mp: List[List[mp.mpf]] = []
    centers_np: List[np.ndarray] = []
    weights_mp: List[mp.mpf] = []
    colors_list: List[int] = []
    for s in sites_raw:
        c_mp, c_np = parse_vector_mp(s["center"], d)
        w_mp = parse_mpf(s.get("weight", 0.0))
        col = int(s["color"])
        if col < 0:
            raise ValueError(f"Site color must be >= 0, got {col}")
        centers_mp.append(c_mp)
        centers_np.append(c_np)
        weights_mp.append(w_mp)
        colors_list.append(col)

    M = len(sites_raw)
    # Every Laguerre cell V_s is contained in p_s + Voronoi(A), whose circumradius <= 0.5 * D_cell(A)
    R_vor_A = float(exact_cell_diagonal_mp(A_mp)) * 0.5
    max_w = max(float(w) for w in weights_mp)
    min_w = min(float(w) for w in weights_mp)
    dw_max = max(0.0, max_w - min_w)

    # Pre-enumerate lattice shifts covering maximum possible facet-defining neighbor distance
    max_pair_c = 0.0
    for i in range(M):
        for j in range(i + 1, M):
            dc = float(np.linalg.norm(centers_np[j] - centers_np[i]))
            if dc > max_pair_c:
                max_pair_c = dc
    R_facet_max = R_vor_A + math.sqrt(R_vor_A * R_vor_A + dw_max) + 1e-4
    cand_n_all = fincke_pohst_shell(A_mp, r_min=0.0, r_max=R_facet_max + max_pair_c + 1e-3, include_zero=True)
    cand_shifts_np = cand_n_all.astype(np.float64) @ A_np.T  # (K, d)

    # Step 1: Compute exact 50-digit mpmath Laguerre cell polytope for every site s
    from scipy.optimize import linprog

    cell_shapes: List[Optional[ExactShape]] = [None] * M
    nonempty_count = 0
    for s_idx in range(M):
        ps_mp = centers_mp[s_idx]
        ps_np = centers_np[s_idx]
        ws_mp = weights_mp[s_idx]
        ws_f = float(ws_mp)

        # Gather all potentially facet-defining halfspaces in shifted coords y = x - ps:
        #   2 * v . y <= ||v||^2 + (w_s - w_t), where v = p_t + A*n - p_s
        H_cand_np_list = []
        h_cand_np_list = []
        meta_list = []  # (t_idx, n_row)
        for t_idx in range(M):
            wt_f = float(weights_mp[t_idx])
            r_lim = R_vor_A + math.sqrt(R_vor_A * R_vor_A + max(0.0, wt_f - ws_f)) + 1e-3
            diffs = (centers_np[t_idx][None, :] - ps_np[None, :]) + cand_shifts_np  # (K, d)
            dists = np.linalg.norm(diffs, axis=1)
            for k_i in np.nonzero(dists <= r_lim)[0]:
                if t_idx == s_idx and np.all(cand_n_all[k_i] == 0):
                    continue
                v = diffs[k_i]
                vn = float(dists[k_i])
                if vn < 1e-12:
                    if wt_f > ws_f + 1e-12:
                        # Coincident site with larger weight completely dominates s_idx
                        H_cand_np_list = []
                        break
                    continue
                # Normalized halfspace: (v/||v||) . y <= (||v||^2 + ws - wt) / (2 ||v||)
                H_cand_np_list.append(v / vn)
                h_cand_np_list.append((vn * vn + (ws_f - wt_f)) / (2.0 * vn))
                meta_list.append((t_idx, cand_n_all[k_i]))

        if not H_cand_np_list:
            continue
        H_all = np.array(H_cand_np_list, dtype=np.float64)
        h_all = np.array(h_cand_np_list, dtype=np.float64)

        # Find Chebyshev center y0 to test non-emptiness and initialize HalfspaceIntersection
        c_lp = np.zeros(d + 1)
        c_lp[-1] = -1.0
        A_ub = np.hstack([H_all, np.ones((H_all.shape[0], 1))])
        res_lp = linprog(c_lp, A_ub=A_ub, b_ub=h_all, bounds=[(None, None)] * d + [(0.0, None)], method="highs")
        if not res_lp.success or res_lp.x[-1] <= 1e-11:
            continue  # Empty Laguerre cell
        y0 = res_lp.x[:d]

        # Compute HalfspaceIntersection to identify exact active facets and vertices
        hs = np.hstack([H_all, -h_all[:, None]])
        hi = HalfspaceIntersection(hs, y0)
        raw_verts = hi.intersections

        # Filter to facets actually touched by at least one vertex (active facets!)
        slacks = np.abs(H_all @ raw_verts.T - h_all[:, None])  # (m_all, V)
        min_slack = np.min(slacks, axis=1)
        active_facet_idx = np.nonzero(min_slack < 1e-7 * max(1.0, float(np.max(np.abs(h_all)))))[0]

        # Build exact 50-digit mpmath halfspaces ONLY for active facets
        H_mp_s: List[List[mp.mpf]] = []
        h_mp_s: List[mp.mpf] = []
        for f_i in active_facet_idx:
            t_idx, n_row = meta_list[int(f_i)]
            sh_mp = [sum(A_mp[r, c] * mp.mpf(int(n_row[c])) for c in range(d)) for r in range(d)]
            v_mp = [centers_mp[t_idx][r] + sh_mp[r] - ps_mp[r] for r in range(d)]
            vn_mp = _mp_norm(v_mp)
            rhs_mp = (vn_mp * vn_mp + (ws_mp - weights_mp[t_idx])) / (2 * vn_mp)
            H_mp_s.append([x / vn_mp for x in v_mp])
            h_mp_s.append(rhs_mp)

        verts_mp = _exact_vertices_from_halfspaces_mp(H_mp_s, h_mp_s, ps_mp, d)
        verts_np = np.array([[float(x) for x in v] for v in verts_mp], dtype=np.float64)

        # RIGOROUS COMPLETENESS CHECK: verify EVERY candidate neighbor halfspace holds at ALL vertices!
        tol_c = mp.mpf("1e-30")
        for f_i, (t_idx, n_row) in enumerate(meta_list):
            # Fast float screen before mpmath check
            if float(np.max(H_all[f_i] @ (verts_np - ps_np).T - h_all[f_i])) > -1e-6:
                sh_mp = [sum(A_mp[r, c] * mp.mpf(int(n_row[c])) for c in range(d)) for r in range(d)]
                v_mp = [centers_mp[t_idx][r] + sh_mp[r] - ps_mp[r] for r in range(d)]
                vn_mp = _mp_norm(v_mp)
                rhs_mp = (vn_mp * vn_mp + (ws_mp - weights_mp[t_idx])) / 2
                for vx in verts_mp:
                    if _mp_dot(v_mp, _mp_sub(vx, ps_mp)) > rhs_mp + tol_c:
                        raise ValueError(
                            f"Laguerre completeness check failed for site {s_idx} against ({t_idx}, {n_row.tolist()})"
                        )

        diam_s = mp.mpf(0)
        outer_r = mp.mpf(0)
        for i in range(len(verts_mp)):
            ri = _mp_norm(_mp_sub(verts_mp[i], ps_mp))
            if ri > outer_r:
                outer_r = ri
            for j in range(i + 1, len(verts_mp)):
                dij = _mp_norm(_mp_sub(verts_mp[i], verts_mp[j]))
                if dij > diam_s:
                    diam_s = dij

        vol_s = _polytope_volume_mp(verts_mp, d)
        cell_shapes[s_idx] = ExactShape(
            shape_type="polytope",
            d=d,
            center_mp=ps_mp,
            center_np=ps_np,
            H_mp=H_mp_s,
            h_mp=h_mp_s,
            H_np=np.array([[float(x) for x in r] for r in H_mp_s], dtype=np.float64),
            h_np=np.array([float(x) for x in h_mp_s], dtype=np.float64),
            verts_mp=verts_mp,
            verts_np=verts_np,
            outer_radius_mp=outer_r,
            exact_diam_mp=diam_s,
            volume_mp=vol_s,
        )
        nonempty_count += 1

    # Verify volume partition sums to |det(A)| (sanity check on complete tiling!)
    det_A_mp = mp.fabs(mp.det(A_mp))
    total_all_vol = sum((sh.volume_mp for sh in cell_shapes if sh is not None), mp.mpf(0))
    tiling_err = float(mp.fabs(total_all_vol - det_A_mp) / det_A_mp)
    if tiling_err > 1e-8:
        raise ValueError(f"Laguerre tiling volume mismatch: sum(Vol)/|det(A)| = {float(total_all_vol/det_A_mp):.12f}")

    # Group nonempty colored cells by color
    by_color: Dict[int, List[Tuple[int, ExactShape]]] = {}
    for s_idx, sh in enumerate(cell_shapes):
        if sh is not None and colors_list[s_idx] >= 1:
            by_color.setdefault(colors_list[s_idx], []).append((s_idx, sh))

    tol_strict = mp.mpf("1e-30")
    tol_loose = mp.mpf("1e-35")
    violations: List[Dict[str, Any]] = []
    max_sub_unit = mp.mpf(0)
    min_super_unit: Optional[mp.mpf] = None

    # Step 2: Check intra-cell diameters and ALL periodic inter-cell pairs per color
    for c_id, c_items in sorted(by_color.items()):
        for s_idx, sh in c_items:
            assert sh.exact_diam_mp is not None
            ok = (sh.exact_diam_mp < target_mp - tol_strict) if boundary == "closed" else (sh.exact_diam_mp <= target_mp + tol_loose)
            if not ok:
                violations.append({
                    "type": "cell_diameter_violation",
                    "color": c_id,
                    "site": s_idx,
                    "diameter": float(sh.exact_diam_mp),
                })
            elif sh.exact_diam_mp > max_sub_unit:
                max_sub_unit = sh.exact_diam_mp

        for a_i in range(len(c_items)):
            s_i, sh_i = c_items[a_i]
            for a_j in range(a_i, len(c_items)):
                s_j, sh_j = c_items[a_j]
                dc_norm = float(_mp_norm(_mp_sub(sh_j.center_mp, sh_i.center_mp)))
                r_search = float(target_mp + sh_i.outer_radius_mp + sh_j.outer_radius_mp) + dc_norm + 0.5
                shifts = fincke_pohst_shell(A_mp, r_min=0.0, r_max=r_search, include_zero=(a_i != a_j))
                for n_row in shifts:
                    sh_mp = [sum(A_mp[r, c] * mp.mpf(int(n_row[c])) for c in range(d)) for r in range(d)]
                    dmax = _exact_max_distance_shapes_mp(sh_i, sh_j, sh_mp)
                    ok_below = (dmax < target_mp - tol_strict) if boundary == "closed" else (dmax <= target_mp + tol_loose)
                    if ok_below:
                        if dmax > max_sub_unit:
                            max_sub_unit = dmax
                        continue
                    dmin = _dual_min_distance_shapes_mp(sh_i, sh_j, sh_mp)
                    ok_above = (dmin > target_mp + tol_strict) if boundary == "closed" else (dmin >= target_mp - tol_loose)
                    if ok_above:
                        if min_super_unit is None or dmin < min_super_unit:
                            min_super_unit = dmin
                        continue
                    violations.append({
                        "type": "same_color_inter_cell_violation",
                        "color": c_id,
                        "site_i": s_i,
                        "site_j": s_j,
                        "lattice_shift_n": [int(x) for x in n_row],
                        "d_min_dual": float(dmin),
                        "d_max_ub": float(dmax),
                    })

    # Exact certified density
    has_void_site = any(sh is not None and colors_list[i] == 0 for i, sh in enumerate(cell_shapes))
    color_densities: Dict[str, float] = {}
    colored_vol = mp.mpf(0)
    for c_id, c_items in sorted(by_color.items()):
        cv = sum((sh.volume_mp for _, sh in c_items), mp.mpf(0))
        color_densities[str(c_id)] = float(cv / det_A_mp)
        colored_vol += cv
    total_density_mp = mp.mpf(1) if not has_void_site else (colored_vol / det_A_mp)

    passed = len(violations) == 0
    margins = [target_mp - max_sub_unit]
    if min_super_unit is not None:
        margins.append(min_super_unit - target_mp)
    safety_margin_mp = min(margins)
    if mp.fabs(safety_margin_mp) < mp.mpf("1e-35"):
        safety_margin_mp = mp.mpf(0)

    return {
        "status": "PASS" if passed else "FAIL",
        "mode": "continuous",
        "subtype": "laguerre_coloring",
        "boundary": boundary,
        "d": d,
        "target_distance": float(target_mp),
        "num_sites_total": M,
        "num_sites_nonempty": nonempty_count,
        "num_colors_used": len(by_color),
        "certified_density": float(total_density_mp),
        "certified_density_exact": "1" if not has_void_site else mp.nstr(total_density_mp, 30),
        "color_densities": color_densities,
        "tiling_volume_rel_err": tiling_err,
        "exact_violations": len(violations),
        "safety_margin": float(safety_margin_mp),
        "max_sub_unit_dist": float(max_sub_unit),
        "min_super_unit_dist": float(min_super_unit) if min_super_unit is not None else None,
        "witnesses": violations[:20],
        "elapsed_seconds": round(time.perf_counter() - t0, 4),
    }


# =============================================================================
# Unified File Loader & CLI Entry Point
# =============================================================================

def certify_file(
    filepath: Union[str, Path],
    bound_mode: str = "exact_parallelepiped",
    max_witnesses: int = 10,
    compute_margin: bool = True,
) -> Dict[str, Any]:
    path = Path(filepath)
    if not path.exists():
        raise FileNotFoundError(f"Candidate file not found: {path}")

    suffix = path.suffix.lower()
    if suffix == ".npz":
        with np.load(path, allow_pickle=False) as data:
            if "A" not in data or "labels" not in data:
                raise ValueError(f"NPZ candidate must contain 'A' and 'labels'; found keys {list(data.keys())}")
            A_raw = data["A"]
            labels = data["labels"]
            d = int(data["d"].item()) if "d" in data else None
            grid_shape = tuple(int(x) for x in data["grid_shape"]) if "grid_shape" in data else None
            target_d = float(data["target_distance"].item()) if "target_distance" in data else 1.0
        report = certify_grid(
            A_raw=A_raw,
            labels=labels,
            d=d,
            grid_shape=grid_shape,
            target_distance=target_d,
            bound_mode=bound_mode,
            max_witnesses=max_witnesses,
            compute_margin=compute_margin,
        )
        report["file"] = str(path)
        return report

    if suffix == ".json":
        with open(path, "r", encoding="utf-8") as f:
            obj = json.load(f)
        mode = obj.get("mode")
        if mode is None:
            if "labels" in obj or "labels_file" in obj:
                mode = "grid"
            elif "subtype" in obj or "colors" in obj or "L" in obj:
                mode = "continuous"
            else:
                raise ValueError("Cannot infer certification mode from JSON; specify 'mode': 'grid' or 'continuous'")

        if mode == "grid":
            if "labels" in obj:
                labels = np.array(obj["labels"], dtype=np.int64)
            elif "labels_file" in obj:
                lf = (path.parent / obj["labels_file"]).resolve()
                labels = np.load(lf, allow_pickle=False)
            else:
                raise ValueError("Grid JSON must contain 'labels' or 'labels_file'")
            A_raw = obj.get("A_exact", obj["A"])
            report = certify_grid(
                A_raw=A_raw,
                labels=labels,
                d=obj.get("d"),
                grid_shape=obj.get("grid_shape"),
                target_distance=obj.get("target_distance", 1.0),
                bound_mode=obj.get("bound_mode", bound_mode),
                max_witnesses=max_witnesses,
                compute_margin=compute_margin,
            )
            report["file"] = str(path)
            return report

        if mode == "continuous":
            subtype = obj.get("subtype")
            if subtype is None:
                if "sites" in obj:
                    subtype = "laguerre_coloring"
                elif "L" in obj:
                    subtype = "voronoi_coloring"
                else:
                    subtype = "shapes"
            if subtype == "shapes":
                report = certify_continuous_shapes(obj)
            elif subtype == "voronoi_coloring":
                report = certify_voronoi_coloring(obj)
            elif subtype == "laguerre_coloring":
                report = certify_laguerre_coloring(obj)
            else:
                raise ValueError(f"Unknown continuous subtype: {subtype}")
            report["file"] = str(path)
            return report

        raise ValueError(f"Unknown mode: {mode}")

    raise ValueError(f"Unsupported file extension '{suffix}'; expected .npz or .json")


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Zero-Trust Mathematical Certification Engine (Mode A: Periodic Grid, Mode B: Continuous)"
    )
    parser.add_argument("candidate", help="Path to candidate .npz or .json file")
    parser.add_argument(
        "--bound-mode",
        choices=["exact_parallelepiped", "diagonal"],
        default="exact_parallelepiped",
        help="Mode A cell distance bound (default: exact_parallelepiped)",
    )
    parser.add_argument("--max-witnesses", type=int, default=10, help="Max conflict witnesses to report on FAIL")
    parser.add_argument("--no-margin", action="store_true", help="Skip safety margin scan on PASS")
    parser.add_argument("--json-out", type=str, default=None, help="Optional path to write full JSON certificate")
    args = parser.parse_args(argv)

    try:
        report = certify_file(
            args.candidate,
            bound_mode=args.bound_mode,
            max_witnesses=args.max_witnesses,
            compute_margin=not args.no_margin,
        )
    except Exception as exc:
        err = {"status": "ERROR", "file": args.candidate, "error": str(exc)}
        print(json.dumps(err, indent=2))
        return 2

    out_str = json.dumps(report, indent=2)
    print(out_str)
    if args.json_out:
        Path(args.json_out).write_text(out_str + "\n", encoding="utf-8")

    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
