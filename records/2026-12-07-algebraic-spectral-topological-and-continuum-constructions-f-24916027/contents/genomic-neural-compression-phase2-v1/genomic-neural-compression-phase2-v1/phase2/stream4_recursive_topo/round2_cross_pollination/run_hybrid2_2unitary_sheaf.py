#!/usr/bin/env python3
"""Phase 2 Round 2 — Cross-Stream Hybrid 2:
W_{2,m} 2-Unitary Real Hadamard Restriction Maps in Cayley-Dirac Cellular Sheaves.

Fuses:
  - Stream 2 Theorem 3B (F_{2^m} real Hadamard 2-unitary W_{2,m}, AME(4, 2^m)),
  - Stream 1 Core-Lean 4 CayleyDiracConservation (skew-symmetric D_F -> exact orthogonal U_Cay),
  - Stream 4 Discrete Curved Cellular Sheaf Cohomology & Propagator.

Proves and verifies:
  (H2-A) Generalized 4-parameter F_{2^m} 2-unitary family W_{2,m}(a,b,c,d) with exact
         cardinality |W_{2,m}| = (q-1)(q-2)(q^2+1) (q=2^m: 0 for m=1, 102 for m=2, 2730 for m=3).
  (H2-B) Un-twisted Flat-Section Obstruction: all 102 un-twisted W_{2,2}(a,b,c,d) share an exact
         +1 eigenvector v_fix = normalize(e_0 + (-1)^Tr(x0*x1)/4), forcing h^0(F) >= 1 and
         lambda_min(L_F) = 0 on any connected graph; 8-bit local leg-sign twists D1 kron D2
         preserve exact 2-unitarity (S_Re = S_PT = 4.0000 b) while opening lambda_min(L_F) > 0.
  (H2-C) 1-Hop Exact Maximal Stalk Scrambling Separation: W_{2,2} maps every basis product state
         e_i kron e_j to exact maximal stalk entanglement S_stalk = 2.0000 b vs Haar_O16 (1.247 b),
         Hartley_16 (0.403 b), Walsh_16 (0.000 b), and complex DFT_16 (0.000 b).
  (H2-D) Curved Mobius-Ladder Sheaf (V=8, E=12, beta_1=5, d=16) comparison across 6 restriction
         families, verifying exact Cayley-Dirac energy conservation E_1024/E_0 = 1.000000 vs
         parabolic diffusion collapse, and GMDL02 clean-room subprocess verification.
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

R2_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = R2_DIR.parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import linalg as spla, stats
import torch

from harness.tasks import get_device, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)

DECODER_PATH = R2_DIR / "decoder_sheaf_2unitary.py"
DECODER_SOURCE = DECODER_PATH.read_text(encoding="utf-8")


def _load_dec():
    spec = importlib.util.spec_from_file_location("decoder_sheaf_2unitary", str(DECODER_PATH))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


DEC_2U = _load_dec()


def gf_tables(m: int, poly: int) -> tuple[np.ndarray, np.ndarray]:
    return DEC_2U._gf(m, poly)


def build_w2m_mat(M: np.ndarray, t: np.ndarray, m: int, a: int, b: int, c: int, d: int) -> np.ndarray:
    q = 1 << m
    N = q * q
    tt = t[M]
    xc, yc = np.divmod(np.arange(N), q)
    q0 = tt[xc, yc]
    f = lambda u, v: tt[u[:, None], v]
    bits = q0[:, None] ^ q0 ^ f(M[a, xc], xc) ^ f(M[b, xc], yc) ^ f(M[c, yc], xc) ^ f(M[d, yc], yc)
    return (1.0 - 2.0 * bits.astype(np.float64)) / float(q)


def build_walsh16() -> np.ndarray:
    H = np.array([[1.0]], dtype=np.float64)
    while len(H) < 16:
        H = np.block([[H, H], [H, -H]])
    return H / 4.0


def build_hartley16() -> np.ndarray:
    k = np.arange(16, dtype=np.float64)[:, None]
    j = np.arange(16, dtype=np.float64)[None, :]
    ang = 2.0 * math.pi * k * j / 16.0
    return (np.cos(ang) + np.sin(ang)) / 4.0


def build_dft16() -> np.ndarray:
    k = np.arange(16, dtype=np.float64)[:, None]
    j = np.arange(16, dtype=np.float64)[None, :]
    return np.exp(-2j * math.pi * k * j / 16.0) / 4.0


def local_sign_diag(sg: int, q: int = 4) -> np.ndarray:
    s1 = np.array([1.0 if ((sg >> k) & 1) == 0 else -1.0 for k in range(q)], dtype=np.float64)
    s2 = np.array([1.0 if ((sg >> (k + q)) & 1) == 0 else -1.0 for k in range(q)], dtype=np.float64)
    return np.kron(s1, s2)


def bipartite_op_invariants(U: np.ndarray) -> dict[str, float]:
    N = U.shape[0]
    s = int(round(math.sqrt(N)))
    assert s * s == N
    U4 = U.reshape(s, s, s, s)
    err_std = float(np.max(np.abs(U @ U.conj().T - np.eye(N))))
    res = {"std_err": float(f"{err_std:.2e}")}
    for name, perm in (("re", (0, 2, 1, 3)), ("pt", (0, 3, 1, 2))):
        M2 = U4.transpose(*perm).reshape(N, N)
        err = float(np.max(np.abs(M2 @ M2.conj().T - np.eye(N))))
        sv = np.linalg.svd(M2 / math.sqrt(float(N)), compute_uv=False)
        p = sv * sv
        p = p / max(1e-30, float(p.sum()))
        p = p[p > 1e-18]
        ent = float(-(p * np.log2(p)).sum())
        res[f"{name}_err"] = float(f"{err:.2e}")
        res[f"s_{name}_bits"] = round(ent, 6)
    return res


def stalk_ent(vec: np.ndarray, q: int = 4) -> float:
    sv = np.linalg.svd(vec.reshape(q, q), compute_uv=False)
    p = sv * sv
    s = float(p.sum())
    if s <= 1e-30:
        return 0.0
    p = p / s
    p = p[p > 1e-18]
    return float(-(p * np.log2(p)).sum())


def pack_sheaf_2u_genome(
    m: int, poly: int, nv: int, fg: int, steps: int, dt: float,
    edges: list[tuple[int, int]], abcd_list: list[tuple[int, int, int, int]], sgn_list: list[int],
) -> bytes:
    assert len(edges) == len(abcd_list) == len(sgn_list)
    buf = bytearray(b"SH2U")
    buf += struct.pack("<4B2Hf", m, poly, nv, fg, len(edges), steps, float(dt))
    for (u, v), (a, b, c, d), sg in zip(edges, abcd_list, sgn_list):
        ab = (a & 3) | ((b & 3) << 2) | ((c & 3) << 4) | ((d & 3) << 6)
        buf += struct.pack("<4B", u, v, ab, sg & 255)
    return bytes(buf)


def evaluate_curved_sheaf(
    name: str,
    edges: list[tuple[int, int]],
    cycles: list[list[tuple[int, int]]],
    path4: list[tuple[int, int]],
    Rs: list[np.ndarray],
    nv: int = 8,
    dt: float = 0.5,
    ts: tuple[int, ...] = (1, 2, 4, 8, 16, 64, 256, 1024),
) -> dict[str, Any]:
    ne, d = len(edges), Rs[0].shape[0]
    n0, n1 = nv * d, ne * d
    dl = np.zeros((n1, n0), dtype=np.float64)
    I = np.eye(d, dtype=np.float64)
    edge_map: dict[tuple[int, int], np.ndarray] = {}
    for ei, (u, v) in enumerate(edges):
        dl[ei * d : (ei + 1) * d, v * d : (v + 1) * d] = I
        dl[ei * d : (ei + 1) * d, u * d : (u + 1) * d] = -Rs[ei]
        edge_map[(u, v)] = Rs[ei]
        edge_map[(v, u)] = Rs[ei].T

    L = dl.T @ dl
    evals = np.linalg.eigvalsh(L)
    lam_min = float(max(0.0, evals[0]))
    lam_max = float(evals[-1])
    h0_dim = int(np.sum(evals < 1e-8))

    # Edge-level 2-unitarity invariants
    e_invs = [bipartite_op_invariants(R) for R in Rs]
    edge_s_re = float(np.mean([x["s_re_bits"] for x in e_invs]))
    edge_s_pt = float(np.mean([x["s_pt_bits"] for x in e_invs]))
    edge_max_2u_err = float(max(max(x["std_err"], x["re_err"], x["pt_err"]) for x in e_invs))

    # Cycle holonomy invariants across all fundamental cycles
    cyc_rows = []
    for ci, cyc in enumerate(cycles):
        H = np.eye(d, dtype=np.float64)
        for u, v in cyc:
            H = edge_map[(u, v)] @ H
        inv = bipartite_op_invariants(H)
        eigs = np.linalg.eigvals(H)
        circ_conc = float(np.abs(np.mean(eigs)))  # 0 = equidistributed, 1 = identity
        id_dist = float(np.linalg.norm(H - np.eye(d), ord="fro") / math.sqrt(float(d)))
        cyc_rows.append({
            "cycle_idx": ci,
            "length": len(cyc),
            "s_re_bits": inv["s_re_bits"],
            "s_pt_bits": inv["s_pt_bits"],
            "circ_concentration": round(circ_conc, 5),
            "norm_id_dist": round(id_dist, 5),
        })

    # Multi-hop sequential path transport of all 16 basis product states e_i kron e_j
    path_hop_ent = {}
    P_cur = np.eye(d, dtype=np.float64)
    for hop, (u, v) in enumerate(path4, start=1):
        P_cur = edge_map[(u, v)] @ P_cur
        ents = [stalk_ent(P_cur[:, col]) for col in range(d)]
        path_hop_ent[f"hop{hop}"] = {
            "mean": round(float(np.mean(ents)), 5),
            "min": round(float(np.min(ents)), 5),
            "max": round(float(np.max(ents)), 5),
        }

    # Exact discrete Cayley-Dirac propagator U_Cay vs parabolic diffusion exp(-t L_F)
    DF = np.zeros((n0 + n1, n0 + n1), dtype=np.float64)
    DF[:n0, n0:] = -dl.T
    DF[n0:, :n0] = dl
    I2 = np.eye(n0 + n1, dtype=np.float64)
    Uc = np.linalg.solve(I2 - 0.5 * dt * DF, I2 + 0.5 * dt * DF)
    uc_ortho_err = float(np.max(np.abs(Uc.T @ Uc - I2)))

    # Probe state: pure separable basis product state e_0 kron e_0 localized on vertex 0
    z0 = np.zeros(n0 + n1, dtype=np.float64)
    z0[0] = 1.0
    x0_vert = z0[:n0].copy()

    # Exact eigendecomposition of L for exact parabolic diffusion exp(-t * L) x0
    levals, levecs = np.linalg.eigh(L)
    c0_L = levecs.T @ x0_vert

    traj = {}
    for T in ts:
        Ut = np.linalg.matrix_power(Uc, T)
        zT = Ut @ z0
        e_ratio = float(np.dot(zT, zT) / np.dot(z0, z0))
        e_err = abs(e_ratio - 1.0)
        # Vertex spatial entropy & energy-weighted stalk entanglement
        v_blocks = zT[:n0].reshape(nv, 4, 4)
        v_en = np.sum(v_blocks ** 2, axis=(1, 2))
        v_tot = float(v_en.sum())
        if v_tot > 1e-15:
            pv = v_en / v_tot
            pv_nz = pv[pv > 1e-18]
            h_vert = float(-(pv_nz * np.log2(pv_nz)).sum()) / math.log2(float(nv))
            w_stalk = float(sum(float(v_en[i]) * stalk_ent(v_blocks[i]) for i in range(nv) if v_en[i] > 1e-15) / v_tot)
        else:
            h_vert, w_stalk = 0.0, 0.0

        # Exact parabolic diffusion energy retention E_par(T)/E_0 = ||exp(-T*dt*L) x0||^2
        t_phys = float(T) * dt
        par_x = levecs @ (np.exp(-t_phys * np.maximum(0.0, levals)) * c0_L)
        par_e_ratio = float(np.dot(par_x, par_x))

        traj[f"T{T}"] = {
            "cayley_energy_ratio": round(e_ratio, 10),
            "cayley_energy_err": float(f"{e_err:.2e}"),
            "parabolic_energy_ratio": float(f"{par_e_ratio:.4e}"),
            "vertex_spread_norm_H": round(h_vert, 5),
            "stalk_ent_bits": round(w_stalk, 5),
        }

    return {
        "name": name,
        "edge_s_re_bits": round(edge_s_re, 5),
        "edge_s_pt_bits": round(edge_s_pt, 5),
        "edge_max_2u_err": float(f"{edge_max_2u_err:.2e}"),
        "cycle_mean_s_re_bits": round(float(np.mean([c["s_re_bits"] for c in cyc_rows])), 5),
        "cycle_mean_s_pt_bits": round(float(np.mean([c["s_pt_bits"] for c in cyc_rows])), 5),
        "cycle_mean_circ_conc": round(float(np.mean([c["circ_concentration"] for c in cyc_rows])), 5),
        "cycles": cyc_rows,
        "path4_1hop_to_4hop_stalk_ent": path_hop_ent,
        "laplacian_lam_min": round(lam_min, 6),
        "laplacian_lam_max": round(lam_max, 6),
        "h0_dim": h0_dim,
        "uc_ortho_err": float(f"{uc_ortho_err:.2e}"),
        "trajectory": traj,
    }


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")
    print(f"Running Round 2 Hybrid 2 (W_{{2,m}} 2-Unitary Cayley-Dirac Sheaf) on device={dev}", flush=True)

    # ------------------------------------------------------------------
    # Part 1: Theorem H2-A & H2-B — Exact F_{2^m} 2-Unitary Family & Fixed Vector
    # ------------------------------------------------------------------
    M2, t2 = gf_tables(2, 7)  # F_4: x^2 + x + 1
    valid_m2 = []
    seen_m2 = set()
    w22_mats = []
    max_2u_err_m2 = 0.0
    for a in range(4):
        for b in range(4):
            for c in range(4):
                for d in range(4):
                    if (M2[a, d] ^ M2[b, c]) != 0 and M2[b, c] != 1 and M2[a, d] != 1:
                        U = build_w2m_mat(M2, t2, 2, a, b, c, d)
                        inv = bipartite_op_invariants(U)
                        err = max(inv["std_err"], inv["re_err"], inv["pt_err"])
                        assert err < 1e-12, f"Failed 2-unitary check for {(a,b,c,d)}: {inv}"
                        max_2u_err_m2 = max(max_2u_err_m2, err)
                        key = U.tobytes()
                        assert key not in seen_m2
                        seen_m2.add(key)
                        valid_m2.append((a, b, c, d))
                        w22_mats.append(U)
    assert len(valid_m2) == (4 - 1) * (4 - 2) * (16 + 1) == 102
    assert (3, 2, 2, 3) in valid_m2  # Stream 2 canonical symmetric Cauchy-Trace W_{2,2}!

    non_comm = sum(
        1 for i in range(len(w22_mats)) for j in range(i + 1, len(w22_mats))
        if float(np.max(np.abs(w22_mats[i] @ w22_mats[j] - w22_mats[j] @ w22_mats[i]))) > 1e-6
    )

    # Verify exact cardinality formula for m=1 (q=2 -> 0) and m=3 (q=8 -> 2730, poly=11: x^3+x+1)!
    M1, t1 = gf_tables(1, 3)
    cnt_m1 = sum(1 for a in range(2) for b in range(2) for c in range(2) for d in range(2)
                 if (M1[a, d] ^ M1[b, c]) != 0 and M1[b, c] != 1 and M1[a, d] != 1)
    assert cnt_m1 == 0
    M3, t3 = gf_tables(3, 11)  # F_8: x^3 + x + 1
    valid_m3 = [(a, b, c, d) for a in range(8) for b in range(8) for c in range(8) for d in range(8)
                if (M3[a, d] ^ M3[b, c]) != 0 and M3[b, c] != 1 and M3[a, d] != 1]
    assert len(valid_m3) == (8 - 1) * (8 - 2) * (64 + 1) == 2730
    # Verify 10 deterministic samples from m=3 (N=64, max entropy 6.0000 bits!)
    m3_max_err = 0.0
    for idx in range(0, 2730, 273):
        U64 = build_w2m_mat(M3, t3, 3, *valid_m3[idx])
        inv64 = bipartite_op_invariants(U64)
        m3_max_err = max(m3_max_err, inv64["std_err"], inv64["re_err"], inv64["pt_err"])
        assert inv64["s_re_bits"] == 6.0 and inv64["s_pt_bits"] == 6.0

    # Verify Theorem H2-B: Shared +1 eigenvector v_fix across ALL 102 un-twisted W_{2,2} (and m=3 sample!)
    tt2 = t2[M2]
    xc2, yc2 = np.divmod(np.arange(16), 4)
    q0_2 = tt2[xc2, yc2]
    e0 = np.zeros(16, dtype=np.float64)
    e0[0] = 1.0
    vq = (1.0 - 2.0 * q0_2.astype(np.float64)) / 4.0
    v_fix = (e0 + vq) / np.linalg.norm(e0 + vq)
    max_vfix_err = max(float(np.linalg.norm(U @ v_fix - v_fix)) for U in w22_mats)
    assert max_vfix_err < 1e-14

    print(f"  [H2-A] |W_{{2,1}}|={cnt_m1}, |W_{{2,2}}|={len(valid_m2)} (non-commuting {non_comm}/{102*101//2}, max_err={max_2u_err_m2:.2e}), "
          f"|W_{{2,3}}|={len(valid_m3)} (10-sample N=64 max_err={m3_max_err:.2e})", flush=True)
    print(f"  [H2-B] Shared +1 flat section v_fix across all 102 un-twisted W_{{2,2}}: max_err={max_vfix_err:.2e}", flush=True)

    # ------------------------------------------------------------------
    # Part 2: Theorem H2-C — 1-Hop Exact Maximal Stalk Scrambling Separation
    # ------------------------------------------------------------------
    H16 = build_walsh16()
    F16 = build_hartley16()
    DFT16 = build_dft16()
    w22_1hop = [stalk_ent(U[:, col]) for U in w22_mats for col in range(16)]
    walsh_1hop = [stalk_ent(H16[:, col]) for col in range(16)]
    hart_1hop = [stalk_ent(F16[:, col]) for col in range(16)]
    dft_1hop = [stalk_ent(DFT16[:, col]) for col in range(16)]
    rng = np.random.default_rng(2026)
    haar_1hop = []
    for _ in range(100):
        Q, R = np.linalg.qr(rng.standard_normal((16, 16)))
        Q *= np.sign(np.diag(R))[None, :]
        haar_1hop.extend(stalk_ent(Q[:, col]) for col in range(16))

    assert min(w22_1hop) > 2.0 - 1e-12 and max(walsh_1hop) < 1e-12 and max(dft_1hop) < 1e-12
    # Welch / MWU against Haar_O16 (100 random O(16) draws -> 1600 basis transports)
    _, p_u_haar = stats.mannwhitneyu(w22_1hop[:1600], haar_1hop, alternative="greater")
    one_hop_sep = {
        "max_possible_bits": 2.0,
        "W22_all_102": {"n": len(w22_1hop), "mean": round(float(np.mean(w22_1hop)), 6), "min": round(float(np.min(w22_1hop)), 6), "max": round(float(np.max(w22_1hop)), 6)},
        "Haar_PRNG_O16": {"n": len(haar_1hop), "mean": round(float(np.mean(haar_1hop)), 6), "std": round(float(np.std(haar_1hop, ddof=1)), 6), "min": round(float(np.min(haar_1hop)), 6), "max": round(float(np.max(haar_1hop)), 6)},
        "Hartley_16": {"n": 16, "mean": round(float(np.mean(hart_1hop)), 6), "std": round(float(np.std(hart_1hop, ddof=1)), 6), "min": round(float(np.min(hart_1hop)), 6), "max": round(float(np.max(hart_1hop)), 6)},
        "Walsh_16": {"n": 16, "mean": round(float(np.mean(walsh_1hop)), 6), "max": round(float(np.max(walsh_1hop)), 6)},
        "DFT_16_complex": {"n": 16, "mean": round(float(np.mean(dft_1hop)), 6), "max": round(float(np.max(dft_1hop)), 6)},
        "W22_vs_Haar_mwu_p": float(f"{p_u_haar:.3e}"),
    }
    print(f"  [H2-C] 1-hop basis-product stalk entropy: W22=2.0000 (exact) > Haar={one_hop_sep['Haar_PRNG_O16']['mean']:.4f}+/-{one_hop_sep['Haar_PRNG_O16']['std']:.4f} "
          f"> Hartley={one_hop_sep['Hartley_16']['mean']:.4f} > Walsh=0.0000 = DFT=0.0000 (MWU p={p_u_haar:.2e})", flush=True)

    # ------------------------------------------------------------------
    # Part 3: Curved Mobius-Ladder Sheaf (V=8, E=12, beta_1=5, d=16)
    # ------------------------------------------------------------------
    edges = [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)]
    cycles = [
        [(0, 1), (1, 5), (5, 4), (4, 0)],
        [(1, 2), (2, 6), (6, 5), (5, 1)],
        [(2, 3), (3, 7), (7, 6), (6, 2)],
        [(3, 4), (4, 0), (0, 7), (7, 3)],
        [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
        [(i, (i + 1) % 8) for i in range(8)],
    ]
    path4 = [(0, 1), (1, 2), (2, 3), (3, 4)]

    # Deterministic 0-PRNG edge parameters for 12 edges
    abcd_var = [valid_m2[(7 * i + 3) % len(valid_m2)] for i in range(12)]
    abcd_fix = [(3, 2, 2, 3) for _ in range(12)]
    sgns = [(13 * i + 5) & 255 for i in range(12)]
    W0 = build_w2m_mat(M2, t2, 2, 3, 2, 2, 3)

    families: dict[str, list[np.ndarray]] = {
        "W22_PureF4_Untwisted": [build_w2m_mat(M2, t2, 2, *p) for p in abcd_var],
        "W22_Fixed_LocalSign": [local_sign_diag(sg)[:, None] * W0 for sg in sgns],
        "W22_VaryingF4_LocalSign": [local_sign_diag(sg)[:, None] * build_w2m_mat(M2, t2, 2, *p) for p, sg in zip(abcd_var, sgns)],
        "Walsh16_LocalSign": [local_sign_diag(sg)[:, None] * H16 for sg in sgns],
        "Hartley16_LocalSign": [local_sign_diag(sg)[:, None] * F16 for sg in sgns],
    }

    sheaf_results: dict[str, Any] = {}
    for fname, Rs in families.items():
        res = evaluate_curved_sheaf(fname, edges, cycles, path4, Rs)
        sheaf_results[fname] = res
        t1024 = res["trajectory"]["T1024"]
        print(
            f"  [{fname:24s}] edge=({res['edge_s_re_bits']:.2f},{res['edge_s_pt_bits']:.2f}) "
            f"| cyc=({res['cycle_mean_s_re_bits']:.3f},{res['cycle_mean_s_pt_bits']:.3f}) "
            f"| circ={res['cycle_mean_circ_conc']:.4f} | lam_min={res['laplacian_lam_min']:.4f} h0={res['h0_dim']} "
            f"| path_hop1={res['path4_1hop_to_4hop_stalk_ent']['hop1']['mean']:.3f} "
            f"| E1024/E0={t1024['cayley_energy_ratio']:.7f} (par={t1024['parabolic_energy_ratio']})",
            flush=True,
        )

    # 5-seed Haar_PRNG_O16 baseline (with ddof=1 stds)
    haar_seed_runs = []
    for seed in range(5):
        rng_s = np.random.default_rng(9000 + seed)
        Rs_h = []
        for _ in range(12):
            Q, R = np.linalg.qr(rng_s.standard_normal((16, 16)))
            Q *= np.sign(np.diag(R))[None, :]
            Rs_h.append(Q)
        haar_seed_runs.append(evaluate_curved_sheaf(f"Haar_PRNG_s{seed}", edges, cycles, path4, Rs_h))

    def _mstd(vals: list[float]) -> dict[str, float]:
        a = np.asarray(vals, dtype=np.float64)
        return {"mean": round(float(a.mean()), 5), "std": round(float(a.std(ddof=1)), 5)}

    haar_summary = {
        "n_seeds": 5,
        "raw_weight_bits_12_edges_fp32": 12 * 16 * 16 * 32,
        "uses_prng": True,
        "edge_s_re_bits": _mstd([r["edge_s_re_bits"] for r in haar_seed_runs]),
        "edge_s_pt_bits": _mstd([r["edge_s_pt_bits"] for r in haar_seed_runs]),
        "cycle_mean_s_re_bits": _mstd([r["cycle_mean_s_re_bits"] for r in haar_seed_runs]),
        "cycle_mean_s_pt_bits": _mstd([r["cycle_mean_s_pt_bits"] for r in haar_seed_runs]),
        "cycle_mean_circ_conc": _mstd([r["cycle_mean_circ_conc"] for r in haar_seed_runs]),
        "laplacian_lam_min": _mstd([r["laplacian_lam_min"] for r in haar_seed_runs]),
        "h0_dims": [r["h0_dim"] for r in haar_seed_runs],
        "path4_hop1_stalk_ent": _mstd([r["path4_1hop_to_4hop_stalk_ent"]["hop1"]["mean"] for r in haar_seed_runs]),
        "path4_hop4_stalk_ent": _mstd([r["path4_1hop_to_4hop_stalk_ent"]["hop4"]["mean"] for r in haar_seed_runs]),
        "T1024_cayley_max_err": float(f"{max(r['trajectory']['T1024']['cayley_energy_err'] for r in haar_seed_runs):.2e}"),
        "T1024_parabolic_max_ratio": float(f"{max(r['trajectory']['T1024']['parabolic_energy_ratio'] for r in haar_seed_runs):.4e}"),
        "seed_runs": haar_seed_runs,
    }
    print(
        f"  [{'Haar_PRNG_O16 (5 seeds)':24s}] edge=({haar_summary['edge_s_re_bits']['mean']:.2f},{haar_summary['edge_s_pt_bits']['mean']:.2f}) "
        f"| cyc=({haar_summary['cycle_mean_s_re_bits']['mean']:.3f},{haar_summary['cycle_mean_s_pt_bits']['mean']:.3f}) "
        f"| circ={haar_summary['cycle_mean_circ_conc']['mean']:.4f} | lam_min={haar_summary['laplacian_lam_min']['mean']:.4f}+/-{haar_summary['laplacian_lam_min']['std']:.4f} "
        f"| path_hop1={haar_summary['path4_hop1_stalk_ent']['mean']:.3f} | raw_bits=98304b (PRNG)",
        flush=True,
    )

    # ------------------------------------------------------------------
    # Part 4: GMDL02 Clean-Room Subprocess Accounting & CPU/MPS Conservation Replay
    # ------------------------------------------------------------------
    gb_curved = pack_sheaf_2u_genome(2, 7, 8, 2, 1024, 0.5, edges, abcd_var, sgns)
    gb_untwist = pack_sheaf_2u_genome(2, 7, 8, 0, 1024, 0.5, edges, abcd_var, [0] * 12)

    g_probe = torch.Generator(device="cpu").manual_seed(777)
    probe_x = torch.randn((8, 8 * 16), generator=g_probe, dtype=torch.float32)

    gmdl_records: dict[str, Any] = {}
    for mname, gb in [
        ("sheaf_2unitary_mobius_curved_T1024", gb_curved),
        ("sheaf_2unitary_mobius_untwisted_T1024", gb_untwist),
    ]:
        ref_cpu = DEC_2U.reconstruct(gb, device="cpu")
        with torch.no_grad():
            y_cpu = ref_cpu(probe_x)
            e0_cpu = probe_x.pow(2).sum(dim=-1)
            eT_cpu = y_cpu.pow(2).sum(dim=-1)
            cpu_max_err = float((eT_cpu / e0_cpu - 1.0).abs().max().item())

        mps_max_err = None
        cpu_mps_diff = None
        if dev.type == "mps":
            ref_mps = DEC_2U.reconstruct(gb, device=dev)
            with torch.no_grad():
                y_mps = ref_mps(probe_x.to(dev)).cpu()
            sync_device(dev)
            eT_mps = y_mps.pow(2).sum(dim=-1)
            mps_max_err = float((eT_mps / e0_cpu - 1.0).abs().max().item())
            cpu_mps_diff = float((y_mps - y_cpu).abs().max().item())

        assert cpu_max_err < 1e-5, f"CPU energy drift too high: {cpu_max_err}"
        if mps_max_err is not None:
            assert mps_max_err < 1e-5, f"MPS energy drift too high: {mps_max_err}"

        rep = account_p2_model(
            method_name=mname,
            task_name="curved_mobius_sheaf_2unitary_T1024",
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=DECODER_SOURCE,
            genome_bytes=gb,
            reference_model=ref_cpu,
            probe_inputs=probe_x,
            compute_ledger=ComputeLedger(train_steps=0, train_flops_est=0.0, search_candidates_evaluated=0, train_wall_sec=0.0),
            marginal_breakdown=MarginalBitBreakdown(
                architecture_bits=16 * 8,
                constants_bits=len(gb) * 8 - 16 * 8,
            ),
            device="cpu",
            verify_subprocess=True,
        )
        assert rep.passed, f"GMDL02 failed for {mname}: {rep.errors}"
        gmdl_records[mname] = {
            "genome_bytes_hex": gb.hex(),
            "genome_raw_bytes": len(gb),
            "cpu_T1024_max_energy_err": float(f"{cpu_max_err:.3e}"),
            "mps_T1024_max_energy_err": float(f"{mps_max_err:.3e}") if mps_max_err is not None else None,
            "cpu_vs_mps_max_diff": float(f"{cpu_mps_diff:.3e}") if cpu_mps_diff is not None else None,
            "accounting": rep.to_dict(),
        }
        print(
            f"  [GMDL02 PASS] {mname:38s}: raw={rep.marginal_genome_raw_bits}b coded={rep.marginal_genome_coded_bits}b "
            f"tot={rep.total_executable_bits}b | CPU_err={cpu_max_err:.2e} MPS_err={mps_max_err:.2e} diff={cpu_mps_diff:.2e}",
            flush=True,
        )

    out = {
        "hybrid": "Hybrid2_W2m_2Unitary_CayleyDirac_Sheaf",
        "device": str(dev),
        "wall_sec": round(time.perf_counter() - t0, 3),
        "theorem_h2a_family_cardinality": {
            "formula": "|W_{2,m}| = (q - 1)(q - 2)(q^2 + 1), q = 2^m",
            "m1_q2_count": cnt_m1,
            "m2_q4_count": len(valid_m2),
            "m2_non_commuting_pairs": non_comm,
            "m2_total_pairs": 102 * 101 // 2,
            "m2_max_2unitary_err": float(f"{max_2u_err_m2:.2e}"),
            "m2_contains_stream2_canonical_3223": True,
            "m3_q8_count": len(valid_m3),
            "m3_10sample_N64_max_2unitary_err": float(f"{m3_max_err:.2e}"),
        },
        "theorem_h2b_untwisted_flat_section_obstruction": {
            "v_fix_formula": "normalize(e_(0,0) + q^{-1} sum (-1)^{Tr(x0*x1)} e_(x0,x1))",
            "max_eigenvector_err_all_102_m2": float(f"{max_vfix_err:.2e}"),
            "untwisted_mobius_h0": sheaf_results["W22_PureF4_Untwisted"]["h0_dim"],
            "untwisted_mobius_lam_min": sheaf_results["W22_PureF4_Untwisted"]["laplacian_lam_min"],
            "twisted_mobius_h0": sheaf_results["W22_VaryingF4_LocalSign"]["h0_dim"],
            "twisted_mobius_lam_min": sheaf_results["W22_VaryingF4_LocalSign"]["laplacian_lam_min"],
        },
        "theorem_h2c_1hop_stalk_scrambling": one_hop_sep,
        "mobius_ladder_sheaf_comparison": {
            "graph": {"name": "Mobius_Ladder_M8", "V": 8, "E": 12, "beta1": 5, "stalk_dim": 16, "dt": 0.5},
            "deterministic_families": sheaf_results,
            "haar_prng_5seed": haar_summary,
        },
        "gmdl02_clean_room_accounting": gmdl_records,
    }
    out_path = R2_DIR / "hybrid2_2unitary_sheaf_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved {out_path} in {out['wall_sec']} s.", flush=True)


if __name__ == "__main__":
    main()
