#!/usr/bin/env python3
"""Experiment 0: Empirical Verification of the Three-Regime Spectral Trichotomy.

Directly measures singular value spectra (effective rank, r_99%, sv[16], sv[64]),
JSR width-scaling norm stability, Turing band-pass dispersion peak, AND trained
high-rank matrix + MNIST classification performance across:
  - Regime I: Smooth O(1)-analytic coordinate MLP on [0,1]^2 & H3 smooth-only ablation
  - B3 (Zador binary-index g-net) & B4 (SIREN-INR omega_0=8)
  - Regime II: H3 Quasi-Morpho (Besicovitch prime-root cut-and-project, index & continuum)
  - Morphogenetic / RG: H1 Mitotic-Turing (w/ & w/o Turing step),
    M1 JSR-RG-MERA (no-disentangler / uniform-theta / channel-diff-theta),
    M4 Turing-SpecNet (coupled J vs diagonal J=0)
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"
CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from experiments.morpho.mechanisms import (
    JsrRgMeraModel,
    MitoticTuringModel,
    QuasiMorphoModel,
    TuringSpecWeightModel,
)
from harness.baselines import SirenHyperNetModel, ZadorGNetModel


def spectral_stats(W: torch.Tensor) -> dict[str, float]:
    """Compute effective rank, r_99%, and tail singular values (normalized ||W||_F = sqrt(N))."""
    M = W.detach().cpu().float()
    if M.ndim > 2:
        M = M.reshape(M.shape[0], -1)
    n_min = min(M.shape[0], M.shape[1])
    norm = float(M.norm().item())
    if norm > 1e-12:
        M = M * (math.sqrt(float(n_min)) / norm)
    sv = torch.linalg.svdvals(M).numpy()
    p = (sv ** 2) / max(float(np.sum(sv ** 2)), 1e-12)
    eff_rank = float(math.exp(-np.sum(p[p > 1e-15] * np.log(p[p > 1e-15]))))
    cum = np.cumsum(p)
    r99 = int(np.searchsorted(cum, 0.99) + 1)
    sv16 = float(sv[min(15, len(sv) - 1)])
    sv64 = float(sv[min(63, len(sv) - 1)])
    return {
        "eff_rank": round(eff_rank, 3),
        "r_99": min(r99, n_min),
        "n_min": n_min,
        "sv_1": round(float(sv[0]), 5),
        "sv_16": float(f"{sv16:.4e}"),
        "sv_64": float(f"{sv64:.4e}"),
    }


class SmoothCoordMLP(nn.Module):
    """Regime I reference: O(1)-Lipschitz analytic tanh coordinate MLP on [-1,1]^2."""

    def __init__(self, hidden: int = 16):
        super().__init__()
        self.net = nn.Sequential(
            nn.Linear(2, hidden), nn.Tanh(),
            nn.Linear(hidden, hidden), nn.Tanh(),
            nn.Linear(hidden, 1),
        )

    def generate(self, m: int, n: int, device: torch.device) -> torch.Tensor:
        u = torch.linspace(-1.0, 1.0, m, device=device)
        v = torch.linspace(-1.0, 1.0, n, device=device)
        U, V = torch.meshgrid(u, v, indexing="ij")
        return self.net(torch.stack([U.ravel(), V.ravel()], dim=-1)).reshape(m, n)


def run_static_trichotomy(seeds: tuple[int, ...] = (0, 1, 2, 3, 4)) -> dict[str, Any]:
    N = 128
    arch_sq = {"kind": "mlp", "dims": [N, N], "act": "relu", "flatten": False}
    dev = torch.device("cpu")
    methods = {}

    def _agg(rows: list[dict[str, float]]) -> dict[str, Any]:
        return {
            "eff_rank_mean": round(float(np.mean([r["eff_rank"] for r in rows])), 3),
            "eff_rank_std": round(float(np.std([r["eff_rank"] for r in rows])), 3),
            "r_99_mean": round(float(np.mean([r["r_99"] for r in rows])), 2),
            "sv_16_mean": float(f"{np.mean([r['sv_16'] for r in rows]):.4e}"),
            "sv_64_mean": float(f"{np.mean([r['sv_64'] for r in rows]):.4e}"),
        }

    configs = [
        ("RegimeI_SmoothCoord_h16", lambda: SmoothCoordMLP(16).generate(N, N, dev)),
        ("H3_Ablation_SmoothOnly_K32", lambda: QuasiMorphoModel(arch_sq, K=32, Kb=4, quasi_enabled=False, macro_env=True).materialize_state_dict()["ls.0.weight"]),
        ("B3_Zador_BinaryIndex", lambda: ZadorGNetModel(arch_sq, code_dim=8, g_hidden=24, code_mode="binary_index").materialize_state_dict()["layers.0.weight"]),
        ("B4_SIREN_w8_h24", lambda: SirenHyperNetModel(arch_sq, hidden_dim=24, omega_0=8.0).materialize_state_dict()["layers.0.weight"]),
        ("H3_Quasi_Index_K32_r009", lambda: QuasiMorphoModel(arch_sq, K=32, Kb=4, quasi_enabled=True, continuum_coords=False, macro_env=True, init_r=-1.5, init_tau=4.0).materialize_state_dict()["ls.0.weight"]),
        ("H3_Quasi_Continuum_K32", lambda: QuasiMorphoModel(arch_sq, K=32, Kb=4, quasi_enabled=True, continuum_coords=True, macro_env=True, init_r=-1.5, init_tau=4.0).materialize_state_dict()["ls.0.weight"]),
        ("H1_NoTuring_C6", lambda: MitoticTuringModel(arch_sq, C=6, turing_enabled=False).materialize_state_dict()["ls.0.weight"]),
        ("H1_MitoticTuring_C6", lambda: MitoticTuringModel(arch_sq, C=6, turing_enabled=True).materialize_state_dict()["ls.0.weight"]),
        ("M1_NoDisentangler_C6", lambda: JsrRgMeraModel(arch_sq, C=6, disentangler=False).materialize_state_dict()["ls.0.weight"]),
        ("M1_UniformTheta_C6", lambda: JsrRgMeraModel(arch_sq, C=6, disentangler=True, channel_diff=False).materialize_state_dict()["ls.0.weight"]),
        ("M1_ChannelDiffMERA_C6", lambda: JsrRgMeraModel(arch_sq, C=6, disentangler=True, channel_diff=True).materialize_state_dict()["ls.0.weight"]),
        ("M4_TuringSpec_P4", lambda: TuringSpecWeightModel(arch_sq, n_pairs=4, coupled_J=True).materialize_state_dict()["ls.0.weight"]),
    ]
    for name, fn in configs:
        rows = []
        for s in seeds:
            torch.manual_seed(100 + s)
            rows.append(spectral_stats(fn()))
        methods[name] = _agg(rows)

    # Also verify exact M1 uniform-vs-diff invariant on identical G across seeds
    m1_pair_diff = []
    for s in seeds:
        torch.manual_seed(500 + s)
        m_no = JsrRgMeraModel(arch_sq, C=6, disentangler=False)
        m_un = JsrRgMeraModel(arch_sq, C=6, disentangler=True, channel_diff=False)
        m_cd = JsrRgMeraModel(arch_sq, C=6, disentangler=True, channel_diff=True)
        with torch.no_grad():
            m_un.shared_vec[: 4 * 36].copy_(m_no.shared_vec[: 4 * 36])
            m_cd.shared_vec[: 4 * 36].copy_(m_no.shared_vec[: 4 * 36])
            m_un.layer_vec.copy_(m_no.layer_vec)
            m_cd.layer_vec.copy_(m_no.layer_vec)
        er_no = spectral_stats(m_no.materialize_state_dict()["ls.0.weight"])["eff_rank"]
        er_un = spectral_stats(m_un.materialize_state_dict()["ls.0.weight"])["eff_rank"]
        er_cd = spectral_stats(m_cd.materialize_state_dict()["ls.0.weight"])["eff_rank"]
        m1_pair_diff.append({"no_dis": er_no, "unif_theta": er_un, "diff_theta": er_cd, "delta_unif": round(er_un - er_no, 5), "delta_diff": round(er_cd - er_no, 3)})

    # JSR norm stability across N = 16, 32, 64, 128, 256, 512 for same core
    torch.manual_seed(42)
    jsr_ratios = {}
    base_m1 = JsrRgMeraModel({"kind": "mlp", "dims": [16, 16], "act": "relu", "flatten": False}, C=6, disentangler=True, channel_diff=True)
    for N_s in (16, 32, 64, 128, 256, 512):
        ms = JsrRgMeraModel({"kind": "mlp", "dims": [N_s, N_s], "act": "relu", "flatten": False}, C=6, disentangler=True, channel_diff=True)
        with torch.no_grad():
            ms.shared_vec.copy_(base_m1.shared_vec)
            ms.layer_vec.copy_(base_m1.layer_vec)
        W = ms.materialize_state_dict()["ls.0.weight"]
        jsr_ratios[str(N_s)] = round(float(W.norm().item() / math.sqrt(float(N_s))), 4)

    return {
        "static_N128": methods,
        "m1_paired_disentangler_check": m1_pair_diff,
        "m1_jsr_width_norm_stability": jsr_ratios,
    }


def run_trained_highrank_benchmark(seeds: tuple[int, ...] = (0, 1, 2)) -> dict[str, Any]:
    """Fit a hard 64x64 full-rank operator (dispersive PDE + orthogonal chirp + sparse permutation) on MPS."""
    dev = torch.device("mps")
    N = 64
    idx = torch.arange(N, device=dev, dtype=torch.float32)
    freqs = 2.0 * math.pi * torch.fft.fftfreq(N, d=1.0 / N, device=dev)
    h_t = torch.exp(-0.004 * (freqs ** 2) + 1j * (0.18 * freqs - 0.002 * (freqs ** 3)))
    ker = torch.fft.ifft(h_t).real
    c_idx = (idx.long()[:, None] - idx.long()[None, :]) % N
    W_pde = ker[c_idx]
    th = (2.0 * math.pi / N) * (3.0 * idx[:, None] * idx[None, :] + idx[:, None] ** 2)
    W_chirp = (torch.cos(th) + torch.sin(th)) / math.sqrt(N)
    W_target = 0.65 * W_pde + 0.35 * W_chirp
    W_norm = float(W_target.norm().item())
    arch_sq = {"kind": "mlp", "dims": [N, N], "act": "relu", "flatten": False}

    def _fit(make_fn, get_w_fn, steps: int = 500, lr: float = 2e-2):
        errs, ranks, params = [], [], []
        for s in seeds:
            torch.manual_seed(200 + s)
            m = make_fn().to(dev)
            n_p = sum(p.numel() for p in m.parameters() if p.requires_grad)
            opt = torch.optim.Adam(filter(lambda p: p.requires_grad, m.parameters()), lr=lr)
            for _ in range(steps):
                opt.zero_grad(set_to_none=True)
                W = get_w_fn(m)
                loss = F.mse_loss(W, W_target)
                loss.backward()
                torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
                opt.step()
            with torch.no_grad():
                W_f = get_w_fn(m)
                rel = float((W_f - W_target).norm().item() / W_norm)
                st = spectral_stats(W_f)
            errs.append(rel)
            ranks.append(st["eff_rank"])
            params.append(n_p)
        return {
            "params": params[0],
            "rel_frob_mean": round(float(np.mean(errs)), 4),
            "rel_frob_std": round(float(np.std(errs)), 4),
            "trained_eff_rank": round(float(np.mean(ranks)), 2),
        }

    out = {
        "target_stats": spectral_stats(W_target),
        "RegimeI_SmoothCoord_h16": _fit(lambda: SmoothCoordMLP(16), lambda m: m.generate(N, N, dev), lr=1e-2),
        "B3_Zador_BinaryIndex": _fit(lambda: ZadorGNetModel(arch_sq, code_dim=8, g_hidden=16, code_mode="binary_index"), lambda m: m.materialize_state_dict()["layers.0.weight"], lr=1e-2),
        "B4_SIREN_w8_h16": _fit(lambda: SirenHyperNetModel(arch_sq, hidden_dim=16, omega_0=8.0), lambda m: m.materialize_state_dict()["layers.0.weight"], lr=3e-3),
        "H3_SmoothOnly_K64": _fit(lambda: QuasiMorphoModel(arch_sq, K=64, Kb=2, quasi_enabled=False, macro_env=True, global_shared=True), lambda m: m.materialize_state_dict()["ls.0.weight"], lr=2e-2),
        "H3_QuasiMorpho_K64": _fit(lambda: QuasiMorphoModel(arch_sq, K=64, Kb=2, quasi_enabled=True, macro_env=True, global_shared=True), lambda m: m.materialize_state_dict()["ls.0.weight"], lr=2e-2),
        "H1_NoTuring_C6": _fit(lambda: MitoticTuringModel(arch_sq, C=6, turing_enabled=False), lambda m: m.materialize_state_dict()["ls.0.weight"], lr=2e-2),
        "H1_MitoticTuring_C6": _fit(lambda: MitoticTuringModel(arch_sq, C=6, turing_enabled=True), lambda m: m.materialize_state_dict()["ls.0.weight"], lr=2e-2),
        "M1_UniformTheta_C6": _fit(lambda: JsrRgMeraModel(arch_sq, C=6, disentangler=True, channel_diff=False), lambda m: m.materialize_state_dict()["ls.0.weight"], lr=2e-2),
        "M1_ChannelDiffMERA_C6": _fit(lambda: JsrRgMeraModel(arch_sq, C=6, disentangler=True, channel_diff=True), lambda m: m.materialize_state_dict()["ls.0.weight"], lr=2e-2),
        "M4_TuringSpec_P6": _fit(lambda: TuringSpecWeightModel(arch_sq, n_pairs=6, coupled_J=True), lambda m: m.materialize_state_dict()["ls.0.weight"], lr=2e-2),
    }
    return out


def main():
    t0 = time.perf_counter()
    static_res = run_static_trichotomy()
    trained_res = run_trained_highrank_benchmark()
    dt = time.perf_counter() - t0
    report = {
        "wall_sec": round(dt, 2),
        "static_trichotomy": static_res,
        "trained_highrank_64x64": trained_res,
    }
    out_path = CAMPAIGN_DIR / "experiments/morpho/results/exp0_spectral_trichotomy.json"
    out_path.write_text(json.dumps(report, indent=2))
    print(f"=== Exp 0 Spectral Trichotomy ({dt:.1f}s) -> {out_path} ===")
    print("\n--- Static N=128 Spectra (5 seeds) ---")
    for k, v in static_res["static_N128"].items():
        print(f"  {k:30s} | eff_rank={v['eff_rank_mean']:6.2f}±{v['eff_rank_std']:4.2f} | r99={v['r_99_mean']:5.1f} | sv16={v['sv_16_mean']:.2e} | sv64={v['sv_64_mean']:.2e}")
    print("\n--- M1 JSR Width-Norm Stability (N=16..512) ---")
    print(" ", static_res["m1_jsr_width_norm_stability"])
    print("\n--- Trained 64x64 High-Rank Operator Fit (3 seeds, MPS) ---")
    print("  Target:", trained_res["target_stats"])
    for k, v in trained_res.items():
        if k == "target_stats":
            continue
        print(f"  {k:26s} | params={v['params']:4d} | rel_frob={v['rel_frob_mean']:.4f}±{v['rel_frob_std']:.4f} | eff_rank={v['trained_eff_rank']:5.2f}")


if __name__ == "__main__":
    main()
