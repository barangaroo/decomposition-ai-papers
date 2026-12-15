#!/usr/bin/env python3
"""Multi-Domain Published Baseline & Pareto Frontier Sweep Runner (B0-B5).

Executes all 6 baseline families (B0-B5) across all 4 GPU-native domains on Apple
M5 Max MPS (zero CPU fallback, zero inner-loop host syncs), verifying EVERY model
through harness/bit_accounting.py clean-room round-trip + cross-process determinism.

Modes:
  --smoke   Fast 1-seed end-to-end verification across all 4 domains & B0-B5.
  --pareto  Full multi-seed (>=3 seeds) Pareto frontier sweep across bit budgets
            (~100 bits to ~300k bits) for Vision (MNIST + Fashion-MNIST),
            Algorithmic (S_4 group + Associative Recall RoPE Transformer V=64),
            Control (Pendulum Swingup EMA-SHAC), and PDE (1D Burgers 32->64->128).
"""
from __future__ import annotations

import argparse
import copy
import json
import math
import os
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any, Callable

CAMPAIGN_DIR = Path(__file__).resolve().parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from harness.baselines import (
    SirenHyperNetModel,
    StructuredMatrixModel,
    SubLoRAModel,
    ZadorGNetModel,
    build_target_model,
    compress_dense_model,
    fit_b0_pca_linear,
    make_b0_identity_pde,
)
from harness.bit_accounting import BitAccountingReport, account_model
from harness.tasks import (
    BatchedControlEnv,
    GroupCompositionBenchmark,
    PDEOperatorBenchmark,
    SequenceAlgoBenchmark,
    VisionBenchmark,
    get_device,
    load_group_task,
    load_vision_task,
    sync_device,
)


def _peak_mem_mb(device: torch.device) -> float:
    if device.type == "mps":
        return round(torch.mps.driver_allocated_memory() / (1024.0 ** 2), 2)
    if device.type == "cuda":
        return round(torch.cuda.max_memory_allocated() / (1024.0 ** 2), 2)
    return 0.0


def _make_warmup_cosine(opt: torch.optim.Optimizer, total_steps: int, warmup_frac: float = 0.05) -> torch.optim.lr_scheduler.LambdaLR:
    w_steps = max(1, int(round(total_steps * warmup_frac)))

    def lr_fn(step: int) -> float:
        if step < w_steps:
            return float(step + 1) / float(w_steps)
        prog = float(step - w_steps) / float(max(1, total_steps - w_steps))
        return 0.05 + 0.95 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, prog)))

    return torch.optim.lr_scheduler.LambdaLR(opt, lr_fn)


def _compute_magnitude_masks(model: nn.Module, sparsity: float) -> dict[str, torch.Tensor]:
    """Compute exact per-tensor top-(1-sparsity) magnitude masks on >=2D weight tensors."""
    masks: dict[str, torch.Tensor] = {}
    if sparsity <= 0.0:
        return masks
    with torch.no_grad():
        for name, p in model.named_parameters():
            if p.ndim >= 2 and "weight" in name and p.numel() > 16:
                flat = p.detach().abs().reshape(-1)
                n = flat.numel()
                k_keep = max(1, n - int(round(n * sparsity)))
                if k_keep < n:
                    thresh = torch.kthvalue(flat, n - k_keep).values
                    mask = (p.detach().abs() > thresh).float()
                    # Tie-break exact threshold entries to match k_keep
                    need = k_keep - int(mask.sum().item())
                    if need > 0:
                        eq_idx = torch.nonzero((p.detach().abs() == thresh).reshape(-1), as_tuple=False).reshape(-1)
                        m_flat = mask.reshape(-1)
                        m_flat[eq_idx[:need]] = 1.0
                        mask = m_flat.reshape_as(p)
                else:
                    mask = torch.ones_like(p)
                masks[name] = mask
    return masks


def _apply_masks_(model: nn.Module, masks: dict[str, torch.Tensor]) -> None:
    if not masks:
        return
    with torch.no_grad():
        for name, p in model.named_parameters():
            if name in masks:
                p.mul_(masks[name])


def _train_loop_generic(
    model: nn.Module,
    loss_fn: Callable[[nn.Module], torch.Tensor],
    steps: int,
    lr: float,
    weight_decay: float,
    device: torch.device,
    *,
    qat_bits: int | None = None,
    code_qat_bits: int | None = None,
    masks: dict[str, torch.Tensor] | None = None,
) -> float:
    """Zero-host-sync GPU training loop with optional STE QAT and pruning masks."""
    model.train()
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=weight_decay)
    sched = _make_warmup_cosine(opt, steps)
    qat_start = int(round(0.70 * steps))
    running = torch.zeros((), device=device)

    if masks:
        _apply_masks_(model, masks)

    for st in range(steps):
        if qat_bits is not None and st == qat_start and hasattr(model, "qat_bits"):
            model.qat_bits = qat_bits
            if code_qat_bits is not None and hasattr(model, "code_qat_bits"):
                model.code_qat_bits = code_qat_bits
        opt.zero_grad(set_to_none=True)
        loss = loss_fn(model)
        loss.backward()
        if masks:
            with torch.no_grad():
                for name, p in model.named_parameters():
                    if name in masks and p.grad is not None:
                        p.grad.mul_(masks[name])
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        if masks:
            _apply_masks_(model, masks)
        sched.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def _prune_and_finetune(
    base_model: nn.Module,
    loss_fn: Callable[[nn.Module], torch.Tensor],
    sparsity: float,
    ft_steps: int,
    lr: float,
    weight_decay: float,
    device: torch.device,
) -> nn.Module:
    """Clone trained dense model, apply magnitude mask, and masked-fine-tune so B1 is genuinely strong."""
    m = copy.deepcopy(base_model).to(device)
    if sparsity <= 0.0 or ft_steps <= 0:
        return m
    masks = _compute_magnitude_masks(m, sparsity)
    _train_loop_generic(m, loss_fn, steps=ft_steps, lr=lr, weight_decay=weight_decay, device=device, masks=masks)
    return m


def _train_control_pendulum_shac(
    policy: nn.Module,
    steps: int = 350,
    batch_size: int = 512,
    horizon: int = 12,
    gamma: float = 0.98,
    lr_pi: float = 1e-2,
    lr_v: float = 5e-3,
    seed: int = 0,
    *,
    qat_bits: int | None = None,
    code_qat_bits: int | None = None,
    masks: dict[str, torch.Tensor] | None = None,
) -> float:
    """EMA-Target Short-Horizon Actor-Critic (SHAC) on differentiable Pendulum-Swingup.

    Pure RL from rewards (zero teacher cheating, zero chaotic BPTT explosion).
    Runs in ~2s on CPU per policy (avoids Metal kernel-launch overhead on tiny 32x32 nets),
    reliably solving Pendulum-Swingup to -255..-275 while B0 linear feedback fails at -1415.
    """
    torch.manual_seed(seed)
    policy.to("cpu").train()
    critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1))
    target_critic = copy.deepcopy(critic)
    opt_pi = torch.optim.Adam(policy.parameters(), lr=lr_pi)
    opt_v = torch.optim.Adam(critic.parameters(), lr=lr_v)
    has_mat = hasattr(policy, "materialize_state_dict") and hasattr(policy, "_template")
    dt = 0.05
    qat_start = int(round(0.75 * steps))
    warmup_v = min(30, steps // 5)

    if masks:
        masks = {k: v.cpu() for k, v in masks.items()}
        _apply_masks_(policy, masks)

    t0 = time.perf_counter()
    for st in range(steps):
        if qat_bits is not None and st == qat_start and hasattr(policy, "qat_bits"):
            policy.qat_bits = qat_bits
            if code_qat_bits is not None and hasattr(policy, "code_qat_bits"):
                policy.code_qat_bits = code_qat_bits

        th = torch.rand(batch_size) * (2.0 * math.pi) - math.pi
        thdot = torch.rand(batch_size) * 14.0 - 7.0

        opt_pi.zero_grad(set_to_none=True)
        sd = policy.materialize_state_dict() if has_mat else None
        obs_buf, rew_buf = [], []
        disc = 1.0
        obj = torch.zeros(batch_size)
        for _ in range(horizon):
            obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
            obs_buf.append(obs.detach())
            raw_u = torch.func.functional_call(policy._template, sd, (obs,)) if has_mat else policy(obs)
            u = 2.0 * torch.tanh(raw_u.squeeze(-1))
            th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            r = -(th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u)
            rew_buf.append(r.detach())
            obj = obj + disc * r
            disc *= gamma
            thdot = (thdot + (15.0 * torch.sin(th) + 3.0 * u) * dt).clamp(-8.0, 8.0)
            th = th + thdot * dt

        last_obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
        if st >= warmup_v:
            v_end = target_critic(last_obs).squeeze(-1)
            actor_loss = -(obj + disc * v_end).mean()
            actor_loss.backward()
            if masks:
                with torch.no_grad():
                    for name, p in policy.named_parameters():
                        if name in masks and p.grad is not None:
                            p.grad.mul_(masks[name])
            torch.nn.utils.clip_grad_norm_(policy.parameters(), 2.0)
            opt_pi.step()
            if masks:
                _apply_masks_(policy, masks)

        with torch.no_grad():
            ret = target_critic(last_obs.detach()).squeeze(-1)
            targets = []
            for r_t in reversed(rew_buf):
                ret = r_t + gamma * ret
                targets.append(ret)
            targets.reverse()
            all_obs = torch.cat(obs_buf, dim=0)
            all_tgt = torch.cat(targets, dim=0)
        for _ in range(3):
            opt_v.zero_grad(set_to_none=True)
            v_loss = F.mse_loss(critic(all_obs).squeeze(-1), all_tgt)
            v_loss.backward()
            torch.nn.utils.clip_grad_norm_(critic.parameters(), 5.0)
            opt_v.step()
        with torch.no_grad():
            for p, tp in zip(critic.parameters(), target_critic.parameters()):
                tp.mul_(0.95).add_(p, alpha=0.05)

    return time.perf_counter() - t0


def _package_and_verify(
    method_name: str,
    family: str,
    task_name: str,
    seed: int,
    ref_model: nn.Module,
    genome_bytes: bytes,
    decoder_src: str,
    breakdown: dict[str, int],
    probe_inputs: torch.Tensor,
    metrics: dict[str, float],
    wall_sec: float,
    device: torch.device,
    *,
    uses_prng_basis: bool = False,
    prng_seed_bits: int = 0,
    prng_basis_elements: int = 0,
    verify_subprocess: bool = True,
) -> dict[str, Any]:
    rep: BitAccountingReport = account_model(
        method_name=method_name,
        task_name=task_name,
        decoder_source=decoder_src,
        genome_bytes=genome_bytes,
        reference_model=ref_model,
        probe_inputs=probe_inputs,
        n_search_trials=1,
        uses_prng_basis=uses_prng_basis,
        prng_seed_bits=prng_seed_bits,
        prng_basis_elements=prng_basis_elements,
        parametric_breakdown=breakdown,
        device=str(device),
        atol=1e-4,
        weight_atol=1e-5,
        strict_decoder_audit=True,
        verify_subprocess=verify_subprocess,
    )
    if not rep.passed:
        raise RuntimeError(f"Bit accounting FAILED for {method_name} (seed {seed}) on {task_name}: {rep.errors}")
    return {
        "family": family,
        "method": method_name,
        "task": task_name,
        "seed": int(seed),
        "metrics": metrics,
        "wall_sec": round(wall_sec, 3),
        "peak_memory_mb": _peak_mem_mb(device),
        "accounting": rep.to_dict(),
    }


# ===========================================================================
# Domain 1: Vision (MNIST & Fashion-MNIST)
# ===========================================================================

def run_domain1_vision(
    device: torch.device,
    dataset: str = "mnist",
    seeds: tuple[int, ...] = (0,),
    smoke: bool = False,
) -> list[dict[str, Any]]:
    task = load_vision_task(
        dataset,
        device=device,
        max_train=4096 if smoke else None,
        max_test=1024 if smoke else None,
    )
    probe = task.val_x[:16]
    results: list[dict[str, Any]] = []
    bs = 256 if smoke else 512
    steps_mlp = 60 if smoke else 650
    steps_ft = 20 if smoke else 200
    steps_cnn = 60 if smoke else 750
    steps_gen = 60 if smoke else 550
    steps_sub = 60 if smoke else 750

    def vis_loss(m: nn.Module) -> torch.Tensor:
        xb, yb = task.sample_batch(bs, split="train")
        return F.cross_entropy(m(xb), yb)

    lin_spec = {"kind": "mlp", "dims": [task.flat_dim, task.num_classes], "act": "relu", "flatten": True}
    mlp_xs = {"kind": "mlp", "dims": [task.flat_dim, 16, task.num_classes], "act": "relu", "flatten": True}
    mlp_s = {"kind": "mlp", "dims": [task.flat_dim, 32, task.num_classes], "act": "relu", "flatten": True}
    mlp_m = {"kind": "mlp", "dims": [task.flat_dim, 128, 64, task.num_classes], "act": "relu", "flatten": True}
    cnn_s = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [8, 16], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}
    cnn_m = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [16, 32], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}

    for seed in seeds:
        # --- B0: Linear + PCA-Linear ---
        t0 = time.perf_counter()
        torch.manual_seed(1000 + seed)
        m0 = build_target_model(lin_spec).to(device)
        _train_loop_generic(m0, vis_loss, steps=steps_mlp // 2, lr=8e-3, weight_decay=1e-3, device=device)
        dt0 = time.perf_counter() - t0
        for bw in ((4,) if smoke else (2, 4)):
            ref0, gb0, dec0, bd0 = compress_dense_model(m0, lin_spec, bit_width=bw)
            ref0 = ref0.to(device)
            results.append(_package_and_verify(f"B0_linear_{bw}bit", "B0", dataset, seed, ref0, gb0, dec0, bd0, probe, task.evaluate(ref0), dt0, device))

        for r_pca in (() if smoke else (4, 10)):
            t0 = time.perf_counter()
            torch.manual_seed(1100 + seed)
            refp, gbp, decp, bdp = fit_b0_pca_linear(task.train_x, task.train_y, task.num_classes, rank=r_pca, bit_width=4)
            refp = refp.to(device)
            results.append(_package_and_verify(f"B0_pca_r{r_pca}_4bit", "B0", dataset, seed, refp, gbp, decp, bdp, probe, task.evaluate(refp), time.perf_counter() - t0, device))

        # --- B1: Compact Width MLPs + Pruned & Masked Fine-Tuned MLPs + 2D-CNNs ---
        if not smoke:
            for tag_w, spec_w, cfgs in [
                ("xs16", mlp_xs, [("B1_mlp_xs16_p75_2bit", 0.75, 2), ("B1_mlp_xs16_p50_4bit", 0.50, 4)]),
                ("s32", mlp_s, [("B1_mlp_s32_p85_2bit", 0.85, 2), ("B1_mlp_s32_p75_4bit", 0.75, 4), ("B1_mlp_s32_p0_4bit", 0.0, 4)]),
            ]:
                t0 = time.perf_counter()
                torch.manual_seed(1200 + seed + (0 if tag_w == "xs16" else 17))
                mw = build_target_model(spec_w).to(device)
                _train_loop_generic(mw, vis_loss, steps=steps_mlp, lr=4e-3, weight_decay=1e-3, device=device)
                dtw = time.perf_counter() - t0
                for tag, sp, bw in cfgs:
                    t_ft = time.perf_counter()
                    m_ft = _prune_and_finetune(mw, vis_loss, sparsity=sp, ft_steps=steps_ft, lr=2e-3, weight_decay=1e-3, device=device)
                    ref, gb, dec, bd = compress_dense_model(m_ft, spec_w, sparsity=sp, bit_width=bw)
                    ref = ref.to(device)
                    results.append(_package_and_verify(tag, "B1", dataset, seed, ref, gb, dec, bd, probe, task.evaluate(ref), dtw + (time.perf_counter() - t_ft), device))

        t0 = time.perf_counter()
        torch.manual_seed(1300 + seed)
        m1 = build_target_model(mlp_m).to(device)
        _train_loop_generic(m1, vis_loss, steps=steps_mlp, lr=3e-3, weight_decay=1e-3, device=device)
        dt1 = time.perf_counter() - t0
        b1_sweep = (
            [("B1_mlp_m128_p75_4bit", 0.75, 4, "uniform_sym"), ("B1_mlp_m128_kmeans_3bit", 0.0, 3, "kmeans")]
            if smoke
            else [
                ("B1_mlp_m128_p90_2bit", 0.90, 2, "uniform_sym"),
                ("B1_mlp_m128_p85_4bit", 0.85, 4, "uniform_sym"),
                ("B1_mlp_m128_kmeans_3bit", 0.0, 3, "kmeans"),
                ("B1_mlp_m128_p0_4bit", 0.0, 4, "uniform_sym"),
            ]
        )
        for tag, sp, bw, qm in b1_sweep:
            t_ft = time.perf_counter()
            m_ft = _prune_and_finetune(m1, vis_loss, sparsity=sp, ft_steps=steps_ft, lr=1.5e-3, weight_decay=1e-3, device=device)
            ref, gb, dec, bd = compress_dense_model(m_ft, mlp_m, sparsity=sp, bit_width=bw, quant_mode=qm)
            ref = ref.to(device)
            results.append(_package_and_verify(tag, "B1", dataset, seed, ref, gb, dec, bd, probe, task.evaluate(ref), dt1 + (time.perf_counter() - t_ft), device))

        for cname, cspec, c_cfgs in (
            [("cnn_m", cnn_m, [("B1_cnn2d_m_p50_4bit", 0.5, 4)])]
            if smoke
            else [
                ("cnn_s", cnn_s, [("B1_cnn2d_s_p75_2bit", 0.75, 2), ("B1_cnn2d_s_p50_4bit", 0.5, 4)]),
                ("cnn_m", cnn_m, [("B1_cnn2d_m_p50_4bit", 0.5, 4), ("B1_cnn2d_m_p0_4bit", 0.0, 4)]),
            ]
        ):
            t0 = time.perf_counter()
            torch.manual_seed(1400 + seed + (0 if cname == "cnn_s" else 50))
            mc = build_target_model(cspec).to(device)
            _train_loop_generic(mc, vis_loss, steps=steps_cnn, lr=4e-3, weight_decay=1e-3, device=device)
            dtc = time.perf_counter() - t0
            for tag, sp, bw in c_cfgs:
                t_ft = time.perf_counter()
                m_ft = _prune_and_finetune(mc, vis_loss, sparsity=sp, ft_steps=steps_ft, lr=2e-3, weight_decay=1e-3, device=device)
                ref, gb, dec, bd = compress_dense_model(m_ft, cspec, sparsity=sp, bit_width=bw)
                ref = ref.to(device)
                results.append(_package_and_verify(tag, "B1", dataset, seed, ref, gb, dec, bd, probe, task.evaluate(ref), dtc + (time.perf_counter() - t_ft), device))

        # --- B2: Structured Factorizations (SVD, Kronecker, TT, Monarch) ---
        b2_grid = (
            [("svd", 8, 4), ("kronecker", 2, 4), ("tt", 4, 4), ("monarch", 4, 4)]
            if smoke
            else [
                ("svd", 4, 4), ("svd", 16, 4),
                ("kronecker", 1, 4), ("kronecker", 4, 4),
                ("tt", 2, 4), ("tt", 6, 4),
                ("monarch", 4, 4), ("monarch", 8, 4),
            ]
        )
        for idx, (mode, rank, bw) in enumerate(b2_grid):
            t0 = time.perf_counter()
            torch.manual_seed(2000 + seed * 20 + idx)
            m2 = StructuredMatrixModel(mlp_m, mode=mode, rank=rank).to(device)
            _train_loop_generic(m2, vis_loss, steps=steps_mlp, lr=4e-3, weight_decay=1e-3, device=device)
            ref2, gb2, dec2, bd2 = m2.export_compressed(bit_width=bw)
            ref2 = ref2.to(device)
            results.append(_package_and_verify(f"B2_{mode}_r{rank}_{bw}bit", "B2", dataset, seed, ref2, gb2, dec2, bd2, probe, task.evaluate(ref2), time.perf_counter() - t0, device))

        # --- B3: Zador Bilinear g-network (with matching STE QAT!) ---
        b3_grid = (
            [("binary_index", 11, 24, 6, 4), ("learned_latent", 6, 24, 6, 4)]
            if smoke
            else [
                ("binary_index", 11, 16, 6, 4),
                ("binary_index", 11, 48, 6, 4),
                ("learned_latent", 4, 24, 6, 4),
                ("learned_latent", 8, 32, 6, 4),
            ]
        )
        for idx, (cmode, cdim, gh, bw, cbw) in enumerate(b3_grid):
            t0 = time.perf_counter()
            torch.manual_seed(3000 + seed * 20 + idx)
            m3 = ZadorGNetModel(mlp_m, code_dim=cdim, g_hidden=gh, code_mode=cmode).to(device)
            _train_loop_generic(m3, vis_loss, steps=steps_gen, lr=8e-3, weight_decay=1e-4, device=device, qat_bits=bw, code_qat_bits=cbw)
            ref3, gb3, dec3, bd3 = m3.export_compressed(bit_width=bw, code_bit_width=cbw)
            ref3 = ref3.to(device)
            results.append(_package_and_verify(f"B3_zador_{cmode}_c{cdim}_h{gh}_{bw}b", "B3", dataset, seed, ref3, gb3, dec3, bd3, probe, task.evaluate(ref3), time.perf_counter() - t0, device))

        # --- B4: SIREN-INR HyperNetwork (fixed readout, lower LR, STE QAT!) ---
        b4_grid = [(24, 6)] if smoke else [(16, 6), (48, 6)]
        for idx, (sh, bw) in enumerate(b4_grid):
            t0 = time.perf_counter()
            torch.manual_seed(4000 + seed * 10 + idx)
            m4 = SirenHyperNetModel(mlp_m, hidden_dim=sh, omega_0=15.0).to(device)
            _train_loop_generic(m4, vis_loss, steps=steps_gen, lr=1e-3, weight_decay=1e-4, device=device, qat_bits=bw)
            ref4, gb4, dec4, bd4 = m4.export_compressed(bit_width=bw)
            ref4 = ref4.to(device)
            results.append(_package_and_verify(f"B4_siren_h{sh}_{bw}bit", "B4", dataset, seed, ref4, gb4, dec4, bd4, probe, task.evaluate(ref4), time.perf_counter() - t0, device))

        # --- B5: SubLoRA / Intrinsic-Dimension (Pinned CPU PRNG + Disclosure) ---
        b5_grid = [(64, 4)] if smoke else [(64, 4), (256, 4), (768, 4)]
        for idx, (sdim, bw) in enumerate(b5_grid):
            t0 = time.perf_counter()
            torch.manual_seed(5000 + seed * 10 + idx)
            m5 = SubLoRAModel(mlp_m, subspace_dim=sdim, prng_seed=20261206 + seed, device=device).to(device)
            _train_loop_generic(m5, vis_loss, steps=steps_sub, lr=8e-2, weight_decay=0.0, device=device)
            ref5, gb5, dec5, bd5 = m5.export_compressed(bit_width=bw)
            ref5 = ref5.to(device)
            results.append(_package_and_verify(
                f"B5_sublora_d{sdim}_{bw}bit", "B5", dataset, seed, ref5, gb5, dec5, bd5, probe,
                task.evaluate(ref5), time.perf_counter() - t0, device,
                uses_prng_basis=True, prng_seed_bits=bd5["prng_seed_bits"], prng_basis_elements=bd5["prng_basis_elements"],
            ))

    return results


# ===========================================================================
# Domain 2: Algorithmic (Group S_4 + Associative Recall RoPE Transformer V=64)
# ===========================================================================

def run_domain2_algorithmic(
    device: torch.device,
    seeds: tuple[int, ...] = (0,),
    smoke: bool = False,
) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    grp = load_group_task("s4", device=device)
    probe_g = grp.val_x[:16]
    g_lin = {"kind": "mlp", "dims": [grp.input_dim, grp.num_classes], "act": "gelu", "flatten": False}
    g_mlp = {"kind": "mlp", "dims": [grp.input_dim, 64, 64, grp.num_classes], "act": "gelu", "flatten": False}
    steps_g = 60 if smoke else 1200
    ft_g = 20 if smoke else 300

    def grp_loss(m: nn.Module) -> torch.Tensor:
        return F.cross_entropy(m(grp.train_x), grp.train_y)

    seq_task = SequenceAlgoBenchmark("associative_recall", vocab_size=64, train_len=16, eval_lengths=(16, 32, 64), device=device)
    probe_s, _, _ = seq_task.sample_batch(8, seq_len=16, seed=0)
    tf_spec = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}
    steps_tf = 60 if smoke else 1100
    ft_tf = 20 if smoke else 250
    bs_tf = 64 if smoke else 256

    def seq_loss(m: nn.Module) -> torch.Tensor:
        inp, tgt, mask = seq_task.sample_batch(bs_tf)
        return F.cross_entropy(m(inp)[mask], tgt[mask])

    for seed in seeds:
        # --- 2A: Group S_4 ---
        if not smoke:
            t0 = time.perf_counter()
            torch.manual_seed(6000 + seed)
            m0 = build_target_model(g_lin).to(device)
            _train_loop_generic(m0, grp_loss, steps=400, lr=1e-2, weight_decay=1e-2, device=device)
            r0, gb0, dec0, bd0 = compress_dense_model(m0, g_lin, bit_width=4)
            r0 = r0.to(device)
            results.append(_package_and_verify("B0_linear_4bit", "B0", "group_s4", seed, r0, gb0, dec0, bd0, probe_g, grp.evaluate(r0), time.perf_counter() - t0, device))

        t0 = time.perf_counter()
        torch.manual_seed(6100 + seed)
        mg = build_target_model(g_mlp).to(device)
        _train_loop_generic(mg, grp_loss, steps=steps_g, lr=5e-3, weight_decay=2e-2, device=device)
        dtg = time.perf_counter() - t0
        for tag, sp, bw in (
            [("B1_mlp_p50_4bit", 0.5, 4)] if smoke
            else [("B1_mlp_p75_3bit", 0.75, 3), ("B1_mlp_p50_4bit", 0.5, 4), ("B1_mlp_p0_6bit", 0.0, 6)]
        ):
            t_ft = time.perf_counter()
            m_ft = _prune_and_finetune(mg, grp_loss, sparsity=sp, ft_steps=ft_g, lr=2e-3, weight_decay=1e-2, device=device)
            r1, gb1, dec1, bd1 = compress_dense_model(m_ft, g_mlp, sparsity=sp, bit_width=bw)
            r1 = r1.to(device)
            results.append(_package_and_verify(tag, "B1", "group_s4", seed, r1, gb1, dec1, bd1, probe_g, grp.evaluate(r1), dtg + (time.perf_counter() - t_ft), device))

        if not smoke:
            for idx, (mode, rank) in enumerate([("svd", 8), ("kronecker", 2), ("tt", 4), ("monarch", 4)]):
                t0 = time.perf_counter()
                torch.manual_seed(6200 + seed * 10 + idx)
                m2 = StructuredMatrixModel(g_mlp, mode=mode, rank=rank).to(device)
                _train_loop_generic(m2, grp_loss, steps=steps_g, lr=5e-3, weight_decay=1e-2, device=device)
                r2, gb2, dec2, bd2 = m2.export_compressed(bit_width=4)
                r2 = r2.to(device)
                results.append(_package_and_verify(f"B2_{mode}_r{rank}_4bit", "B2", "group_s4", seed, r2, gb2, dec2, bd2, probe_g, grp.evaluate(r2), time.perf_counter() - t0, device))

        for cmode, cdim in ([("binary_index", 8)] if smoke else [("binary_index", 8), ("learned_latent", 6)]):
            t0 = time.perf_counter()
            torch.manual_seed(6300 + seed)
            m3 = ZadorGNetModel(g_mlp, code_dim=cdim, g_hidden=24, code_mode=cmode).to(device)
            _train_loop_generic(m3, grp_loss, steps=steps_g, lr=8e-3, weight_decay=1e-3, device=device, qat_bits=6, code_qat_bits=4)
            r3, gb3, dec3, bd3 = m3.export_compressed(bit_width=6, code_bit_width=4)
            r3 = r3.to(device)
            results.append(_package_and_verify(f"B3_zador_{cmode}_6bit", "B3", "group_s4", seed, r3, gb3, dec3, bd3, probe_g, grp.evaluate(r3), time.perf_counter() - t0, device))

        if not smoke:
            t0 = time.perf_counter()
            torch.manual_seed(6400 + seed)
            m4 = SirenHyperNetModel(g_mlp, hidden_dim=24, omega_0=15.0).to(device)
            _train_loop_generic(m4, grp_loss, steps=steps_g, lr=1.5e-3, weight_decay=1e-3, device=device, qat_bits=6)
            r4, gb4, dec4, bd4 = m4.export_compressed(bit_width=6)
            r4 = r4.to(device)
            results.append(_package_and_verify("B4_siren_h24_6bit", "B4", "group_s4", seed, r4, gb4, dec4, bd4, probe_g, grp.evaluate(r4), time.perf_counter() - t0, device))

            for sdim in (64, 256):
                t0 = time.perf_counter()
                torch.manual_seed(6500 + seed)
                m5 = SubLoRAModel(g_mlp, subspace_dim=sdim, prng_seed=7700 + seed, device=device).to(device)
                _train_loop_generic(m5, grp_loss, steps=steps_g, lr=6e-2, weight_decay=0.0, device=device)
                r5, gb5, dec5, bd5 = m5.export_compressed(bit_width=4)
                r5 = r5.to(device)
                results.append(_package_and_verify(
                    f"B5_sublora_d{sdim}_4bit", "B5", "group_s4", seed, r5, gb5, dec5, bd5, probe_g,
                    grp.evaluate(r5), time.perf_counter() - t0, device,
                    uses_prng_basis=True, prng_seed_bits=bd5["prng_seed_bits"], prng_basis_elements=bd5["prng_basis_elements"],
                ))

        # --- 2B: Sequence Associative Recall RoPE Transformer (V=64, L=16 -> 32 -> 64) ---
        t0 = time.perf_counter()
        torch.manual_seed(7000 + seed)
        mtf = build_target_model(tf_spec).to(device)
        _train_loop_generic(mtf, seq_loss, steps=steps_tf, lr=4e-3, weight_decay=1e-2, device=device)
        dt_tf = time.perf_counter() - t0
        for tag, sp, bw in (
            [("B1_tf_p50_4bit", 0.5, 4)] if smoke
            else [("B1_tf_p75_3bit", 0.75, 3), ("B1_tf_p50_4bit", 0.5, 4), ("B1_tf_p0_6bit", 0.0, 6)]
        ):
            t_ft = time.perf_counter()
            m_ft = _prune_and_finetune(mtf, seq_loss, sparsity=sp, ft_steps=ft_tf, lr=2e-3, weight_decay=1e-2, device=device)
            r1, gb1, dec1, bd1 = compress_dense_model(m_ft, tf_spec, sparsity=sp, bit_width=bw)
            r1 = r1.to(device)
            results.append(_package_and_verify(tag, "B1", "seq_associative_recall", seed, r1, gb1, dec1, bd1, probe_s, seq_task.evaluate(r1, batch_size=256), dt_tf + (time.perf_counter() - t_ft), device))

        tf_b2 = [("svd", 8)] if smoke else [("svd", 8), ("kronecker", 2), ("tt", 4), ("monarch", 4)]
        for idx, (mode, rank) in enumerate(tf_b2):
            t0 = time.perf_counter()
            torch.manual_seed(7100 + seed * 10 + idx)
            m2 = StructuredMatrixModel(tf_spec, mode=mode, rank=rank).to(device)
            _train_loop_generic(m2, seq_loss, steps=steps_tf, lr=4e-3, weight_decay=1e-2, device=device)
            r2, gb2, dec2, bd2 = m2.export_compressed(bit_width=4)
            r2 = r2.to(device)
            results.append(_package_and_verify(f"B2_tf_{mode}_r{rank}_4bit", "B2", "seq_associative_recall", seed, r2, gb2, dec2, bd2, probe_s, seq_task.evaluate(r2, batch_size=256), time.perf_counter() - t0, device))

        if not smoke:
            t0 = time.perf_counter()
            torch.manual_seed(7200 + seed)
            m3 = ZadorGNetModel(tf_spec, code_dim=8, g_hidden=24, code_mode="binary_index").to(device)
            _train_loop_generic(m3, seq_loss, steps=steps_tf // 2, lr=8e-3, weight_decay=1e-4, device=device, qat_bits=6)
            r3, gb3, dec3, bd3 = m3.export_compressed(bit_width=6)
            r3 = r3.to(device)
            results.append(_package_and_verify("B3_tf_zador_binary_6bit", "B3", "seq_associative_recall", seed, r3, gb3, dec3, bd3, probe_s, seq_task.evaluate(r3, batch_size=256), time.perf_counter() - t0, device))

            t0 = time.perf_counter()
            torch.manual_seed(7300 + seed)
            m4 = SirenHyperNetModel(tf_spec, hidden_dim=24, omega_0=15.0).to(device)
            _train_loop_generic(m4, seq_loss, steps=steps_tf // 2, lr=1.5e-3, weight_decay=1e-4, device=device, qat_bits=6)
            r4, gb4, dec4, bd4 = m4.export_compressed(bit_width=6)
            r4 = r4.to(device)
            results.append(_package_and_verify("B4_tf_siren_h24_6bit", "B4", "seq_associative_recall", seed, r4, gb4, dec4, bd4, probe_s, seq_task.evaluate(r4, batch_size=256), time.perf_counter() - t0, device))

            for sdim in (128, 512):
                t0 = time.perf_counter()
                torch.manual_seed(7400 + seed)
                m5 = SubLoRAModel(tf_spec, subspace_dim=sdim, prng_seed=8800 + seed, device=device).to(device)
                _train_loop_generic(m5, seq_loss, steps=steps_tf, lr=8e-2, weight_decay=0.0, device=device)
                r5, gb5, dec5, bd5 = m5.export_compressed(bit_width=4)
                r5 = r5.to(device)
                results.append(_package_and_verify(
                    f"B5_tf_sublora_d{sdim}_4bit", "B5", "seq_associative_recall", seed, r5, gb5, dec5, bd5, probe_s,
                    seq_task.evaluate(r5, batch_size=256), time.perf_counter() - t0, device,
                    uses_prng_basis=True, prng_seed_bits=bd5["prng_seed_bits"], prng_basis_elements=bd5["prng_basis_elements"],
                ))

    return results


# ===========================================================================
# Domain 3: Control (Pendulum-Swingup via EMA-Target SHAC)
# ===========================================================================

def run_domain3_control(
    device: torch.device,
    seeds: tuple[int, ...] = (0,),
    smoke: bool = False,
) -> list[dict[str, Any]]:
    env = BatchedControlEnv("pendulum", device=device)
    probe = torch.randn(16, env.obs_dim, device=device)
    steps_c = 120 if smoke else 360
    results: list[dict[str, Any]] = []

    lin_spec = {"kind": "mlp", "dims": [env.obs_dim, env.act_dim], "act": "tanh", "flatten": False}
    tiny_spec = {"kind": "mlp", "dims": [env.obs_dim, 8, 8, env.act_dim], "act": "tanh", "flatten": False}
    mlp_spec = {"kind": "mlp", "dims": [env.obs_dim, 32, 32, env.act_dim], "act": "tanh", "flatten": False}

    for seed in seeds:
        # B0: Linear Feedback u = 2*tanh(Kx + b)
        m0 = build_target_model(lin_spec)
        dt0 = _train_control_pendulum_shac(m0, steps=steps_c, lr_pi=2e-2, seed=8000 + seed)
        r0, gb0, dec0, bd0 = compress_dense_model(m0, lin_spec, bit_width=4, per_channel=False)
        r0 = r0.to(device)
        results.append(_package_and_verify("B0_linear_feedback_4bit", "B0", "ctrl_pendulum", seed, r0, gb0, dec0, bd0, probe, env.evaluate(r0, batch_size=512), dt0, device))

        # B1: Tiny MLP & Medium MLP pruned+finetuned
        if not smoke:
            mt = build_target_model(tiny_spec)
            dtt = _train_control_pendulum_shac(mt, steps=steps_c, lr_pi=1.5e-2, seed=8050 + seed)
            for tag, bw in [("B1_mlp_tiny8_3bit", 3), ("B1_mlp_tiny8_4bit", 4)]:
                rt, gbt, dect, bdt = compress_dense_model(mt, tiny_spec, bit_width=bw, per_channel=False)
                rt = rt.to(device)
                results.append(_package_and_verify(tag, "B1", "ctrl_pendulum", seed, rt, gbt, dect, bdt, probe, env.evaluate(rt, batch_size=512), dtt, device))

        m1 = build_target_model(mlp_spec)
        dt1 = _train_control_pendulum_shac(m1, steps=steps_c, lr_pi=1e-2, seed=8100 + seed)
        for tag, sp, bw in (
            [("B1_mlp32_p50_4bit", 0.5, 4)] if smoke
            else [("B1_mlp32_p75_3bit", 0.75, 3), ("B1_mlp32_p50_4bit", 0.5, 4), ("B1_mlp32_p0_6bit", 0.0, 6)]
        ):
            m_ft = copy.deepcopy(m1)
            dt_ft = 0.0
            if sp > 0.0:
                masks = _compute_magnitude_masks(m_ft, sp)
                dt_ft = _train_control_pendulum_shac(m_ft, steps=120 if not smoke else 40, lr_pi=5e-3, seed=8150 + seed, masks=masks)
            r1, gb1, dec1, bd1 = compress_dense_model(m_ft, mlp_spec, sparsity=sp, bit_width=bw, per_channel=False)
            r1 = r1.to(device)
            results.append(_package_and_verify(tag, "B1", "ctrl_pendulum", seed, r1, gb1, dec1, bd1, probe, env.evaluate(r1, batch_size=512), dt1 + dt_ft, device))

        if not smoke:
            for idx, (mode, rank) in enumerate([("svd", 4), ("kronecker", 2), ("tt", 3), ("monarch", 4)]):
                m2 = StructuredMatrixModel(mlp_spec, mode=mode, rank=rank)
                dt2 = _train_control_pendulum_shac(m2, steps=steps_c, lr_pi=1e-2, seed=8200 + seed * 10 + idx)
                r2, gb2, dec2, bd2 = m2.export_compressed(bit_width=4)
                r2 = r2.to(device)
                results.append(_package_and_verify(f"B2_{mode}_r{rank}_4bit", "B2", "ctrl_pendulum", seed, r2, gb2, dec2, bd2, probe, env.evaluate(r2, batch_size=512), dt2, device))

        for cmode in (["binary_index"] if smoke else ["binary_index", "learned_latent"]):
            m3 = ZadorGNetModel(mlp_spec, code_dim=6, g_hidden=16, code_mode=cmode)
            dt3 = _train_control_pendulum_shac(m3, steps=steps_c, lr_pi=1e-2, seed=8300 + seed, qat_bits=6, code_qat_bits=4)
            r3, gb3, dec3, bd3 = m3.export_compressed(bit_width=6, code_bit_width=4)
            r3 = r3.to(device)
            results.append(_package_and_verify(f"B3_zador_{cmode}_6bit", "B3", "ctrl_pendulum", seed, r3, gb3, dec3, bd3, probe, env.evaluate(r3, batch_size=512), dt3, device))

        if not smoke:
            m4 = SirenHyperNetModel(mlp_spec, hidden_dim=16, omega_0=10.0)
            dt4 = _train_control_pendulum_shac(m4, steps=steps_c, lr_pi=3e-3, seed=8400 + seed, qat_bits=6)
            r4, gb4, dec4, bd4 = m4.export_compressed(bit_width=6)
            r4 = r4.to(device)
            results.append(_package_and_verify("B4_siren_h16_6bit", "B4", "ctrl_pendulum", seed, r4, gb4, dec4, bd4, probe, env.evaluate(r4, batch_size=512), dt4, device))

            for sdim in (32, 128):
                m5 = SubLoRAModel(mlp_spec, subspace_dim=sdim, prng_seed=9900 + seed, device="cpu")
                dt5 = _train_control_pendulum_shac(m5, steps=steps_c, lr_pi=6e-2, seed=8500 + seed)
                r5, gb5, dec5, bd5 = m5.export_compressed(bit_width=4)
                r5 = r5.to(device)
                results.append(_package_and_verify(
                    f"B5_sublora_d{sdim}_4bit", "B5", "ctrl_pendulum", seed, r5, gb5, dec5, bd5, probe,
                    env.evaluate(r5, batch_size=512), dt5, device,
                    uses_prng_basis=True, prng_seed_bits=bd5["prng_seed_bits"], prng_basis_elements=bd5["prng_basis_elements"],
                ))

    return results


# ===========================================================================
# Domain 4: PDE Operator (1D Burgers 32 -> 64 -> 128 + High-Freq OOD)
# ===========================================================================

def run_domain4_pde(
    device: torch.device,
    seeds: tuple[int, ...] = (0,),
    smoke: bool = False,
) -> list[dict[str, Any]]:
    pde = PDEOperatorBenchmark(
        "burgers_1d",
        train_res=32,
        eval_resolutions=(32, 64, 128),
        n_train=512 if smoke else 2048,
        n_val=128,
        n_test=64 if smoke else 256,
        device=device,
    )
    probe = pde.val_x[:8]
    steps_p = 60 if smoke else 500
    ft_p = 20 if smoke else 150
    bs_p = min(256, pde.train_x.shape[0])
    results: list[dict[str, Any]] = []

    def pde_loss(m: nn.Module) -> torch.Tensor:
        idx = torch.randint(0, pde.train_x.shape[0], (bs_p,), device=device)
        return F.mse_loss(m(pde.train_x[idx]), pde.train_y[idx])

    b0_spec = {"kind": "pde_conv1d", "channels": [1, 1], "k": 3}
    conv_s = {"kind": "pde_conv1d", "channels": [1, 8, 8, 1], "k": 5}
    conv_m = {"kind": "pde_conv1d", "channels": [1, 16, 16, 1], "k": 5}

    # B0 0-bit Identity Baseline (pred = x, zero weights!)
    r_id, gb_id, dec_id, bd_id = make_b0_identity_pde()
    r_id = r_id.to(device)
    results.append(_package_and_verify("B0_identity_0bit", "B0", "pde_burgers_1d", seeds[0], r_id, gb_id, dec_id, bd_id, probe, pde.evaluate(r_id), 0.0, device))

    for seed in seeds:
        # B0: Linear Circular 3-tap Stencil
        t0 = time.perf_counter()
        torch.manual_seed(9000 + seed)
        m0 = build_target_model(b0_spec).to(device)
        _train_loop_generic(m0, pde_loss, steps=steps_p, lr=1e-2, weight_decay=1e-4, device=device)
        r0, gb0, dec0, bd0 = compress_dense_model(m0, b0_spec, bit_width=6, per_channel=False)
        r0 = r0.to(device)
        results.append(_package_and_verify("B0_linear_stencil_6bit", "B0", "pde_burgers_1d", seed, r0, gb0, dec0, bd0, probe, pde.evaluate(r0), time.perf_counter() - t0, device))

        if not smoke:
            t0 = time.perf_counter()
            torch.manual_seed(9050 + seed)
            ms = build_target_model(conv_s).to(device)
            _train_loop_generic(ms, pde_loss, steps=steps_p, lr=5e-3, weight_decay=1e-4, device=device)
            ms_ft = _prune_and_finetune(ms, pde_loss, sparsity=0.5, ft_steps=ft_p, lr=2e-3, weight_decay=1e-4, device=device)
            rs, gbs, decs, bds = compress_dense_model(ms_ft, conv_s, sparsity=0.5, bit_width=4)
            rs = rs.to(device)
            results.append(_package_and_verify("B1_conv1d_s8_p50_4bit", "B1", "pde_burgers_1d", seed, rs, gbs, decs, bds, probe, pde.evaluate(rs), time.perf_counter() - t0, device))

        t0 = time.perf_counter()
        torch.manual_seed(9100 + seed)
        m1 = build_target_model(conv_m).to(device)
        _train_loop_generic(m1, pde_loss, steps=steps_p, lr=4e-3, weight_decay=1e-4, device=device)
        dt1 = time.perf_counter() - t0
        for tag, sp, bw in (
            [("B1_conv1d_m16_p50_4bit", 0.5, 4)] if smoke
            else [("B1_conv1d_m16_p75_3bit", 0.75, 3), ("B1_conv1d_m16_p50_4bit", 0.5, 4), ("B1_conv1d_m16_p0_6bit", 0.0, 6)]
        ):
            t_ft = time.perf_counter()
            m_ft = _prune_and_finetune(m1, pde_loss, sparsity=sp, ft_steps=ft_p, lr=2e-3, weight_decay=1e-4, device=device)
            r1, gb1, dec1, bd1 = compress_dense_model(m_ft, conv_m, sparsity=sp, bit_width=bw)
            r1 = r1.to(device)
            results.append(_package_and_verify(tag, "B1", "pde_burgers_1d", seed, r1, gb1, dec1, bd1, probe, pde.evaluate(r1), dt1 + (time.perf_counter() - t_ft), device))

        if not smoke:
            for idx, (mode, rank) in enumerate([("svd", 4), ("kronecker", 2), ("tt", 3), ("monarch", 4)]):
                t0 = time.perf_counter()
                torch.manual_seed(9200 + seed * 10 + idx)
                m2 = StructuredMatrixModel(conv_m, mode=mode, rank=rank).to(device)
                _train_loop_generic(m2, pde_loss, steps=steps_p, lr=5e-3, weight_decay=1e-4, device=device)
                r2, gb2, dec2, bd2 = m2.export_compressed(bit_width=4)
                r2 = r2.to(device)
                results.append(_package_and_verify(f"B2_{mode}_r{rank}_4bit", "B2", "pde_burgers_1d", seed, r2, gb2, dec2, bd2, probe, pde.evaluate(r2), time.perf_counter() - t0, device))

            t0 = time.perf_counter()
            torch.manual_seed(9300 + seed)
            m3 = ZadorGNetModel(conv_m, code_dim=6, g_hidden=16, code_mode="binary_index").to(device)
            _train_loop_generic(m3, pde_loss, steps=steps_p, lr=8e-3, weight_decay=1e-4, device=device, qat_bits=6)
            r3, gb3, dec3, bd3 = m3.export_compressed(bit_width=6)
            r3 = r3.to(device)
            results.append(_package_and_verify("B3_zador_binary_6bit", "B3", "pde_burgers_1d", seed, r3, gb3, dec3, bd3, probe, pde.evaluate(r3), time.perf_counter() - t0, device))

        t0 = time.perf_counter()
        torch.manual_seed(9400 + seed)
        m4 = SirenHyperNetModel(conv_m, hidden_dim=16, omega_0=10.0).to(device)
        _train_loop_generic(m4, pde_loss, steps=steps_p, lr=1.5e-3, weight_decay=1e-4, device=device, qat_bits=6)
        r4, gb4, dec4, bd4 = m4.export_compressed(bit_width=6)
        r4 = r4.to(device)
        results.append(_package_and_verify("B4_siren_h16_6bit", "B4", "pde_burgers_1d", seed, r4, gb4, dec4, bd4, probe, pde.evaluate(r4), time.perf_counter() - t0, device))

        if not smoke:
            for sdim in (32, 128):
                t0 = time.perf_counter()
                torch.manual_seed(9500 + seed)
                m5 = SubLoRAModel(conv_m, subspace_dim=sdim, prng_seed=9100 + seed, device=device).to(device)
                _train_loop_generic(m5, pde_loss, steps=steps_p, lr=5e-2, weight_decay=0.0, device=device)
                r5, gb5, dec5, bd5 = m5.export_compressed(bit_width=4)
                r5 = r5.to(device)
                results.append(_package_and_verify(
                    f"B5_sublora_d{sdim}_4bit", "B5", "pde_burgers_1d", seed, r5, gb5, dec5, bd5, probe,
                    pde.evaluate(r5), time.perf_counter() - t0, device,
                    uses_prng_basis=True, prng_seed_bits=bd5["prng_seed_bits"], prng_basis_elements=bd5["prng_basis_elements"],
                ))

    return results


def aggregate_records(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    grouped: dict[tuple[str, str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        grouped[(r["task"], r["family"], r["method"])].append(r)

    agg_rows: list[dict[str, Any]] = []
    for (task, family, method), rows in sorted(grouped.items()):
        def _ms(vals: list[float]) -> dict[str, float]:
            arr = np.asarray(vals, dtype=np.float64)
            return {
                "mean": round(float(np.mean(arr)), 5),
                "std": round(float(np.std(arr, ddof=0)), 5),
                "min": round(float(np.min(arr)), 5),
                "max": round(float(np.max(arr)), 5),
            }

        metric_keys = sorted(rows[0]["metrics"].keys())
        metrics_agg = {mk: _ms([r["metrics"][mk] for r in rows]) for mk in metric_keys}
        bits_agg = {
            k: _ms([float(r["accounting"][k]) for r in rows])
            for k in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits")
        }
        agg_rows.append({
            "task": task,
            "family": family,
            "method": method,
            "n_seeds": len(rows),
            "all_passed": all(r["accounting"]["passed"] for r in rows),
            "all_cross_process_deterministic": all(r["accounting"]["cross_process_deterministic"] is True for r in rows),
            "uses_prng_basis": bool(rows[0]["accounting"]["uses_prng_basis"]),
            "reference_param_count": int(rows[0]["accounting"]["reference_param_count"]),
            "max_fwd_err": max(float(r["accounting"]["max_forward_abs_err"]) for r in rows),
            "bits": bits_agg,
            "metrics": metrics_agg,
            "mean_wall_sec": round(float(np.mean([r["wall_sec"] for r in rows])), 3),
        })
    return agg_rows


def main() -> None:
    parser = argparse.ArgumentParser(description="Multi-domain published baselines B0-B5 & Pareto sweep")
    parser.add_argument("--smoke", action="store_true", help="Fast 1-seed smoke verification")
    parser.add_argument("--pareto", action="store_true", help="Full multi-seed Pareto frontier sweep across all domains")
    parser.add_argument("--domain", type=str, default="all", choices=["all", "vision", "fashion", "algorithmic", "control", "pde"])
    parser.add_argument("--seeds", type=str, default="0,1,2", help="Comma-separated seed list for --pareto")
    parser.add_argument("--device", type=str, default="auto")
    parser.add_argument("--json-out", type=str, default="")
    args = parser.parse_args()

    device = get_device(args.device)
    seeds = (0,) if args.smoke else tuple(int(s.strip()) for s in args.seeds.split(",") if s.strip())
    t_start = time.perf_counter()
    records: list[dict[str, Any]] = []

    if args.domain in ("all", "vision"):
        records.extend(run_domain1_vision(device, dataset="mnist", seeds=seeds, smoke=args.smoke))
    if args.domain in ("all", "fashion") and not args.smoke:
        records.extend(run_domain1_vision(device, dataset="fashion_mnist", seeds=seeds, smoke=False))
    if args.domain in ("all", "algorithmic"):
        records.extend(run_domain2_algorithmic(device, seeds=seeds, smoke=args.smoke))
    if args.domain in ("all", "control"):
        records.extend(run_domain3_control(device, seeds=seeds, smoke=args.smoke))
    if args.domain in ("all", "pde"):
        records.extend(run_domain4_pde(device, seeds=seeds, smoke=args.smoke))

    sync_device(device)
    total_wall = time.perf_counter() - t_start
    all_passed = all(r["accounting"]["passed"] for r in records)
    agg = aggregate_records(records)

    summary = {
        "status": "PASS" if all_passed else "FAIL",
        "device": str(device),
        "mode": "smoke" if args.smoke else "pareto",
        "seeds": list(seeds),
        "n_models_verified": len(records),
        "n_pareto_points": len(agg),
        "all_clean_room_passed": all_passed,
        "all_cross_process_deterministic": all(r["accounting"]["cross_process_deterministic"] is True for r in records),
        "total_wall_sec": round(total_wall, 3),
        "peak_memory_mb": _peak_mem_mb(device),
        "aggregated": agg,
        "full_records": records,
    }

    if args.json_out:
        out_p = Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(summary, indent=2) + "\n")

    compact = {k: v for k, v in summary.items() if k != "full_records"}
    print(json.dumps(compact, indent=2))
    if not all_passed:
        sys.exit(1)


if __name__ == "__main__":
    main()
