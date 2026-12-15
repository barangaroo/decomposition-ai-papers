#!/usr/bin/env python3
"""Domain 3 (Vectorized Control): Pendulum-Swingup, Reacher2D, CartPole, Acrobot.

Uses EMA-Target Short-Horizon Actor-Critic (SHAC) — pure RL from differentiable
physics rewards (zero teacher cheating, zero chaotic long-horizon BPTT explosion,
matching the exact training protocol of harness/run_baselines.py) — to evaluate:
  - M2: Zero-PRNG GF(2^m) Gold-Trace FWHT & Theorem-1 Char-2 Cauchy-Trace W_{K,m}
  - H2: Weil-Butterfly Spectral Compiler (full & Cross-Layer Shared Spectral DNA)
  - M7: Parametric Orthogonal Butterfly (Comp-Butterfly, no chirp/DHT)
  - M3: Walsh-Hartley Spectral Generator
in the ultra-compact ~250-1,200 genome_coded_bits regime with zero-shot gravity,
mass, and length OOD perturbations.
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
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

SPECTRAL_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = SPECTRAL_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from experiments.spectral.spectral_engines import (
    H2WeilButterflyNet,
    M2WeilSubspaceNet,
    M3HartleySpectralNet,
    peak_mem_mb,
    verify_and_account,
)
from harness.tasks import BatchedControlEnv, get_device, sync_device


def _make_pi_opt(model: nn.Module, lr: float) -> torch.optim.Optimizer:
    if isinstance(model, M2WeilSubspaceNet):
        pgs: list[dict[str, Any]] = [
            {"params": [model.z], "lr": lr},
            {"params": [model.z_scale], "lr": 5e-3},
        ]
        if model.gains is not None:
            pgs.append({"params": [model.gains], "lr": 1.5e-2})
            if model.g_scale is not None:
                pgs.append({"params": [model.g_scale], "lr": 3e-3})
        return torch.optim.Adam(pgs)
    return torch.optim.Adam([p for p in model.parameters() if p.requires_grad], lr=lr)


def _entropy_reg(model: nn.Module, reg: float) -> torch.Tensor:
    if reg <= 0.0 or not hasattr(model, "z"):
        return torch.zeros((), device=next(model.parameters()).device)
    sc = model.z_scale.detach().abs().clamp(min=1e-4) if getattr(model, "qat_bw", None) else model.z.detach().std().clamp(min=1e-3)
    return reg * (model.z.abs() / sc).mean()


def _shac_update_critic(
    critic: nn.Module,
    target_critic: nn.Module,
    opt_v: torch.optim.Optimizer,
    obs_buf: list[torch.Tensor],
    rew_buf: list[torch.Tensor],
    last_obs: torch.Tensor,
    gamma: float,
    critic_iters: int = 3,
) -> None:
    with torch.no_grad():
        ret = target_critic(last_obs.detach()).squeeze(-1)
        targets = []
        for r_t in reversed(rew_buf):
            ret = r_t + gamma * ret
            targets.append(ret)
        targets.reverse()
        all_obs = torch.cat(obs_buf, dim=0)
        all_tgt = torch.cat(targets, dim=0)
    for _ in range(critic_iters):
        opt_v.zero_grad(set_to_none=True)
        v_loss = F.mse_loss(critic(all_obs).squeeze(-1), all_tgt)
        v_loss.backward()
        torch.nn.utils.clip_grad_norm_(critic.parameters(), 5.0)
        opt_v.step()
    with torch.no_grad():
        for p, tp in zip(critic.parameters(), target_critic.parameters()):
            tp.mul_(0.95).add_(p, alpha=0.05)


def train_pendulum_shac(
    model: nn.Module,
    train_dev: torch.device,
    *,
    steps: int = 420,
    batch_size: int = 512,
    horizon: int = 12,
    gamma: float = 0.98,
    lr: float = 2e-2,
    lr_v: float = 5e-3,
    qat_bw: int | None = None,
    qat_start_frac: float = 0.72,
    ent_reg: float = 0.0,
) -> float:
    """EMA-Target SHAC on Pendulum-Swingup (exact physics, zero teacher cheating)."""
    model.to(train_dev).train()
    if hasattr(model, "qat_bw"):
        model.qat_bw = None
    critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1)).to(train_dev)
    target_critic = copy.deepcopy(critic)
    params = [p for p in model.parameters() if p.requires_grad]
    opt_pi = _make_pi_opt(model, lr)
    opt_v = torch.optim.Adam(critic.parameters(), lr=lr_v)
    sched_pi = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pi, T_max=steps, eta_min=lr * 0.08)
    dt = 0.05
    qstep = int(round(steps * 0.68))
    warmup_v = min(30, steps // 6)
    last_obj = 0.0

    for st in range(steps):
        if qat_bw is not None and st == qstep and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)

        th = torch.rand(batch_size, device=train_dev) * (2.0 * math.pi) - math.pi
        thdot = torch.rand(batch_size, device=train_dev) * 14.0 - 7.0

        opt_pi.zero_grad(set_to_none=True)
        sd = model.materialize_state_dict()
        obs_buf: list[torch.Tensor] = []
        rew_buf: list[torch.Tensor] = []
        disc = 1.0
        obj = torch.zeros(batch_size, device=train_dev)
        for _ in range(horizon):
            obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
            obs_buf.append(obs.detach())
            raw_u = torch.func.functional_call(model._template, sd, (obs,))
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
            actor_loss = -(obj + disc * v_end).mean() + _entropy_reg(model, ent_reg)
            actor_loss.backward()
            torch.nn.utils.clip_grad_norm_(params, 2.0)
            opt_pi.step()
            sched_pi.step()
            last_obj = float(actor_loss.detach().item())
        _shac_update_critic(critic, target_critic, opt_v, obs_buf, rew_buf, last_obs, gamma)
    return last_obj


def train_reacher2d_shac(
    model: nn.Module,
    train_dev: torch.device,
    *,
    steps: int = 320,
    batch_size: int = 512,
    horizon: int = 16,
    gamma: float = 0.97,
    lr: float = 2e-2,
    lr_v: float = 5e-3,
    qat_bw: int | None = None,
    qat_start_frac: float = 0.72,
    ent_reg: float = 0.0,
) -> float:
    """EMA-Target SHAC on Reacher2D (exact physics, zero teacher cheating)."""
    model.to(train_dev).train()
    if hasattr(model, "qat_bw"):
        model.qat_bw = None
    critic = nn.Sequential(nn.Linear(8, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1)).to(train_dev)
    target_critic = copy.deepcopy(critic)
    params = [p for p in model.parameters() if p.requires_grad]
    opt_pi = _make_pi_opt(model, lr)
    opt_v = torch.optim.Adam(critic.parameters(), lr=lr_v)
    sched_pi = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pi, T_max=steps, eta_min=lr * 0.08)
    dt = 0.04
    l1, l2 = 0.55, 0.45
    qstep = int(round(steps * 0.68))
    warmup_v = min(25, steps // 6)
    last_obj = 0.0

    for st in range(steps):
        if qat_bw is not None and st == qstep and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)

        q1 = torch.rand(batch_size, device=train_dev) * (2.0 * math.pi) - math.pi
        q2 = torch.rand(batch_size, device=train_dev) * (2.0 * math.pi) - math.pi
        dq1 = torch.rand(batch_size, device=train_dev) * 6.0 - 3.0
        dq2 = torch.rand(batch_size, device=train_dev) * 6.0 - 3.0
        ang = torch.rand(batch_size, device=train_dev) * (2.0 * math.pi)
        rad = 0.35 + 0.55 * torch.rand(batch_size, device=train_dev)
        tx, ty = rad * torch.cos(ang), rad * torch.sin(ang)

        opt_pi.zero_grad(set_to_none=True)
        sd = model.materialize_state_dict()
        obs_buf: list[torch.Tensor] = []
        rew_buf: list[torch.Tensor] = []
        disc = 1.0
        obj = torch.zeros(batch_size, device=train_dev)
        for _ in range(horizon):
            ex = l1 * torch.cos(q1) + l2 * torch.cos(q1 + q2)
            ey = l1 * torch.sin(q1) + l2 * torch.sin(q1 + q2)
            dx, dy = tx - ex, ty - ey
            obs = torch.stack([torch.cos(q1), torch.sin(q1), torch.cos(q2), torch.sin(q2), dq1, dq2, dx, dy], dim=-1)
            obs_buf.append(obs.detach())
            u = torch.tanh(torch.func.functional_call(model._template, sd, (obs,)))
            dist = torch.sqrt(dx * dx + dy * dy + 1e-6)
            r = -(dist + 0.05 * (u * u).sum(dim=-1))
            rew_buf.append(r.detach())
            obj = obj + disc * r
            disc *= gamma
            ddq1 = 3.5 * u[:, 0] - 0.6 * dq1 - 0.2 * torch.sin(q1)
            ddq2 = 3.5 * u[:, 1] - 0.6 * dq2 - 0.1 * torch.sin(q1 + q2)
            dq1 = (dq1 + dt * ddq1).clamp(-6.0, 6.0)
            dq2 = (dq2 + dt * ddq2).clamp(-6.0, 6.0)
            q1 = q1 + dt * dq1
            q2 = q2 + dt * dq2

        ex = l1 * torch.cos(q1) + l2 * torch.cos(q1 + q2)
        ey = l1 * torch.sin(q1) + l2 * torch.sin(q1 + q2)
        last_obs = torch.stack([torch.cos(q1), torch.sin(q1), torch.cos(q2), torch.sin(q2), dq1, dq2, tx - ex, ty - ey], dim=-1)
        if st >= warmup_v:
            v_end = target_critic(last_obs).squeeze(-1)
            actor_loss = -(obj + disc * v_end).mean() + _entropy_reg(model, ent_reg)
            actor_loss.backward()
            torch.nn.utils.clip_grad_norm_(params, 2.0)
            opt_pi.step()
            sched_pi.step()
            last_obj = float(actor_loss.detach().item())
        _shac_update_critic(critic, target_critic, opt_v, obs_buf, rew_buf, last_obs, gamma)
    return last_obj


def train_cartpole_shac(
    model: nn.Module,
    train_dev: torch.device,
    *,
    steps: int = 240,
    batch_size: int = 512,
    horizon: int = 20,
    gamma: float = 0.97,
    lr: float = 2e-2,
    lr_v: float = 5e-3,
    qat_bw: int | None = None,
    qat_start_frac: float = 0.72,
    ent_reg: float = 0.0,
) -> float:
    """EMA-Target SHAC on CartPole with smooth tanh-relaxed discrete bang-bang force."""
    model.to(train_dev).train()
    if hasattr(model, "qat_bw"):
        model.qat_bw = None
    critic = nn.Sequential(nn.Linear(4, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1)).to(train_dev)
    target_critic = copy.deepcopy(critic)
    params = [p for p in model.parameters() if p.requires_grad]
    opt_pi = _make_pi_opt(model, lr)
    opt_v = torch.optim.Adam(critic.parameters(), lr=lr_v)
    sched_pi = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pi, T_max=steps, eta_min=lr * 0.08)
    qstep = int(round(steps * 0.68))
    warmup_v = min(20, steps // 6)
    last_obj = 0.0

    for st in range(steps):
        if qat_bw is not None and st == qstep and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)

        x = torch.rand(batch_size, device=train_dev) * 2.0 - 1.0
        xd = torch.rand(batch_size, device=train_dev) * 2.0 - 1.0
        th = torch.rand(batch_size, device=train_dev) * 0.40 - 0.20
        thd = torch.rand(batch_size, device=train_dev) * 1.6 - 0.8
        temp_s = 3.0 + 7.0 * (st / float(max(1, steps)))

        opt_pi.zero_grad(set_to_none=True)
        sd = model.materialize_state_dict()
        obs_buf: list[torch.Tensor] = []
        rew_buf: list[torch.Tensor] = []
        disc = 1.0
        obj = torch.zeros(batch_size, device=train_dev)
        for _ in range(horizon):
            obs = torch.stack([x, xd, th, thd], dim=-1)
            obs_buf.append(obs.detach())
            logits = torch.func.functional_call(model._template, sd, (obs,))
            force = 10.0 * torch.tanh(temp_s * (logits[:, 1] - logits[:, 0]))
            c, s = torch.cos(th), torch.sin(th)
            tmp = (force + 0.05 * thd * thd * s) / 1.1
            thacc = (9.8 * s - c * tmp) / (0.5 * (4.0 / 3.0 - 0.1 * c * c / 1.1))
            xacc = tmp - 0.05 * thacc * c / 1.1
            x = (x + 0.02 * xd).clamp(-4.0, 4.0)
            xd = (xd + 0.02 * xacc).clamp(-10.0, 10.0)
            th = (th + 0.02 * thd).clamp(-1.5, 1.5)
            thd = (thd + 0.02 * thacc).clamp(-10.0, 10.0)
            r = -(10.0 * th * th + 0.25 * x * x + 0.1 * thd * thd + 0.05 * xd * xd)
            rew_buf.append(r.detach())
            obj = obj + disc * r
            disc *= gamma

        last_obs = torch.stack([x, xd, th, thd], dim=-1)
        if st >= warmup_v:
            v_end = target_critic(last_obs).squeeze(-1)
            actor_loss = -(obj + disc * v_end).mean() + _entropy_reg(model, ent_reg)
            actor_loss.backward()
            torch.nn.utils.clip_grad_norm_(params, 2.0)
            opt_pi.step()
            sched_pi.step()
            last_obj = float(actor_loss.detach().item())
        _shac_update_critic(critic, target_critic, opt_v, obs_buf, rew_buf, last_obs, gamma)
    return last_obj


def train_acrobot_shac(
    model: nn.Module,
    train_dev: torch.device,
    *,
    steps: int = 300,
    batch_size: int = 512,
    horizon: int = 12,
    gamma: float = 0.98,
    lr: float = 2e-2,
    lr_v: float = 5e-3,
    qat_bw: int | None = None,
    qat_start_frac: float = 0.72,
    ent_reg: float = 0.0,
) -> float:
    """EMA-Target SHAC on Acrobot-Swingup with exact 4-substep dynamics."""
    model.to(train_dev).train()
    if hasattr(model, "qat_bw"):
        model.qat_bw = None
    critic = nn.Sequential(nn.Linear(6, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1)).to(train_dev)
    target_critic = copy.deepcopy(critic)
    params = [p for p in model.parameters() if p.requires_grad]
    opt_pi = _make_pi_opt(model, lr)
    opt_v = torch.optim.Adam(critic.parameters(), lr=lr_v)
    sched_pi = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pi, T_max=steps, eta_min=lr * 0.08)
    qstep = int(round(steps * 0.68))
    warmup_v = min(25, steps // 6)
    torques = torch.tensor([-1.0, 0.0, 1.0], device=train_dev)
    last_obj = 0.0

    for st in range(steps):
        if qat_bw is not None and st == qstep and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)

        th1 = torch.rand(batch_size, device=train_dev) * (2.0 * math.pi) - math.pi
        th2 = torch.rand(batch_size, device=train_dev) * (2.0 * math.pi) - math.pi
        dth1 = torch.rand(batch_size, device=train_dev) * 8.0 - 4.0
        dth2 = torch.rand(batch_size, device=train_dev) * 10.0 - 5.0
        temp_s = 2.0 + 6.0 * (st / float(max(1, steps)))

        opt_pi.zero_grad(set_to_none=True)
        sd = model.materialize_state_dict()
        obs_buf: list[torch.Tensor] = []
        rew_buf: list[torch.Tensor] = []
        disc = 1.0
        obj = torch.zeros(batch_size, device=train_dev)
        for _ in range(horizon):
            obs = torch.stack([torch.cos(th1), torch.sin(th1), torch.cos(th2), torch.sin(th2), dth1, dth2], dim=-1)
            obs_buf.append(obs.detach())
            probs = F.softmax(temp_s * torch.func.functional_call(model._template, sd, (obs,)), dim=-1)
            torque = (probs * torques[None]).sum(-1)
            for _sub in range(4):
                c2, s2 = torch.cos(th2), torch.sin(th2)
                d1 = 3.5 + c2
                d2 = 1.25 + 0.5 * c2
                phi2 = 4.9 * torch.cos(th1 + th2 - 0.5 * math.pi)
                phi1 = -0.5 * dth2 * dth2 * s2 - dth2 * dth1 * s2 + 14.7 * torch.cos(th1 - 0.5 * math.pi) + phi2
                dd2 = (torque + (d2 / d1) * phi1 - 0.5 * dth1 * dth1 * s2 - phi2) / (1.25 - (d2 * d2) / d1)
                dd1 = -(d2 * dd2 + phi1) / d1
                dth1 = (dth1 + 0.05 * dd1).clamp(-4.0 * math.pi, 4.0 * math.pi)
                dth2 = (dth2 + 0.05 * dd2).clamp(-9.0 * math.pi, 9.0 * math.pi)
                th1 = th1 + 0.05 * dth1
                th2 = th2 + 0.05 * dth2
            tip_y = -torch.cos(th1) - torch.cos(th1 + th2)
            # Smooth reward maximizing tip height toward +1.5 and crossing +1.0 fast
            r = tip_y + 2.0 * torch.sigmoid(4.0 * (tip_y - 1.0))
            rew_buf.append(r.detach())
            obj = obj + disc * r
            disc *= gamma

        last_obs = torch.stack([torch.cos(th1), torch.sin(th1), torch.cos(th2), torch.sin(th2), dth1, dth2], dim=-1)
        if st >= warmup_v:
            v_end = target_critic(last_obs).squeeze(-1)
            actor_loss = -(obj + disc * v_end).mean() + _entropy_reg(model, ent_reg)
            actor_loss.backward()
            torch.nn.utils.clip_grad_norm_(params, 2.0)
            opt_pi.step()
            sched_pi.step()
            last_obj = float(actor_loss.detach().item())
        _shac_update_critic(critic, target_critic, opt_v, obs_buf, rew_buf, last_obs, gamma)
    return last_obj


def run_control_sweep(
    seeds: tuple[int, ...],
    eval_device: torch.device,
    env_names: tuple[str, ...] = ("pendulum", "reacher2d", "cartpole", "acrobot"),
    fast: bool = False,
) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    # Match harness/run_baselines.py: train tiny 1,217-param SHAC policies on CPU
    # (10x faster than Metal dispatch overhead on 32x32 nets), evaluate vectorized rollouts on MPS!
    train_dev = torch.device("cpu")

    env_specs = {
        "pendulum": ([3, 32, 32, 1], train_pendulum_shac, 260 if fast else 480),
        "reacher2d": ([8, 32, 32, 2], train_reacher2d_shac, 200 if fast else 340),
        "cartpole": ([4, 16, 16, 2], train_cartpole_shac, 140 if fast else 240),
        "acrobot": ([6, 32, 32, 3], train_acrobot_shac, 180 if fast else 320),
    }

    for ename in env_names:
        dims, train_fn, n_steps = env_specs[ename]
        env = BatchedControlEnv(ename, device=eval_device)
        probe = torch.randn(16, env.obs_dim)
        arch = {"kind": "mlp", "dims": dims, "act": "tanh", "flatten": False}
        arch_s = {"kind": "mlp", "dims": [dims[0], 16, 16, dims[-1]], "act": "tanh", "flatten": False}

        cfgs = [
            {"name": "M2_Cauchy64_d64_3b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=64, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 3, "lr": 6e-2, "ent": 0.0},
            {"name": "M2_Cauchy64_d64_4b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=64, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 4, "lr": 6e-2, "ent": 0.0},
            {"name": "M2_Cauchy64_d96_3b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=96, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 3, "lr": 6e-2, "ent": 0.0},
            {"name": "M2_Cauchy64_d128_3b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 3, "lr": 6e-2, "ent": 0.0},
            {"name": "M2_Cauchy64_d128_4b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 4, "lr": 5e-2, "ent": 0.0},
            {"name": "M2_Cauchy64_d192_4b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=192, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 4, "lr": 5e-2, "ent": 0.0},
            {"name": "M2_Gold_d64_3b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=64, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 6e-2, "ent": 0.0},
            {"name": "M2_Gold_d128_4b", "fam": "M2", "arch": arch, "kw": dict(subspace_dim=128, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 4, "lr": 5e-2, "ent": 0.0},
            {"name": "H2_sharedDNA_6b", "fam": "H2", "arch": arch, "kw": dict(sweeps=1, n_freq=2, q_diag=3, chirp_on=True, dht_on=False, shared_dna=True), "bw": 6, "lr": 1.5e-2, "ent": 0.0},
            {"name": "H2_full_6b", "fam": "H2", "arch": arch, "kw": dict(sweeps=1, n_freq=2, q_diag=4, chirp_on=True, dht_on=True, shared_dna=False), "bw": 6, "lr": 1.5e-2, "ent": 0.0},
            {"name": "M7_nochirp_6b", "fam": "H2", "arch": arch, "kw": dict(sweeps=1, n_freq=2, q_diag=4, chirp_on=False, dht_on=False, shared_dna=False), "bw": 6, "lr": 1.5e-2, "ent": 0.0},
            {"name": "M3_hartley_6b", "fam": "M3", "arch": arch_s, "kw": dict(k_atoms=4, r_defect=0, cayley_dht_mode=False, shared_freq=True), "bw": 6, "lr": 1.5e-2, "ent": 0.0},
        ]

        for ci, cfg in enumerate(cfgs):
            for si, seed in enumerate(seeds):
                torch.manual_seed(30000 + ci * 100 + seed)
                t0 = time.perf_counter()
                if cfg["fam"] == "M2":
                    model = M2WeilSubspaceNet(cfg["arch"], device=train_dev, **cfg["kw"]).to(train_dev)
                elif cfg["fam"] == "H2":
                    model = H2WeilButterflyNet(cfg["arch"], **cfg["kw"]).to(train_dev)
                else:
                    model = M3HartleySpectralNet(cfg["arch"], **cfg["kw"]).to(train_dev)

                train_fn(model, train_dev, steps=n_steps, lr=cfg["lr"], qat_bw=cfg["bw"], ent_reg=cfg["ent"])
                dt = time.perf_counter() - t0
                ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"])
                metrics = env.evaluate(ref_cpu.to(eval_device), batch_size=512, seed=100)
                sync_device(eval_device)
                rec = verify_and_account(
                    cfg["name"],
                    f"ctrl_{ename}",
                    ref_cpu.cpu(),
                    gb,
                    dec_src,
                    bd,
                    probe,
                    metrics,
                    dt,
                    eval_device,
                    seed=seed,
                    verify_subprocess=(si == 0 and ename == "pendulum"),
                )
                records.append(rec)
                fn = rec["four_numbers"]
                print(
                    f"[ctrl_{ename:9s}|s={seed}] {cfg['name']:20s} | coded={fn['genome_coded_bits']:4d} b "
                    f"(raw={fn['genome_raw_bits']:4d}) | ID={metrics['id_return']:8.2f} "
                    f"OOD={metrics['ood_mean_return']:8.2f} (min={metrics['ood_min_return']:8.2f}) | {dt:4.1f}s",
                    flush=True,
                )
    return records


def aggregate(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    grp = defaultdict(list)
    for r in records:
        grp[(r["task"], r["method"])].append(r)
    out = []
    for (task, method), rows in sorted(grp.items()):
        def ms(vs):
            a = np.asarray(vs, dtype=np.float64)
            sd = float(a.std(ddof=1)) if len(a) > 1 else 0.0
            return {"mean": round(float(a.mean()), 4), "std": round(sd, 4)}
        mks = sorted(rows[0]["metrics"].keys())
        out.append({
            "task": task,
            "method": method,
            "n_seeds": len(rows),
            "bits": {k: ms([r["four_numbers"][k] for r in rows]) for k in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits")},
            "metrics": {mk: ms([r["metrics"][mk] for r in rows]) for mk in mks},
            "mean_wall_sec": round(float(np.mean([r["wall_sec"] for r in rows])), 2),
        })
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=str, default="0,1,2")
    ap.add_argument("--envs", type=str, default="pendulum,reacher2d,cartpole,acrobot")
    ap.add_argument("--fast", action="store_true")
    ap.add_argument("--json-out", type=str, default=str(SPECTRAL_DIR / "results" / "control_results.json"))
    args = ap.parse_args()
    dev = get_device("auto")
    seeds = tuple(int(s) for s in args.seeds.split(",") if s.strip())
    envs = tuple(e.strip() for e in args.envs.split(",") if e.strip())
    t0 = time.perf_counter()
    recs = run_control_sweep(seeds, dev, env_names=envs, fast=args.fast)
    out = {
        "domain": "control",
        "device": str(dev),
        "seeds": list(seeds),
        "envs": list(envs),
        "total_wall_sec": round(time.perf_counter() - t0, 2),
        "peak_memory_mb": peak_mem_mb(dev),
        "aggregated": aggregate(recs),
        "records": recs,
    }
    p = Path(args.json_out)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved {len(recs)} verified Control records to {p} ({out['total_wall_sec']}s)")


if __name__ == "__main__":
    main()
