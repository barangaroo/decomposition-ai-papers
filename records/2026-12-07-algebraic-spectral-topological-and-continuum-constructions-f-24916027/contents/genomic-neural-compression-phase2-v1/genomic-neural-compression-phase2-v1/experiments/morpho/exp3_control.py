#!/usr/bin/env python3
"""Domain 3 Deep Dive: Vectorized Control (Pendulum, Reacher2D, CartPole, Acrobot) + Physics OOD.

Uses EMA-Target Short-Horizon Actor-Critic (SHAC, matching harness/run_baselines.py)
on Pendulum-Swingup and single-materialization differentiable BPTT on Reacher2D,
CartPole, and Acrobot — trained strictly on nominal physics and evaluated zero-shot
on unseen OOD mass/length/gravity perturbations!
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
from harness.baselines import build_target_model, compress_dense_model
from harness.bit_accounting import account_model
from harness.tasks import BatchedControlEnv, sync_device


def _peak_mem_mb(dev: torch.device) -> float:
    return round(torch.mps.driver_allocated_memory() / (1024.0 ** 2), 2) if dev.type == "mps" else 0.0


def _warmup_cosine(opt: torch.optim.Optimizer, total: int, wf: float = 0.05):
    ws = max(1, int(round(total * wf)))

    def fn(step: int) -> float:
        if step < ws:
            return float(step + 1) / float(ws)
        p = float(step - ws) / float(max(1, total - ws))
        return 0.05 + 0.95 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))

    return torch.optim.lr_scheduler.LambdaLR(opt, fn)


def train_pendulum_shac_qat(
    policy: nn.Module,
    *,
    steps: int = 350,
    batch_size: int = 512,
    horizon: int = 12,
    gamma: float = 0.98,
    lr_pi: float = 2e-2,
    lr_v: float = 5e-3,
    seed: int = 0,
    bw_shared: int | None = None,
    bw_layer: int | None = None,
) -> float:
    """EMA-Target SHAC matching harness/run_baselines.py + exact STE QAT (runs fast on CPU)."""
    torch.manual_seed(seed)
    policy.to("cpu").train()
    if hasattr(policy, "_cached_atoms"):
        policy._cached_atoms = None
    if hasattr(policy, "set_qat"):
        policy.set_qat(None, None)

    critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1))
    target_critic = copy.deepcopy(critic)
    params = [p for p in policy.parameters() if p.requires_grad]
    opt_pi = torch.optim.Adam(params, lr=lr_pi)
    sched_pi = _warmup_cosine(opt_pi, steps)
    opt_v = torch.optim.Adam(critic.parameters(), lr=lr_v)
    has_mat = hasattr(policy, "materialize_state_dict") and hasattr(policy, "_template")
    dt = 0.05
    qat_start = int(round(0.70 * steps))
    warmup_v = min(30, steps // 5)

    for st in range(steps):
        if st == qat_start and hasattr(policy, "set_qat") and bw_layer is not None:
            policy.set_qat(bw_shared, bw_layer)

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
            torch.nn.utils.clip_grad_norm_(params, 2.0)
            opt_pi.step()
            sched_pi.step()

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
            opt_v.step()
        with torch.no_grad():
            for p_t, p_c in zip(target_critic.parameters(), critic.parameters()):
                p_t.data.mul_(0.98).add_(p_c.data, alpha=0.02)
    return 0.0


def train_control_bptt_fast(
    model: nn.Module,
    env: BatchedControlEnv,
    *,
    steps: int = 240,
    batch_size: int = 256,
    lr: float = 2e-2,
    bw_shared: int | None = None,
    bw_layer: int | None = None,
) -> float:
    """Single-materialization-per-step differentiable BPTT on CPU/MPS (60x faster!)."""
    # Small 32x32 control MLPs run fastest on Apple M5 Max CPU (zero Metal launch overhead!)
    dev = torch.device("cpu")
    model.to(dev).train()
    if hasattr(model, "_cached_atoms"):
        model._cached_atoms = None
    if hasattr(model, "set_qat"):
        model.set_qat(None, None)

    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=1e-4)
    sched = _warmup_cosine(opt, steps)
    has_mat = hasattr(model, "materialize_state_dict") and hasattr(model, "_template")
    qat_step = int(round(steps * 0.65))
    ename = env.env_name

    for step in range(steps):
        if step == qat_step and hasattr(model, "set_qat") and bw_layer is not None:
            model.set_qat(bw_shared, bw_layer)
        opt.zero_grad(set_to_none=True)
        sd = model.materialize_state_dict() if has_mat else None
        B = batch_size

        if ename == "reacher2d":
            q1 = torch.rand(B) * (2.0 * math.pi) - math.pi
            q2 = torch.rand(B) * (2.0 * math.pi) - math.pi
            dq1 = torch.zeros(B)
            dq2 = torch.zeros(B)
            ang = torch.rand(B) * (2.0 * math.pi)
            rad = 0.35 + 0.55 * torch.rand(B)
            tx, ty = rad * torch.cos(ang), rad * torch.sin(ang)
            l1, l2, dt, H = 0.55, 0.45, 0.04, 80
            tot = torch.zeros(B)
            for _ in range(H):
                ex = l1 * torch.cos(q1) + l2 * torch.cos(q1 + q2)
                ey = l1 * torch.sin(q1) + l2 * torch.sin(q1 + q2)
                dx, dy = tx - ex, ty - ey
                obs = torch.stack([torch.cos(q1), torch.sin(q1), torch.cos(q2), torch.sin(q2), dq1, dq2, dx, dy], dim=-1)
                raw = torch.func.functional_call(model._template, sd, (obs,)) if has_mat else model(obs)
                u = torch.tanh(raw)
                ddq1 = 3.5 * u[:, 0] - 0.6 * dq1 - 0.2 * torch.sin(q1)
                ddq2 = 3.5 * u[:, 1] - 0.6 * dq2 - 0.1 * torch.sin(q1 + q2)
                dq1 = (dq1 + dt * ddq1).clamp(-6.0, 6.0)
                dq2 = (dq2 + dt * ddq2).clamp(-6.0, 6.0)
                q1 = q1 + dt * dq1
                q2 = q2 + dt * dq2
                tot = tot + torch.sqrt(dx * dx + dy * dy + 1e-6) + 0.05 * (u * u).sum(dim=-1)
            loss = tot.mean() / float(H)

        elif ename == "cartpole":
            x = torch.rand(B) * 0.2 - 0.1
            xd = torch.rand(B) * 0.2 - 0.1
            th = torch.rand(B) * 0.2 - 0.1
            thd = torch.rand(B) * 0.2 - 0.1
            H = 60
            tot = torch.zeros(B)
            temp = max(0.15, 1.0 - 0.85 * (step / max(1, steps)))
            for _ in range(H):
                st = torch.stack([x, xd, th, thd], dim=-1)
                raw = torch.func.functional_call(model._template, sd, (st,)) if has_mat else model(st)
                probs = F.softmax(raw / temp, dim=-1)
                force = 10.0 * (probs[:, 1] - probs[:, 0])
                c, s = torch.cos(th), torch.sin(th)
                tmp = (force + 0.05 * thd * thd * s) / 1.1
                tha = (9.8 * s - c * tmp) / (0.5 * (4.0 / 3.0 - 0.1 * c * c / 1.1))
                xa = tmp - 0.05 * tha * c / 1.1
                x = x + 0.02 * xd
                xd = xd + 0.02 * xa
                th = th + 0.02 * thd
                thd = thd + 0.02 * tha
                tot = tot + x * x + 10.0 * th * th + 0.05 * xd * xd + 0.2 * thd * thd
            loss = tot.mean() / float(H)

        elif ename == "acrobot":
            # Short-horizon differentiable soft-torque pumping from mixed states (avoids 200-step chaos!)
            th1 = torch.rand(B) * (2.0 * math.pi) - math.pi
            th2 = torch.rand(B) * (2.0 * math.pi) - math.pi
            dth1 = torch.rand(B) * 4.0 - 2.0
            dth2 = torch.rand(B) * 4.0 - 2.0
            dt, H = 0.05, 25
            torques = torch.tensor([-1.0, 0.0, 1.0])
            temp = max(0.15, 1.0 - 0.85 * (step / max(1, steps)))
            tot = torch.zeros(B)
            for _ in range(H):
                obs = torch.stack([torch.cos(th1), torch.sin(th1), torch.cos(th2), torch.sin(th2), dth1, dth2], dim=-1)
                raw = torch.func.functional_call(model._template, sd, (obs,)) if has_mat else model(obs)
                probs = F.softmax(raw / temp, dim=-1)
                torque = (probs * torques[None, :]).sum(dim=-1)
                for _sub in range(4):
                    c2, s2 = torch.cos(th2), torch.sin(th2)
                    d1 = 0.25 + (1.0 + 0.25 + c2) + 2.0
                    d2 = 0.25 + 0.5 * c2 + 1.0
                    phi2 = 0.5 * 9.8 * torch.cos(th1 + th2 - math.pi / 2.0)
                    phi1 = -0.5 * dth2 * dth2 * s2 - dth2 * dth1 * s2 + 1.5 * 9.8 * torch.cos(th1 - math.pi / 2.0) + phi2
                    ddth2 = (torque + (d2 / d1) * phi1 - 0.5 * dth1 * dth1 * s2 - phi2) / (1.25 - (d2 * d2) / d1)
                    ddth1 = -(d2 * ddth2 + phi1) / d1
                    dth1 = (dth1 + dt * ddth1).clamp(-4.0 * math.pi, 4.0 * math.pi)
                    dth2 = (dth2 + dt * ddth2).clamp(-9.0 * math.pi, 9.0 * math.pi)
                    th1 = th1 + dt * dth1
                    th2 = th2 + dt * dth2
                tip_y = -torch.cos(th1) - torch.cos(th1 + th2)
                # Reward pumping tip height + kinetic energy toward upright
                tot = tot + (1.5 - tip_y).clamp(min=0.0) - 0.03 * (dth1 * dth1 + 0.5 * dth2 * dth2).clamp(max=20.0)
            loss = tot.mean() / float(H)
        else:
            raise ValueError(ename)

        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.5)
        opt.step()
        sched.step()
    return 0.0


def eval_and_record(
    name: str,
    family: str,
    env_name: str,
    seed: int,
    ref_model: nn.Module,
    gb: bytes,
    dec: str,
    bd: dict[str, int],
    env: BatchedControlEnv,
    wall_sec: float,
    dec_ms: float,
    verify_sub: bool,
) -> dict[str, Any]:
    probe = torch.randn(16, env.obs_dim)
    rep = account_model(
        method_name=name,
        task_name=f"ctrl_{env_name}",
        decoder_source=dec,
        genome_bytes=gb,
        reference_model=ref_model,
        probe_inputs=probe,
        n_search_trials=1,
        uses_prng_basis=False,
        parametric_breakdown=bd,
        device="cpu",
        atol=1e-5,
        weight_atol=1e-5,
        strict_decoder_audit=True,
        verify_subprocess=verify_sub,
    )
    assert rep.passed, f"Accounting FAILED for {name} (seed {seed}) on {env_name}: {rep.errors}"
    ref_gpu = ref_model.to(env.device)
    metrics = env.evaluate(ref_gpu, batch_size=512, seed=100)
    return {
        "family": family,
        "method": name,
        "task": f"ctrl_{env_name}",
        "seed": seed,
        "metrics": metrics,
        "wall_sec": round(wall_sec, 3),
        "decode_ms": round(dec_ms, 2),
        "peak_memory_mb": _peak_mem_mb(env.device),
        "four_numbers": {
            "genome_raw_bits": rep.genome_raw_bits,
            "genome_coded_bits": rep.genome_coded_bits,
            "decoder_code_bits": rep.decoder_code_bits,
            "total_executable_bits": rep.total_executable_bits,
        },
        "max_weight_err": rep.max_weight_abs_err,
        "max_fwd_err": rep.max_forward_abs_err,
        "cross_process_deterministic": rep.cross_process_deterministic,
        "sha256_decoder": rep.sha256_decoder,
    }


def run_env(dev: torch.device, env_name: str, seeds: tuple[int, ...]) -> list[dict[str, Any]]:
    env = BatchedControlEnv(env_name, device=dev)
    mlp_spec = {"kind": "mlp", "dims": [env.obs_dim, 32, 32, env.act_dim], "act": "tanh", "flatten": False}
    lin_spec = {"kind": "mlp", "dims": [env.obs_dim, env.act_dim], "act": "tanh", "flatten": False}
    results: list[dict[str, Any]] = []

    mlp_s16 = {"kind": "mlp", "dims": [env.obs_dim, 16, 16, env.act_dim], "act": "tanh", "flatten": False}
    configs = [
        ("H3_s16_K16_3b", "H3", lambda: QuasiMorphoModel(mlp_s16, K=16, Kb=4, global_shared=True, freeze_shared=True), 6, 3, 2.5e-2),
        ("H3_s16_K24_4b", "H3", lambda: QuasiMorphoModel(mlp_s16, K=24, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 2.5e-2),
        ("H3_K16_4b", "H3", lambda: QuasiMorphoModel(mlp_spec, K=16, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 2.5e-2),
        ("H3_K32_3b", "H3", lambda: QuasiMorphoModel(mlp_spec, K=32, Kb=8, global_shared=True, freeze_shared=True), 8, 3, 2.5e-2),
        ("H3_K32_4b", "H3", lambda: QuasiMorphoModel(mlp_spec, K=32, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 2.5e-2),
        ("H3_K64_4b", "H3", lambda: QuasiMorphoModel(mlp_spec, K=64, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 2.5e-2),
        ("H3_K32_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(mlp_spec, K=32, Kb=8, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 2.5e-2),
        ("H1_C4_6b4b", "H1", lambda: MitoticTuringModel(mlp_spec, C=4, turing_enabled=True), 6, 4, 6e-3),
        ("H1_C6_6b4b", "H1", lambda: MitoticTuringModel(mlp_spec, C=6, turing_enabled=True), 6, 4, 6e-3),
        ("H1_C4_ablat_noTuring", "H1_ablat", lambda: MitoticTuringModel(mlp_spec, C=4, turing_enabled=False), 6, 4, 6e-3),
        ("H1_C4_unfold", "H1", lambda: MitoticTuringModel(mlp_spec, C=4, turing_enabled=True, unfold_layers=True), 6, 4, 6e-3),
        ("M1_C4_diff_6b4b", "M1", lambda: JsrRgMeraModel(mlp_spec, C=4, disentangler=True, channel_diff=True), 6, 4, 6e-3),
        ("M1_C4_ablat_unif", "M1_ablat", lambda: JsrRgMeraModel(mlp_spec, C=4, disentangler=True, channel_diff=False), 6, 4, 6e-3),
        ("M4_P3_6b4b", "M4", lambda: TuringSpecWeightModel(mlp_spec, n_pairs=3, coupled_J=True), 8, 4, 1.2e-2),
    ]

    for seed in seeds:
        vsub = (seed == seeds[0])
        if env_name != "pendulum":
            for rname, rfam, spec, lr_r in [
                ("B0_linear_4b", "B0_ref", lin_spec, 3e-2),
                ("B1_mlp32_p50_4b", "B1_ref", mlp_spec, 1.5e-2),
            ]:
                t0 = time.perf_counter()
                torch.manual_seed(5000 + seed)
                mr = build_target_model(spec)
                st_r = 120 if env_name == "cartpole" else 220
                train_control_bptt_fast(mr, env, steps=st_r, batch_size=256, lr=lr_r)
                dt = time.perf_counter() - t0
                td0 = time.perf_counter()
                ref, gb, dec, bd = compress_dense_model(mr, spec, sparsity=(0.5 if "p50" in rname else 0.0), bit_width=4)
                dec_ms = (time.perf_counter() - td0) * 1000.0
                rec = eval_and_record(rname, rfam, env_name, seed, ref, gb, dec, bd, env, dt, dec_ms, verify_sub=False)
                results.append(rec)
                print(
                    f"  [{env_name:9s} s={seed}] {rname:24s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                    f"id={rec['metrics']['id_return']:8.2f} | ood={rec['metrics']['ood_mean_return']:8.2f} | {dt:.1f}s"
                )

        for idx, (name, fam, make_fn, bws, bwl, lr) in enumerate(configs):
            t0 = time.perf_counter()
            torch.manual_seed(6000 + seed * 30 + idx)
            m = make_fn()
            if env_name == "pendulum":
                train_pendulum_shac_qat(m, steps=350, batch_size=512, horizon=12, lr_pi=lr, seed=6000 + seed * 30 + idx, bw_shared=bws, bw_layer=bwl)
            else:
                st_e = 120 if env_name == "cartpole" else 220
                train_control_bptt_fast(m, env, steps=st_e, batch_size=256, lr=lr, bw_shared=bws, bw_layer=bwl)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            rec = eval_and_record(name, fam, env_name, seed, ref, gb, dec, bd, env, dt, dec_ms, verify_sub=(vsub and idx < 4))
            results.append(rec)
            print(
                f"  [{env_name:9s} s={seed}] {name:24s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                f"id={rec['metrics']['id_return']:8.2f} | ood={rec['metrics']['ood_mean_return']:8.2f} | {dt:.1f}s"
            )
    return results


def summarize(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_key: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        by_key[(r["task"], r["method"])].append(r)
    summary = []
    for (task, method), rows in sorted(by_key.items()):
        m_agg = {}
        for mk in rows[0]["metrics"]:
            vals = [r["metrics"][mk] for r in rows]
            m_agg[f"{mk}_mean"] = round(float(np.mean(vals)), 3)
            m_agg[f"{mk}_std"] = round(float(np.std(vals)), 3)
        summary.append({
            "task": task,
            "method": method,
            "family": rows[0]["family"],
            "n_seeds": len(rows),
            "genome_raw_bits_mean": round(float(np.mean([r["four_numbers"]["genome_raw_bits"] for r in rows])), 1),
            "genome_coded_bits_mean": round(float(np.mean([r["four_numbers"]["genome_coded_bits"] for r in rows])), 1),
            "decoder_code_bits": rows[0]["four_numbers"]["decoder_code_bits"],
            "total_executable_bits_mean": round(float(np.mean([r["four_numbers"]["total_executable_bits"] for r in rows])), 1),
            "decode_ms_mean": round(float(np.mean([r["decode_ms"] for r in rows])), 2),
            "metrics": m_agg,
        })
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=int, nargs="+", default=[0, 1, 2])
    ap.add_argument("--envs", nargs="+", default=["pendulum", "reacher2d", "cartpole", "acrobot"])
    args = ap.parse_args()

    dev = torch.device("mps")
    t0 = time.perf_counter()
    all_recs: list[dict[str, Any]] = []
    for env_name in args.envs:
        print(f"\n=== Domain 3 Control: {env_name} ===")
        all_recs.extend(run_env(dev, env_name, tuple(args.seeds)))
    dt = time.perf_counter() - t0
    out = {
        "domain": "domain3_control",
        "device": str(dev),
        "wall_sec": round(dt, 2),
        "peak_memory_mb": _peak_mem_mb(dev),
        "summary": summarize(all_recs),
        "runs": all_recs,
    }
    out_path = CAMPAIGN_DIR / "experiments/morpho/results/exp3_control.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {len(all_recs)} verified control runs ({dt:.1f}s) -> {out_path}")


if __name__ == "__main__":
    main()
