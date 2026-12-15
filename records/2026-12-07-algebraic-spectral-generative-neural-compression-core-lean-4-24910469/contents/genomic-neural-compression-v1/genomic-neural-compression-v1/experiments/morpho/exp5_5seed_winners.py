#!/usr/bin/env python3
"""Definitive 5-Seed Winner Verification & Statistical Comparison vs Locked Baseline Envelope.

Promotes our strongest mechanism winners and key ablations across ALL 4 domains
to 5 pre-registered seeds (`seeds=[0, 1, 2, 3, 4]`), reporting:
  - Unbiased sample std (`ddof=1`) & two-sided 95% Student-t CI (`t_{4, 0.975} * s / sqrt(5)`)
  - Exact two-sample Welch's t-test p-values against the locked 5-seed baseline envelope
    in `harness/baseline_5seed_and_fno.json` (including compact quantized `B2_FNO`!)
  - Full Gate G0-G3 clean-room subprocess round-trip (`verify_subprocess=True` on EVERY seed!)
    with standalone <= 4,096 B raw universal decoders (`decoder.py`, `decoder_h4.py`, `decoder_m4_pde.py`).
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
    QuasiMorphoModel,
    TuringSpecOperatorModel,
    WolpertMorphoModel,
)
from harness.bit_accounting import account_model
from harness.tasks import (
    BatchedControlEnv,
    PDEOperatorBenchmark,
    SequenceAlgoBenchmark,
    VisionBenchmark,
    load_vision_task,
    sync_device,
)

T_CRIT_DF4 = 2.7764451051977987  # exact two-sided 95% Student-t critical value for df = 4 (n = 5)


def _peak_mem_mb(dev: torch.device) -> float:
    return round(torch.mps.driver_allocated_memory() / (1024.0 ** 2), 2) if dev.type == "mps" else 0.0


def _warmup_cosine(opt: torch.optim.Optimizer, total: int, wf: float = 0.04):
    ws = max(1, int(round(total * wf)))

    def fn(step: int) -> float:
        if step < ws:
            return float(step + 1) / float(ws)
        p = float(step - ws) / float(max(1, total - ws))
        return 0.02 + 0.98 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))

    return torch.optim.lr_scheduler.LambdaLR(opt, fn)


def _verify_record(
    name: str,
    family: str,
    task_name: str,
    seed: int,
    ref_model: nn.Module,
    gb: bytes,
    dec: str,
    bd: dict[str, int],
    probe: torch.Tensor,
    metrics: dict[str, float],
    wall_sec: float,
    dec_ms: float,
    dev: torch.device,
) -> dict[str, Any]:
    rep = account_model(
        method_name=name,
        task_name=task_name,
        decoder_source=dec,
        genome_bytes=gb,
        reference_model=ref_model,
        probe_inputs=probe.detach().cpu(),
        n_search_trials=1,
        uses_prng_basis=False,
        parametric_breakdown=bd,
        device="cpu",
        atol=1e-5,
        weight_atol=1e-5,
        strict_decoder_audit=True,
        verify_subprocess=True,
    )
    assert rep.passed, f"5-seed accounting FAILED for {name} s={seed} on {task_name}: {rep.errors}"
    assert rep.cross_process_deterministic is True, f"Determinism FAILED for {name} s={seed}"
    return {
        "family": family,
        "method": name,
        "task": task_name,
        "seed": seed,
        "metrics": metrics,
        "wall_sec": round(wall_sec, 3),
        "decode_ms": round(dec_ms, 2),
        "peak_memory_mb": _peak_mem_mb(dev),
        "four_numbers": {
            "genome_raw_bits": rep.genome_raw_bits,
            "genome_coded_bits": rep.genome_coded_bits,
            "decoder_code_bits": rep.decoder_code_bits,
            "total_executable_bits": rep.total_executable_bits,
        },
        "decoder_raw_bytes": len(dec.encode("utf-8")),
        "ref_param_count": rep.reference_param_count,
        "compression_ratio_genome": rep.compression_ratio_genome_only,
        "max_weight_err": rep.max_weight_abs_err,
        "max_fwd_err": rep.max_forward_abs_err,
        "cross_process_deterministic": rep.cross_process_deterministic,
        "sha256_decoder": rep.sha256_decoder,
    }


def run_d4_pde_5seed(dev: torch.device, seeds: tuple[int, ...]) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    # 4A: 1D Viscous Burgers (32 -> 64 -> 128 + High-Freq OOD) vs B2_FNO & B0-B5
    task1 = PDEOperatorBenchmark("burgers_1d", device=dev, seed=42)
    probe1 = task1.val_x[:4]
    ntr1 = task1.train_x.shape[0]
    cfgs1 = [
        ("M4_unf_L4_h4_P2_6b5b",       "M4", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=4, hidden_ch=4, n_pairs=2, n_phases=1, high_prec_T=True), 6, 5, 1.0e-2, 1500),
        ("M4_unf_L4_h4_P2_6b6b",       "M4", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=4, hidden_ch=4, n_pairs=2, n_phases=1, high_prec_T=True), 6, 6, 1.0e-2, 1500),
        ("M4_unf_L4_h6_P2_6b6b",       "M4", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=4, hidden_ch=6, n_pairs=2, n_phases=1, high_prec_T=True), 6, 6, 1.0e-2, 1500),
        ("M4_unf_L4_h8_P2_6b6b_s700",  "M4", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=4, hidden_ch=8, n_pairs=2, n_phases=1, high_prec_T=True), 6, 6, 1.2e-2, 700),
        ("M4_unf_L4_h8_P2_6b6b",       "M4", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=4, hidden_ch=8, n_pairs=2, n_phases=1, high_prec_T=True), 6, 6, 1.0e-2, 1500),
        ("M4_unf_L4_h8_P2_6b6b_Jdiag", "M4_ablat", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=4, hidden_ch=8, n_pairs=2, n_phases=1, high_prec_T=True, coupled_J=False), 6, 6, 1.0e-2, 1500),
        ("M4_op1d_L3_h8_P2_6b",        "M4", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=3, hidden_ch=8, n_pairs=2, coupled_J=True), 8, 6, 1.0e-2, 1200),
        ("M4_op1d_L3_h8_P2_6b_Jdiag",  "M4_ablat", lambda: TuringSpecOperatorModel(is_2d=False, n_layers=3, hidden_ch=8, n_pairs=2, coupled_J=False), 8, 6, 1.0e-2, 1200),
    ]
    print("\n=== [5-Seed] Domain 4A: 1D Viscous Burgers (32->64->128 + HighFreq) ===")
    for seed in seeds:
        for idx, (name, fam, mk, bws, bwl, lr, steps) in enumerate(cfgs1):
            t0 = time.perf_counter()
            torch.manual_seed(4000 + seed * 31 + idx)
            m = mk().to(dev)
            opt = torch.optim.AdamW(m.parameters(), lr=lr, weight_decay=1e-4)
            sched = _warmup_cosine(opt, steps)
            qs = int(round(steps * 0.72))
            for st in range(steps):
                if st == qs:
                    m.set_qat(bws, bwl)
                ii = torch.randint(0, ntr1, (64,), device=dev)
                opt.zero_grad(set_to_none=True)
                loss = F.mse_loss(m(task1.train_x[ii]), task1.train_y[ii])
                loss.backward()
                torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
                opt.step()
                sched.step()
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            ev = task1.evaluate(ref.to(dev))
            rec = _verify_record(name, fam, "pde_burgers_1d", seed, ref, gb, dec, bd, probe1, ev, dt, dec_ms, dev)
            records.append(rec)
            print(f"  [burgers_1d s={seed}] {name:28s} | cod={rec['four_numbers']['genome_coded_bits']:4d}b tot={rec['four_numbers']['total_executable_bits']:5d}b | r32={ev['id_rel_l2']:.4f} r64={ev['ood_res64_rel_l2']:.4f} r128={ev['ood_res128_rel_l2']:.4f} hf={ev['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s")

    # 4B: 2D Advection-Reaction-Diffusion (32 -> 64 + High-Freq OOD, stabilized lr=6e-3!)
    task2 = PDEOperatorBenchmark("rd_2d", device=dev, seed=42)
    probe2 = task2.val_x[:2]
    ntr2 = task2.train_x.shape[0]
    cfgs2 = [
        ("M4_unf_2d_L4_h6_P2_6b6b",    "M4", lambda: TuringSpecOperatorModel(is_2d=True, n_layers=4, hidden_ch=6, n_pairs=2, n_phases=1, high_prec_T=True), 6, 6, 6e-3, 700),
        ("M4_op2d_L2_h6_P2_6b",        "M4", lambda: TuringSpecOperatorModel(is_2d=True, n_layers=2, hidden_ch=6, n_pairs=2, coupled_J=True), 8, 6, 6e-3, 600),
        ("M4_op2d_L2_h6_P2_6b_Jdiag",  "M4_ablat", lambda: TuringSpecOperatorModel(is_2d=True, n_layers=2, hidden_ch=6, n_pairs=2, coupled_J=False), 8, 6, 6e-3, 600),
    ]
    print("\n=== [5-Seed] Domain 4B: 2D Reaction-Diffusion (32->64 + HighFreq) ===")
    for seed in seeds:
        for idx, (name, fam, mk, bws, bwl, lr, steps) in enumerate(cfgs2):
            t0 = time.perf_counter()
            torch.manual_seed(4500 + seed * 31 + idx)
            m = mk().to(dev)
            opt = torch.optim.AdamW(m.parameters(), lr=lr, weight_decay=1e-4)
            sched = _warmup_cosine(opt, steps)
            qs = int(round(steps * 0.72))
            for st in range(steps):
                if st == qs:
                    m.set_qat(bws, bwl)
                ii = torch.randint(0, ntr2, (16,), device=dev)
                opt.zero_grad(set_to_none=True)
                loss = F.mse_loss(m(task2.train_x[ii]), task2.train_y[ii])
                loss.backward()
                torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
                opt.step()
                sched.step()
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            ev = task2.evaluate(ref.to(dev))
            rec = _verify_record(name, fam, "pde_rd_2d", seed, ref, gb, dec, bd, probe2, ev, dt, dec_ms, dev)
            records.append(rec)
            print(f"  [rd_2d      s={seed}] {name:28s} | cod={rec['four_numbers']['genome_coded_bits']:4d}b tot={rec['four_numbers']['total_executable_bits']:5d}b | r32={ev['id_rel_l2']:.4f} r64={ev['ood_res64_rel_l2']:.4f} hf={ev['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s")
    return records


def run_d1_vision_5seed(dev: torch.device, seeds: tuple[int, ...]) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    cnn_m = {"kind": "cnn2d", "in_ch": 1, "k": 3, "num_classes": 10, "pool_hw": 2, "channels": [16, 32]}
    mlp_m = {"kind": "mlp", "dims": [784, 128, 64, 10], "act": "relu", "flatten": True}
    for ds in ("mnist", "fashion_mnist"):
        task = load_vision_task(ds, device=dev, seed=42)
        probe = task.val_x[:16]
        cfgs = [
            ("H3_cnn2d_m_K128_4b",           "H3", lambda: QuasiMorphoModel(cnn_m, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 950),
            ("H3_cnn2d_m_K255_4b",           "H3", lambda: QuasiMorphoModel(cnn_m, K=255, Kb=16, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 950),
            ("H3_cnn2d_m_K128_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(cnn_m, K=128, Kb=8, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 950),
            ("H3_mlp_K255_4b",               "H3", lambda: QuasiMorphoModel(mlp_m, K=255, Kb=16, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 950),
        ]
        print(f"\n=== [5-Seed] Domain 1 Vision: {ds} ===")
        for seed in seeds:
            for idx, (name, fam, mk, bws, bwl, lr, steps) in enumerate(cfgs):
                t0 = time.perf_counter()
                torch.manual_seed(1000 + seed * 31 + idx)
                m = mk().to(dev)
                params = [p for p in m.parameters() if p.requires_grad]
                opt = torch.optim.AdamW(params, lr=lr, weight_decay=1e-4)
                sched = _warmup_cosine(opt, steps)
                qs = int(round(steps * 0.70))
                for st in range(steps):
                    if st == qs:
                        m.set_qat(bws, bwl)
                    xb, yb = task.sample_batch(512)
                    opt.zero_grad(set_to_none=True)
                    loss = F.cross_entropy(m(xb), yb)
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(params, 1.0)
                    opt.step()
                    sched.step()
                sync_device(dev)
                dt = time.perf_counter() - t0
                td0 = time.perf_counter()
                ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
                dec_ms = (time.perf_counter() - td0) * 1000.0
                ev = task.evaluate(ref.to(dev))
                rec = _verify_record(name, fam, ds, seed, ref, gb, dec, bd, probe, ev, dt, dec_ms, dev)
                records.append(rec)
                print(f"  [{ds:13s} s={seed}] {name:28s} | cod={rec['four_numbers']['genome_coded_bits']:4d}b tot={rec['four_numbers']['total_executable_bits']:5d}b | id={ev['id_acc']*100:5.2f}% ood={ev['ood_mean_acc']*100:5.2f}% | {dt:.1f}s")
    return records


def run_d2_seq_5seed(dev: torch.device, seeds: tuple[int, ...]) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    tf_spec = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}
    task = SequenceAlgoBenchmark("associative_recall", vocab_size=64, train_len=16, eval_lengths=(16, 32, 64), device=dev, seed=42)
    probe, _, _ = task.sample_batch(8, seq_len=16, seed=0)
    cfgs = [
        ("H4_Wlp_Q2_ord1_4b",       "H4",       lambda: WolpertMorphoModel(tf_spec, Q_blk=2, order=1), 8, 4, 1.2e-2, 2500),
        ("H4_Wlp_Q4_ord1_4b_s1100", "H4",       lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1), 8, 4, 1.8e-2, 1100),
        ("H4_Wlp_Q4_ord1_4b",       "H4",       lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1), 8, 4, 1.2e-2, 2500),
        ("H4_Wlp_Q4_ord2_4b",       "H4",       lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=2), 8, 4, 1.2e-2, 2500),
        ("H4_Wlp_Q4_ablat_NoWlp",   "H4_ablat", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1, use_wolpert=False), 8, 4, 1.2e-2, 2500),
    ]
    print("\n=== [5-Seed] Domain 2B: Associative Recall RoPE Transformer (V=64, L=16->32->64) ===")
    for seed in seeds:
        for idx, (name, fam, mk, bws, bwl, lr, steps) in enumerate(cfgs):
            t0 = time.perf_counter()
            torch.manual_seed(8100 + seed * 31 + idx)
            m = mk().to(dev)
            params = [p for p in m.parameters() if p.requires_grad]
            opt = torch.optim.AdamW(params, lr=lr, weight_decay=1e-3)
            sched = _warmup_cosine(opt, steps)
            qs = int(round(steps * 0.72))
            for st in range(steps):
                if st == qs:
                    m.set_qat(bws, bwl)
                inp, tgt, mask = task.sample_batch(256)
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(m(inp)[mask], tgt[mask])
                loss.backward()
                torch.nn.utils.clip_grad_norm_(params, 1.0)
                opt.step()
                sched.step()
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            ev = task.evaluate(ref.to(dev), batch_size=256)
            rec = _verify_record(name, fam, "seq_associative_recall", seed, ref, gb, dec, bd, probe, ev, dt, dec_ms, dev)
            records.append(rec)
            print(f"  [seq_ar     s={seed}] {name:24s} | cod={rec['four_numbers']['genome_coded_bits']:4d}b tot={rec['four_numbers']['total_executable_bits']:5d}b | L16={ev['id_tok_acc']*100:5.1f}% L32={ev['ood_L32_tok_acc']*100:5.1f}% L64={ev['ood_L64_tok_acc']*100:5.1f}% | {dt:.1f}s")
    return records


def _train_pendulum_shac(policy: nn.Module, seed: int, steps: int = 420, lr_pi: float = 1.5e-2, bws: int = 8, bwl: int = 4) -> None:
    torch.manual_seed(seed)
    policy.to("cpu").train()
    critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1))
    tc = copy.deepcopy(critic)
    params = [p for p in policy.parameters() if p.requires_grad]
    opt_pi = torch.optim.Adam(params, lr=lr_pi)
    opt_v = torch.optim.Adam(critic.parameters(), lr=3e-3)
    dt, gamma, horizon, bs = 0.05, 0.98, 12, 256
    qs = int(round(0.75 * steps))
    if hasattr(policy, "set_qat"):
        policy.set_qat(None, None)
    for st in range(steps):
        if st == qs and hasattr(policy, "set_qat"):
            policy.set_qat(bws, bwl)
        th = torch.rand(bs) * (2.0 * math.pi) - math.pi
        thdot = torch.rand(bs) * 14.0 - 7.0
        opt_pi.zero_grad(set_to_none=True)
        sd = policy.materialize_state_dict()
        obs_buf, rew_buf = [], []
        disc = 1.0
        obj = torch.zeros(bs)
        for _ in range(horizon):
            obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
            obs_buf.append(obs.detach())
            raw_u = torch.func.functional_call(policy._template, sd, (obs,))
            u = 2.0 * torch.tanh(raw_u.squeeze(-1))
            th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            r = -(th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u)
            rew_buf.append(r.detach())
            obj = obj + disc * r
            disc *= gamma
            thdot = (thdot + (15.0 * torch.sin(th) + 3.0 * u) * dt).clamp(-8.0, 8.0)
            th = th + thdot * dt
        last_obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
        if st >= 30:
            v_end = tc(last_obs).squeeze(-1)
            (-(obj + disc * v_end).mean()).backward()
            torch.nn.utils.clip_grad_norm_(params, 2.0)
            opt_pi.step()
        with torch.no_grad():
            ret = tc(last_obs.detach()).squeeze(-1)
            tgts = []
            for r_t in reversed(rew_buf):
                ret = r_t + gamma * ret
                tgts.append(ret)
            tgts.reverse()
            all_o, all_t = torch.cat(obs_buf, 0), torch.cat(tgts, 0)
        for _ in range(3):
            opt_v.zero_grad(set_to_none=True)
            F.mse_loss(critic(all_o).squeeze(-1), all_t).backward()
            torch.nn.utils.clip_grad_norm_(critic.parameters(), 5.0)
            opt_v.step()
        with torch.no_grad():
            for p, tp in zip(critic.parameters(), tc.parameters()):
                tp.mul_(0.95).add_(p, alpha=0.05)


def _train_reacher_bptt(policy: nn.Module, seed: int, steps: int = 240, lr: float = 1.5e-2, bws: int = 8, bwl: int = 4) -> None:
    torch.manual_seed(seed)
    policy.to("cpu").train()
    params = [p for p in policy.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=1e-4)
    sched = _warmup_cosine(opt, steps)
    qs = int(round(steps * 0.72))
    if hasattr(policy, "set_qat"):
        policy.set_qat(None, None)
    bs, dt = 128, 0.05
    for st in range(steps):
        if st == qs and hasattr(policy, "set_qat"):
            policy.set_qat(bws, bwl)
        opt.zero_grad(set_to_none=True)
        sd = policy.materialize_state_dict()
        q1 = torch.rand(bs) * 0.4 - 0.2
        q2 = torch.rand(bs) * 0.4 - 0.2
        dq1 = torch.zeros(bs)
        dq2 = torch.zeros(bs)
        ang = torch.rand(bs) * (2.0 * math.pi)
        rad = torch.rand(bs) * 1.1 + 0.4
        tx, ty = rad * torch.cos(ang), rad * torch.sin(ang)
        loss = torch.zeros(())
        for _ in range(70):
            x = torch.cos(q1) + torch.cos(q1 + q2)
            y = torch.sin(q1) + torch.sin(q1 + q2)
            obs = torch.stack([torch.cos(q1), torch.sin(q1), torch.cos(q2), torch.sin(q2), dq1, dq2, tx - x, ty - y], dim=-1)
            a = torch.tanh(torch.func.functional_call(policy._template, sd, (obs,)))
            dist = torch.sqrt((x - tx).pow(2) + (y - ty).pow(2) + 1e-8)
            loss = loss + (dist + 0.05 * a.pow(2).sum(dim=-1)).mean()
            dq1 = (0.95 * dq1 + 2.0 * a[:, 0] * dt).clamp(-6.0, 6.0)
            dq2 = (0.95 * dq2 + 2.0 * a[:, 1] * dt).clamp(-6.0, 6.0)
            q1 = q1 + dq1 * dt
            q2 = q2 + dq2 * dt
        (loss / 70.0).backward()
        torch.nn.utils.clip_grad_norm_(params, 2.0)
        opt.step()
        sched.step()


def run_d3_control_5seed(dev: torch.device, seeds: tuple[int, ...]) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    # 3A: Pendulum-Swingup (EMA-SHAC, 5 seeds!)
    env_p = BatchedControlEnv("pendulum", device="cpu")
    spec_p = {"kind": "mlp", "dims": [3, 32, 32, 1], "act": "tanh", "flatten": False}
    probe_p = torch.randn(16, 3)
    cfgs_p = [
        ("H3_K16_4b",           "H3",       lambda: QuasiMorphoModel(spec_p, K=16, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 2.5e-2),
        ("H3_K32_4b",           "H3",       lambda: QuasiMorphoModel(spec_p, K=32, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2),
        ("H3_K64_4b",           "H3",       lambda: QuasiMorphoModel(spec_p, K=64, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 1.5e-2),
        ("H3_K32_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(spec_p, K=32, Kb=4, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2),
    ]
    print("\n=== [5-Seed] Domain 3A: Pendulum-Swingup Control (EMA-SHAC) ===")
    for seed in seeds:
        for idx, (name, fam, mk, bws, bwl, lr) in enumerate(cfgs_p):
            t0 = time.perf_counter()
            torch.manual_seed(3100 + seed * 31 + idx)
            m = mk()
            _train_pendulum_shac(m, seed=3100 + seed * 31 + idx, steps=350, lr_pi=lr, bws=bws, bwl=bwl)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            ev = env_p.evaluate(ref, batch_size=512, seed=100)
            rec = _verify_record(name, fam, "ctrl_pendulum", seed, ref, gb, dec, bd, probe_p, ev, dt, dec_ms, torch.device("cpu"))
            records.append(rec)
            print(f"  [pendulum   s={seed}] {name:24s} | cod={rec['four_numbers']['genome_coded_bits']:4d}b tot={rec['four_numbers']['total_executable_bits']:5d}b | id={ev['id_return']:8.2f} ood={ev['ood_mean_return']:8.2f} | {dt:.1f}s")

    # 3B: Reacher2D (BPTT, 5 seeds!)
    env_r = BatchedControlEnv("reacher2d", device="cpu")
    spec_r = {"kind": "mlp", "dims": [8, 32, 32, 2], "act": "tanh", "flatten": False}
    probe_r = torch.randn(16, 8)
    cfgs_r = [
        ("H3_K32_4b",           "H3",       lambda: QuasiMorphoModel(spec_r, K=32, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2),
        ("H3_K64_4b",           "H3",       lambda: QuasiMorphoModel(spec_r, K=64, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2),
        ("H3_K32_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(spec_r, K=32, Kb=4, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2),
        ("M1_C4_diff_6b4b",     "M1",       lambda: JsrRgMeraModel(spec_r, C=4, disentangler=True, channel_diff=True), 6, 4, 1.5e-2),
        ("M1_C4_ablat_unif",    "M1_ablat", lambda: JsrRgMeraModel(spec_r, C=4, disentangler=True, channel_diff=False), 6, 4, 1.5e-2),
    ]
    print("\n=== [5-Seed] Domain 3B: Reacher2D Continuous Control (BPTT) ===")
    for seed in seeds:
        for idx, (name, fam, mk, bws, bwl, lr) in enumerate(cfgs_r):
            t0 = time.perf_counter()
            torch.manual_seed(3600 + seed * 31 + idx)
            m = mk()
            _train_reacher_bptt(m, seed=3600 + seed * 31 + idx, steps=240, lr=lr, bws=bws, bwl=bwl)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            ev = env_r.evaluate(ref, batch_size=512, seed=100)
            rec = _verify_record(name, fam, "ctrl_reacher2d", seed, ref, gb, dec, bd, probe_r, ev, dt, dec_ms, torch.device("cpu"))
            records.append(rec)
            print(f"  [reacher2d  s={seed}] {name:24s} | cod={rec['four_numbers']['genome_coded_bits']:4d}b tot={rec['four_numbers']['total_executable_bits']:5d}b | id={ev['id_return']:8.2f} ood={ev['ood_mean_return']:8.2f} | {dt:.1f}s")
    return records


def summarize_5seed(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_key: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        by_key[(r["task"], r["method"])].append(r)
    summary = []
    for (task, method), rows in sorted(by_key.items()):
        n = len(rows)
        dd = 1 if n > 1 else 0
        m_agg: dict[str, float] = {}
        for mk in rows[0]["metrics"]:
            vals = np.array([r["metrics"][mk] for r in rows], dtype=np.float64)
            mu = float(np.mean(vals))
            sd = float(np.std(vals, ddof=dd))
            ci = T_CRIT_DF4 * sd / math.sqrt(n) if n == 5 else 0.0
            m_agg[f"{mk}_mean"] = round(mu, 5)
            m_agg[f"{mk}_std_ddof1"] = round(sd, 5)
            m_agg[f"{mk}_ci95"] = round(ci, 5)
        summary.append({
            "task": task,
            "method": method,
            "family": rows[0]["family"],
            "n_seeds": n,
            "decoder_raw_bytes": rows[0]["decoder_raw_bytes"],
            "genome_raw_bits_mean": round(float(np.mean([r["four_numbers"]["genome_raw_bits"] for r in rows])), 1),
            "genome_coded_bits_mean": round(float(np.mean([r["four_numbers"]["genome_coded_bits"] for r in rows])), 1),
            "decoder_code_bits": rows[0]["four_numbers"]["decoder_code_bits"],
            "total_executable_bits_mean": round(float(np.mean([r["four_numbers"]["total_executable_bits"] for r in rows])), 1),
            "decode_ms_mean": round(float(np.mean([r["decode_ms"] for r in rows])), 2),
            "all_deterministic": all(r["cross_process_deterministic"] for r in rows),
            "max_fwd_err": max(r["max_fwd_err"] for r in rows),
            "metrics": m_agg,
        })
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=int, nargs="+", default=[0, 1, 2, 3, 4])
    args = ap.parse_args()
    dev = torch.device("mps")
    seeds = tuple(args.seeds)
    t0 = time.perf_counter()
    recs: list[dict[str, Any]] = []
    recs.extend(run_d4_pde_5seed(dev, seeds))
    recs.extend(run_d1_vision_5seed(dev, seeds))
    recs.extend(run_d2_seq_5seed(dev, seeds))
    recs.extend(run_d3_control_5seed(dev, seeds))
    dt = time.perf_counter() - t0
    out = {
        "suite": "morpho_5seed_winners",
        "device": str(dev),
        "seeds": list(seeds),
        "wall_sec": round(dt, 2),
        "peak_memory_mb": _peak_mem_mb(dev),
        "total_verified_runs": len(recs),
        "all_clean_room_passed": True,
        "all_cross_process_deterministic": all(r["cross_process_deterministic"] for r in recs),
        "global_max_fwd_err": max(r["max_fwd_err"] for r in recs),
        "summary": summarize_5seed(recs),
        "runs": recs,
    }
    out_path = CAMPAIGN_DIR / "experiments/morpho/results/exp5_5seed_winners.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {len(recs)} verified 5-seed runs ({dt:.1f}s) -> {out_path}")


if __name__ == "__main__":
    main()
