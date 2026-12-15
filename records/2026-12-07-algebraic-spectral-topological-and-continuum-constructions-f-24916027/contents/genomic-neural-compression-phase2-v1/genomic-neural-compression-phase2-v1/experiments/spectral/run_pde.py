#!/usr/bin/env python3
"""Domain 4 (PDE Operators): 1D Burgers (32 -> 64 -> 128 + high-freq OOD)
and 2D Advection-Reaction-Diffusion (32 -> 64 + high-freq OOD).

Evaluates BOTH:
  1. Matched-architecture `pde_conv1d` / `pde_conv2d` (apple-to-apple vs B0-B5), AND
  2. Resolution-invariant Spectral-Butterfly Operators (`pde_spec1d` / `pde_spec2d`)
     whose entire parameter state (rational resolvent poles, spectral numerator
     tensors, pointwise nonlinear layers, and biases) is generated end-to-end by
     H2 Weil-Butterfly, M2 Zero-PRNG Gold-Trace FWHT, or M2 Theorem-1 Cauchy-Trace!
"""
from __future__ import annotations

import argparse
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
from harness.tasks import PDEOperatorBenchmark, get_device, sync_device


def _make_warmup_cosine(opt, total_steps: int, warmup_frac: float = 0.05):
    w = max(1, int(round(total_steps * warmup_frac)))

    def lr_fn(step: int) -> float:
        if step < w:
            return float(step + 1) / float(w)
        p = float(step - w) / float(max(1, total_steps - w))
        return 0.03 + 0.97 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))

    return torch.optim.lr_scheduler.LambdaLR(opt, lr_fn)


def train_pde(
    model: nn.Module,
    task: PDEOperatorBenchmark,
    *,
    steps: int = 800,
    batch_size: int = 256,
    lr: float = 1e-2,
    weight_decay: float = 1e-4,
    qat_bw: int | None = None,
    qat_start_frac: float = 0.55,
    ent_reg: float = 0.0,
) -> float:
    model.train()
    if hasattr(model, "qat_bw"):
        model.qat_bw = None
    if isinstance(model, M2WeilSubspaceNet):
        pgs = [{"params": [model.z], "lr": lr, "weight_decay": 0.0}, {"params": [model.z_scale], "lr": 1e-2, "weight_decay": 0.0}]
        if model.gains is not None:
            pgs.append({"params": [model.gains], "lr": 1.5e-2, "weight_decay": 1e-4})
            if model.g_scale is not None:
                pgs.append({"params": [model.g_scale], "lr": 5e-3, "weight_decay": 0.0})
        opt = torch.optim.AdamW(pgs)
    else:
        opt = torch.optim.AdamW([p for p in model.parameters() if p.requires_grad], lr=lr, weight_decay=weight_decay)
    sched = _make_warmup_cosine(opt, steps)
    qstep = int(round(steps * qat_start_frac))
    n = task.train_x.shape[0]
    bs = min(batch_size, n)
    running = torch.zeros((), device=task.device)

    for step in range(steps):
        if qat_bw is not None and step == qstep and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)
        idx = torch.randint(0, n, (bs,), device=task.device)
        xb, yb = task.train_x[idx], task.train_y[idx]
        opt.zero_grad(set_to_none=True)
        loss = F.mse_loss(model(xb), yb)
        if ent_reg > 0.0 and isinstance(model, M2WeilSubspaceNet) and step >= qstep:
            sc = model.z_scale.detach().abs().clamp(min=1e-4)
            loss = loss + ent_reg * (model.z.abs() / sc).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_([p for p in model.parameters() if p.requires_grad], 1.0)
        opt.step()
        sched.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def run_pde_sweep(seeds: tuple[int, ...], device: torch.device, fast: bool = False) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []

    # 1. Burgers 1D (32 -> 64 -> 128 + high-freq OOD)
    pde1 = PDEOperatorBenchmark("burgers_1d", train_res=32, eval_resolutions=(32, 64, 128), n_train=2048, n_val=256, n_test=256, device=device)
    probe1 = pde1.val_x[:8].detach().cpu()
    conv1_m = {"kind": "pde_conv1d", "channels": [1, 16, 16, 1], "k": 5}
    spec1_s4 = {"kind": "pde_spec1d", "channels": [1, 4, 4, 1], "n_poles": 3}
    spec1_s = {"kind": "pde_spec1d", "channels": [1, 8, 8, 1], "n_poles": 4}
    spec1_m = {"kind": "pde_spec1d", "channels": [1, 12, 12, 1], "n_poles": 4}
    st1 = 400 if fast else 2000

    cfgs1 = [
        # Matched pde_conv1d
        {"name": "H2_conv1d_6b", "fam": "H2", "arch": conv1_m, "kw": dict(sweeps=1, n_freq=3, q_diag=4, chirp_on=True, dht_on=True), "bw": 6, "lr": 1.5e-2, "steps": 900},
        {"name": "M2_Gold_conv1d_d128_3b", "fam": "M2", "arch": conv1_m, "kw": dict(subspace_dim=128, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 6e-2, "ent": 0.0003, "steps": 900},
        # Resolution-Invariant Spectral-Butterfly Operators (ZERO-SHOT 32 -> 64 -> 128 + high-freq vs B2_FNO!)
        {"name": "M2_Cauchy64_spec1d_d64_4b", "fam": "M2", "arch": spec1_s4, "kw": dict(subspace_dim=64, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 4, "lr": 4e-2, "ent": 0.0002, "steps": st1},
        {"name": "M2_Cauchy64_spec1d_d96_4b", "fam": "M2", "arch": spec1_s, "kw": dict(subspace_dim=96, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 4, "lr": 4e-2, "ent": 0.0003, "steps": st1},
        {"name": "M2_Cauchy64_spec1d_d128_4b", "fam": "M2", "arch": spec1_s, "kw": dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 4, "lr": 4e-2, "ent": 0.0003, "steps": st1},
        {"name": "M2_Cauchy64_spec1d_d128_5b", "fam": "M2", "arch": spec1_s, "kw": dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 5, "lr": 4e-2, "ent": 0.0005, "steps": st1},
        {"name": "M2_Gold_spec1d_d128_5b", "fam": "M2", "arch": spec1_s, "kw": dict(subspace_dim=128, cauchy_on=False, init_on=False, layer_gains_on=True), "bw": 5, "lr": 4e-2, "ent": 0.0005, "steps": st1},
        {"name": "M2_Cauchy64_spec1d_d192_5b", "fam": "M2", "arch": spec1_s, "kw": dict(subspace_dim=192, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 5, "lr": 4e-2, "ent": 0.0006, "steps": st1},
        {"name": "M2_Cauchy64_spec1dm_d192_5b", "fam": "M2", "arch": spec1_m, "kw": dict(subspace_dim=192, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 5, "lr": 4e-2, "ent": 0.0006, "steps": st1},
        {"name": "H2_spec1d_sharedDNA_6b", "fam": "H2", "arch": spec1_s, "kw": dict(sweeps=1, n_freq=2, q_diag=4, chirp_on=True, dht_on=False, shared_dna=True), "bw": 6, "lr": 1.5e-2, "steps": 900},
        {"name": "H2_spec1d_full_6b", "fam": "H2", "arch": spec1_s, "kw": dict(sweeps=1, n_freq=3, q_diag=4, chirp_on=True, dht_on=True, shared_dna=False), "bw": 6, "lr": 1.5e-2, "steps": 900},
    ]

    for ci, cfg in enumerate(cfgs1):
        for si, seed in enumerate(seeds):
            torch.manual_seed(40000 + ci * 100 + seed)
            t0 = time.perf_counter()
            if cfg["fam"] == "H2":
                model = H2WeilButterflyNet(cfg["arch"], **cfg["kw"]).to(device)
            else:
                model = M2WeilSubspaceNet(cfg["arch"], device=device, **cfg["kw"]).to(device)
            train_pde(model, pde1, steps=cfg["steps"], lr=cfg["lr"], qat_bw=cfg["bw"], ent_reg=cfg.get("ent", 0.0))
            sync_device(device)
            dt = time.perf_counter() - t0
            ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"])
            metrics = pde1.evaluate(ref_cpu.to(device))
            rec = verify_and_account(cfg["name"], "pde_burgers_1d", ref_cpu.cpu(), gb, dec_src, bd, probe1, metrics, dt, device, seed=seed, verify_subprocess=(si == 0))
            records.append(rec)
            fn = rec["four_numbers"]
            print(
                f"[burgers_1d|s={seed}] {cfg['name']:26s} | coded={fn['genome_coded_bits']:4d} b "
                f"| r32={metrics['id_rel_l2']:.4f} r64={metrics['ood_res64_rel_l2']:.4f} "
                f"r128={metrics['ood_res128_rel_l2']:.4f} hf={metrics['ood_highfreq_rel_l2']:.4f} | {dt:4.1f}s",
                flush=True,
            )

    # 2. 2D Advection-Reaction-Diffusion (32 -> 64 + high-freq OOD)
    pde2 = PDEOperatorBenchmark("rd_2d", train_res=32, eval_resolutions=(32, 64), n_train=512 if fast else 1024, n_val=128, n_test=128, device=device)
    probe2 = pde2.val_x[:4].detach().cpu()
    conv2_s = {"kind": "pde_conv2d", "channels": [1, 8, 8, 1], "k": 3}
    spec2_s = {"kind": "pde_spec2d", "channels": [1, 6, 6, 1], "n_poles": 3}
    st2 = 300 if fast else 650

    cfgs2 = [
        {"name": "M2_Gold_conv2d_d128_3b", "fam": "M2", "arch": conv2_s, "kw": dict(subspace_dim=128, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 5e-2, "ent": 0.0002, "steps": st2},
        {"name": "M2_Cauchy64_spec2d_d64_4b", "fam": "M2", "arch": spec2_s, "kw": dict(subspace_dim=64, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 4, "lr": 4e-2, "ent": 0.0002, "steps": st2 + 250},
        {"name": "M2_Cauchy64_spec2d_d128_5b", "fam": "M2", "arch": spec2_s, "kw": dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 5, "lr": 4e-2, "ent": 0.0004, "steps": st2 + 250},
        {"name": "M2_Gold_spec2d_d128_5b", "fam": "M2", "arch": spec2_s, "kw": dict(subspace_dim=128, cauchy_on=False, init_on=False, layer_gains_on=True), "bw": 5, "lr": 4e-2, "ent": 0.0004, "steps": st2 + 250},
        {"name": "M2_Cauchy64_spec2d_d192_5b", "fam": "M2", "arch": spec2_s, "kw": dict(subspace_dim=192, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True), "bw": 5, "lr": 4e-2, "ent": 0.0005, "steps": st2 + 250},
        {"name": "H2_spec2d_sharedDNA_6b", "fam": "H2", "arch": spec2_s, "kw": dict(sweeps=1, n_freq=2, q_diag=4, chirp_on=True, dht_on=False, shared_dna=True), "bw": 6, "lr": 1.5e-2, "steps": st2},
    ]

    for ci, cfg in enumerate(cfgs2):
        for si, seed in enumerate(seeds):
            torch.manual_seed(45000 + ci * 100 + seed)
            t0 = time.perf_counter()
            if cfg["fam"] == "H2":
                model = H2WeilButterflyNet(cfg["arch"], **cfg["kw"]).to(device)
            else:
                model = M2WeilSubspaceNet(cfg["arch"], device=device, **cfg["kw"]).to(device)
            train_pde(model, pde2, steps=cfg["steps"], batch_size=64, lr=cfg["lr"], qat_bw=cfg["bw"], ent_reg=cfg.get("ent", 0.0))
            sync_device(device)
            dt = time.perf_counter() - t0
            ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"])
            metrics = pde2.evaluate(ref_cpu.to(device))
            rec = verify_and_account(cfg["name"], "pde_rd_2d", ref_cpu.cpu(), gb, dec_src, bd, probe2, metrics, dt, device, seed=seed, verify_subprocess=(si == 0))
            records.append(rec)
            fn = rec["four_numbers"]
            print(
                f"[rd_2d     |s={seed}] {cfg['name']:26s} | coded={fn['genome_coded_bits']:4d} b "
                f"| r32={metrics['id_rel_l2']:.4f} r64={metrics['ood_res64_rel_l2']:.4f} "
                f"hf={metrics['ood_highfreq_rel_l2']:.4f} | {dt:4.1f}s",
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
            return {"mean": round(float(a.mean()), 5), "std": round(sd, 5)}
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
    ap.add_argument("--fast", action="store_true")
    ap.add_argument("--json-out", type=str, default=str(SPECTRAL_DIR / "results" / "pde_results.json"))
    args = ap.parse_args()
    dev = get_device("auto")
    seeds = tuple(int(s) for s in args.seeds.split(",") if s.strip())
    t0 = time.perf_counter()
    recs = run_pde_sweep(seeds, dev, fast=args.fast)
    out = {
        "domain": "pde",
        "device": str(dev),
        "seeds": list(seeds),
        "total_wall_sec": round(time.perf_counter() - t0, 2),
        "peak_memory_mb": peak_mem_mb(dev),
        "aggregated": aggregate(recs),
        "records": recs,
    }
    p = Path(args.json_out)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved {len(recs)} verified PDE records to {p} ({out['total_wall_sec']}s)")


if __name__ == "__main__":
    main()
