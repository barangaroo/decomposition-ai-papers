#!/usr/bin/env python3
"""Domain 1 (Vision): MNIST & Fashion-MNIST Spectral/Algebraic/Butterfly Sweeps.

Evaluates H2 (Weil-Butterfly), M7 (Comp-Butterfly), M2 (Zero-PRNG GF(2^m)
Gold-Kasami Trace-FWHT & Theorem-1 Cauchy-Trace), and M3 (Walsh-Hartley/Cayley)
across MLP (109k params) and 2D-CNN (6k & 15k params) with ZERO readout-head cheat,
ZERO PRNG, STE-QAT + LZMA coding, ID + OOD (shift/rot/noise) + few-shot adaptation,
and strict Gate G0-G3 verification.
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
from harness.tasks import VisionBenchmark, get_device, load_vision_task, sync_device


def _make_warmup_cosine(opt: torch.optim.Optimizer, total_steps: int, warmup_frac: float = 0.05):
    w_steps = max(1, int(round(total_steps * warmup_frac)))

    def lr_fn(step: int) -> float:
        if step < w_steps:
            return float(step + 1) / float(w_steps)
        prog = float(step - w_steps) / float(max(1, total_steps - w_steps))
        return 0.03 + 0.97 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, prog)))

    return torch.optim.lr_scheduler.LambdaLR(opt, lr_fn)


def train_vision_gen(
    model: nn.Module,
    task: VisionBenchmark,
    *,
    steps: int = 1200,
    batch_size: int = 512,
    lr: float = 3e-2,
    gain_lr: float = 1e-2,
    weight_decay: float = 0.0,
    qat_bw: int | None = None,
    qat_start_frac: float = 0.45,
    qat_clip: float = 0.85,
    ent_reg: float = 0.0,
) -> float:
    """Zero-sync Apple MPS training loop with phase-2 STE-QAT + optional L1 entropy reg."""
    model.train()
    if hasattr(model, "qat_bw"):
        model.qat_bw = None
        model.qat_clip = qat_clip

    # Separate learning rate for M2's z vs layer gains & LSQ scales
    if isinstance(model, M2WeilSubspaceNet):
        pgs = [{"params": [model.z], "lr": lr, "weight_decay": weight_decay}, {"params": [model.z_scale], "lr": 1e-2, "weight_decay": 0.0}]
        if model.gains is not None:
            pgs.append({"params": [model.gains], "lr": gain_lr, "weight_decay": 1e-4})
            if model.g_scale is not None:
                pgs.append({"params": [model.g_scale], "lr": 5e-3, "weight_decay": 0.0})
        opt = torch.optim.AdamW(pgs)
    else:
        opt = torch.optim.AdamW([p for p in model.parameters() if p.requires_grad], lr=lr, weight_decay=weight_decay)

    sched = _make_warmup_cosine(opt, steps)
    qat_step = int(round(steps * qat_start_frac))
    running = torch.zeros((), device=task.device)

    for step in range(steps):
        if qat_bw is not None and step == qat_step and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)
        xb, yb = task.sample_batch(batch_size, split="train")
        opt.zero_grad(set_to_none=True)
        logits = model(xb)
        loss = F.cross_entropy(logits, yb)
        if ent_reg > 0.0 and isinstance(model, M2WeilSubspaceNet) and step >= qat_step:
            scale = model.z_scale.detach().abs().clamp(min=1e-4)
            loss = loss + ent_reg * (model.z.abs() / scale).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_([p for p in model.parameters() if p.requires_grad], 1.0)
        opt.step()
        sched.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def run_vision_sweep(
    dataset: str,
    seeds: tuple[int, ...],
    device: torch.device,
    *,
    fast: bool = False,
    verify_sub: bool = True,
    eval_few_shot: bool = False,
) -> list[dict[str, Any]]:
    task = load_vision_task(dataset, device=device)
    probe = task.val_x[:16].detach().cpu()

    mlp_med = {"kind": "mlp", "dims": [task.flat_dim, 128, 64, task.num_classes], "act": "relu", "flatten": True}
    cnn_s = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [8, 16], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}
    cnn_med = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [16, 32], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}

    st_m2 = 800 if fast else 2200
    st_h2 = 450 if fast else 900
    bs = 512

    configs: list[dict[str, Any]] = [
        # --- H2 Weil-Butterfly & M7 Comp-Butterfly & Cross-Layer Shared DNA (fixed norm-chirp 6b) ---
        {"name": "H2_mlp_sharedDNA_6b", "fam": "H2", "arch": mlp_med, "kw": dict(sweeps=1, n_freq=3, q_diag=4, chirp_on=True, dht_on=False, shared_dna=True), "bw": 6, "lr": 1.5e-2, "steps": st_h2},
        {"name": "H2_mlp_full_6b", "fam": "H2", "arch": mlp_med, "kw": dict(sweeps=2, n_freq=4, q_diag=8, chirp_on=True, dht_on=True, shared_dna=False), "bw": 6, "lr": 1.5e-2, "steps": st_h2},
        {"name": "M7_mlp_nochirp_6b", "fam": "H2", "arch": mlp_med, "kw": dict(sweeps=2, n_freq=4, q_diag=8, chirp_on=False, dht_on=False, shared_dna=False), "bw": 6, "lr": 1.5e-2, "steps": st_h2},
        {"name": "H2_mlp_freeomega_6b", "fam": "H2", "arch": mlp_med, "kw": dict(sweeps=2, n_freq=4, q_diag=8, chirp_on=True, dht_on=True, shared_dna=False, free_omega=True), "bw": 6, "lr": 1.5e-2, "steps": st_h2},
        {"name": "H2_cnns_full_6b", "fam": "H2", "arch": cnn_s, "kw": dict(sweeps=2, n_freq=4, q_diag=6, chirp_on=True, dht_on=True, shared_dna=False), "bw": 6, "lr": 1.5e-2, "steps": st_h2},

        # --- M3 Walsh-Hartley / Cayley + Coset-Defect ---
        {"name": "M3_cnns_cayley_6b", "fam": "M3", "arch": cnn_s, "kw": dict(k_atoms=8, r_defect=4, cayley_dht_mode=True), "bw": 6, "lr": 1.5e-2, "steps": st_h2},
        {"name": "M3_mlp_hartley_6b", "fam": "M3", "arch": mlp_med, "kw": dict(k_atoms=12, r_defect=0, cayley_dht_mode=False, shared_freq=True), "bw": 6, "lr": 1.5e-2, "steps": st_h2},

        # --- M2 Theorem-1 Char-2 Cauchy-Trace W_{K,m} + rANS + LSQ-QAT (Star Pareto Sweep!) ---
        {"name": "M2_Cauchy64_cnns_d256_2b", "fam": "M2", "arch": cnn_s, "kw": dict(subspace_dim=256, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 2, "lr": 8e-2, "ent": 0.15, "steps": st_m2},
        {"name": "M2_Cauchy256_cnns_d512_2b", "fam": "M2", "arch": cnn_s, "kw": dict(subspace_dim=512, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 2, "lr": 8e-2, "ent": 0.15, "steps": st_m2},
        {"name": "M2_Cauchy256_cnns_d512_3b", "fam": "M2", "arch": cnn_s, "kw": dict(subspace_dim=512, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.18, "steps": st_m2},
        {"name": "M2_Cauchy256_cnns_d1024_2b", "fam": "M2", "arch": cnn_s, "kw": dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 2, "lr": 8e-2, "ent": 0.25, "steps": st_m2},
        {"name": "M2_Cauchy256_cnns_d1024_3b", "fam": "M2", "arch": cnn_s, "kw": dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.25, "steps": st_m2},
        {"name": "M2_Cauchy256_cnnm_d1024_2b", "fam": "M2", "arch": cnn_med, "kw": dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 2, "lr": 8e-2, "ent": 0.20, "steps": st_m2},
        {"name": "M2_Cauchy256_cnnm_d1024_3b", "fam": "M2", "arch": cnn_med, "kw": dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.28, "steps": st_m2},
        {"name": "M2_Cauchy256_cnnm_d1536_3b", "fam": "M2", "arch": cnn_med, "kw": dict(subspace_dim=1536, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.30, "steps": st_m2},
        {"name": "M2_Cauchy256_cnnm_d2048_3b", "fam": "M2", "arch": cnn_med, "kw": dict(subspace_dim=2048, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.32, "steps": st_m2},

        # --- M2 Gold-Kasami Trace-FWHT (Direct Ablation vs Theorem-1 Cauchy-Trace + MLP 109k!) ---
        {"name": "M2_Gold_cnns_d512_3b", "fam": "M2", "arch": cnn_s, "kw": dict(subspace_dim=512, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.18, "steps": st_m2},
        {"name": "M2_Gold_cnns_d1024_3b", "fam": "M2", "arch": cnn_s, "kw": dict(subspace_dim=1024, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.25, "steps": st_m2},
        {"name": "M2_Cauchy512_mlp_d512_3b", "fam": "M2", "arch": mlp_med, "kw": dict(subspace_dim=512, cauchy_on=True, cauchy_n=512, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.18, "steps": st_m2},
        {"name": "M2_Cauchy512_mlp_d1024_3b", "fam": "M2", "arch": mlp_med, "kw": dict(subspace_dim=1024, cauchy_on=True, cauchy_n=512, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.25, "steps": st_m2},
        {"name": "M2_Gold_mlp_d1024_3b", "fam": "M2", "arch": mlp_med, "kw": dict(subspace_dim=1024, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.25, "steps": st_m2},
    ]

    records: list[dict[str, Any]] = []
    for ci, cfg in enumerate(configs):
        for si, seed in enumerate(seeds):
            torch.manual_seed(10000 + ci * 100 + seed)
            t0 = time.perf_counter()
            if cfg["fam"] == "H2":
                model = H2WeilButterflyNet(cfg["arch"], **cfg["kw"]).to(device)
            elif cfg["fam"] == "M2":
                model = M2WeilSubspaceNet(cfg["arch"], device=device, **cfg["kw"]).to(device)
            else:
                model = M3HartleySpectralNet(cfg["arch"], **cfg["kw"]).to(device)

            train_vision_gen(
                model,
                task,
                steps=cfg["steps"],
                batch_size=bs,
                lr=cfg["lr"],
                qat_bw=cfg["bw"],
                ent_reg=cfg.get("ent", 0.0),
            )
            sync_device(device)
            dt = time.perf_counter() - t0

            ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"])
            ref_gpu = ref_cpu.to(device)
            metrics = task.evaluate(ref_gpu)
            if eval_few_shot and si == 0 and cfg["name"] in ("M2_Cauchy256_cnns_d512_3b", "M2_Cauchy256_cnnm_d1024_3b", "M2_Cauchy512_mlp_d1024_3b", "H2_mlp_full_6b"):
                metrics.update(task.evaluate_few_shot_adapted(ref_gpu, k_per_class=10, steps=30, lr=1e-3, seed=seed))

            rec = verify_and_account(
                cfg["name"],
                dataset,
                ref_cpu.cpu(),
                gb,
                dec_src,
                bd,
                probe,
                metrics,
                dt,
                device,
                seed=seed,
                verify_subprocess=(verify_sub and si == 0),
            )
            records.append(rec)
            fn = rec["four_numbers"]
            print(
                f"[{dataset:13s}|s={seed}] {cfg['name']:26s} | coded={fn['genome_coded_bits']:5d} b "
                f"(raw={fn['genome_raw_bits']:5d}, dec={fn['decoder_code_bits']:5d}, tot={fn['total_executable_bits']:5d}) "
                f"| ID={metrics['id_acc']*100:5.2f}% OOD={metrics['ood_mean_acc']*100:5.2f}% "
                f"(sh={metrics['ood_shift_acc']*100:4.1f} rot={metrics['ood_rot_acc']*100:4.1f}) | {dt:4.1f}s | {rec['recon_ms']:4.1f}ms",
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
            "metrics": {mk: ms([r["metrics"][mk] for r in rows]) for mk in mks if all(mk in r["metrics"] for r in rows)},
            "mean_wall_sec": round(float(np.mean([r["wall_sec"] for r in rows])), 2),
            "mean_recon_ms": round(float(np.mean([r["recon_ms"] for r in rows])), 2),
        })
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--datasets", type=str, default="mnist,fashion_mnist")
    ap.add_argument("--seeds", type=str, default="0,1,2")
    ap.add_argument("--fast", action="store_true")
    ap.add_argument("--few-shot", action="store_true")
    ap.add_argument("--json-out", type=str, default=str(SPECTRAL_DIR / "results" / "vision_results.json"))
    args = ap.parse_args()

    dev = get_device("auto")
    seeds = tuple(int(s) for s in args.seeds.split(",") if s.strip())
    all_recs: list[dict[str, Any]] = []
    t0 = time.perf_counter()
    for ds in [d.strip() for d in args.datasets.split(",") if d.strip()]:
        all_recs.extend(run_vision_sweep(ds, seeds, dev, fast=args.fast, verify_sub=True, eval_few_shot=args.few_shot))

    out = {
        "domain": "vision",
        "device": str(dev),
        "seeds": list(seeds),
        "total_wall_sec": round(time.perf_counter() - t0, 2),
        "peak_memory_mb": peak_mem_mb(dev),
        "aggregated": aggregate(all_recs),
        "records": all_recs,
    }
    p = Path(args.json_out)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\nSaved {len(all_recs)} verified Vision records to {p} ({out['total_wall_sec']}s, peak {out['peak_memory_mb']} MB)")


if __name__ == "__main__":
    main()
