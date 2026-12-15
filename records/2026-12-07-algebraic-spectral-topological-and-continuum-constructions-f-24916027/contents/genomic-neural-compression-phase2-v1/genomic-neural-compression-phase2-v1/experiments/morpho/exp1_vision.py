#!/usr/bin/env python3
"""Domain 1 Deep Dive: Vision (MNIST & Fashion-MNIST, MLP + 2D-CNN + OOD + Zero-Shot Width Scaling).

Tests H1 (Mitotic-Turing), M1 (JSR-RG-MERA), H3 (Quasi-Morpho), and M4 (Turing-SpecNet)
end-to-end (ZERO readout-head cheat, ZERO PRNG basis!) across bit budgets (~400 b to ~12,000 b),
including:
  1. MNIST MLP & 2D-CNN Pareto sweep + ID/OOD (shift, rot, noise)
  2. Fashion-MNIST MLP & 2D-CNN Pareto sweep + ID/OOD
  3. Zero-Shot Width Scaling (train at H=32, unfold EXACT SAME genome zero-shot to H=64, 128, 256!)
  4. Mechanism Ablations:
     - H1 with vs without Turing reaction-diffusion step & cross-layer unfolding (H1-U)
     - M1 channel-differentiated vs uniform disentangler angles
     - H3 with vs without irrational cut-and-project quasicrystal window (smooth-only)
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
CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from experiments.morpho.codec import retarget_genome_arch
from experiments.morpho.mechanisms import (
    JsrRgMeraModel,
    MitoticTuringModel,
    QuasiMorphoModel,
    TuringSpecWeightModel,
)
from harness.bit_accounting import account_model, clean_room_reconstruct
from harness.tasks import VisionBenchmark, load_vision_task, sync_device


def _peak_mem_mb(dev: torch.device) -> float:
    return round(torch.mps.driver_allocated_memory() / (1024.0 ** 2), 2) if dev.type == "mps" else 0.0


def _warmup_cosine(opt: torch.optim.Optimizer, total: int, wf: float = 0.05):
    ws = max(1, int(round(total * wf)))

    def fn(step: int) -> float:
        if step < ws:
            return float(step + 1) / float(ws)
        p = float(step - ws) / float(max(1, total - ws))
        return 0.03 + 0.97 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))

    return torch.optim.lr_scheduler.LambdaLR(opt, fn)


def train_vision_qat(
    model: nn.Module,
    task: VisionBenchmark,
    *,
    steps: int = 800,
    batch_size: int = 512,
    lr: float = 1.5e-2,
    weight_decay: float = 1e-4,
    bw_shared: int | None = None,
    bw_layer: int | None = None,
    qat_start_frac: float = 0.65,
) -> float:
    """High-utilization MPS vision loop: zero inner-loop syncs, FP32 -> STE QAT."""
    model.train()
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=weight_decay)
    sched = _warmup_cosine(opt, steps)
    qat_step = int(round(steps * qat_start_frac))
    running = torch.zeros((), device=task.device)

    if hasattr(model, "set_qat"):
        model.set_qat(None, None)

    for step in range(steps):
        if step == qat_step and hasattr(model, "set_qat") and bw_layer is not None:
            model.set_qat(bw_shared, bw_layer)
        xb, yb = task.sample_batch(batch_size, split="train")
        opt.zero_grad(set_to_none=True)
        logits = model(xb)
        loss = F.cross_entropy(logits, yb)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        sched.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def eval_and_record(
    name: str,
    family: str,
    dataset: str,
    seed: int,
    ref_model: nn.Module,
    gb: bytes,
    dec: str,
    bd: dict[str, int],
    task: VisionBenchmark,
    wall_sec: float,
    dec_ms: float,
    verify_sub: bool,
) -> dict[str, Any]:
    probe = task.val_x[:16].detach().cpu()
    rep = account_model(
        method_name=name,
        task_name=dataset,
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
    assert rep.passed, f"Accounting FAILED for {name} (seed {seed}) on {dataset}: {rep.errors}"
    ref_gpu = ref_model.to(task.device)
    metrics = task.evaluate(ref_gpu)
    return {
        "family": family,
        "method": name,
        "task": dataset,
        "seed": seed,
        "metrics": metrics,
        "wall_sec": round(wall_sec, 3),
        "decode_ms": round(dec_ms, 2),
        "peak_memory_mb": _peak_mem_mb(task.device),
        "four_numbers": {
            "genome_raw_bits": rep.genome_raw_bits,
            "genome_coded_bits": rep.genome_coded_bits,
            "decoder_code_bits": rep.decoder_code_bits,
            "total_executable_bits": rep.total_executable_bits,
        },
        "ref_param_count": rep.reference_param_count,
        "compression_ratio_genome": rep.compression_ratio_genome_only,
        "max_weight_err": rep.max_weight_abs_err,
        "max_fwd_err": rep.max_forward_abs_err,
        "cross_process_deterministic": rep.cross_process_deterministic,
        "sha256_decoder": rep.sha256_decoder,
    }


def run_vision_dataset(
    dev: torch.device,
    dataset: str,
    seeds: tuple[int, ...],
    steps_cnn: int = 800,
    steps_mlp: int = 800,
) -> list[dict[str, Any]]:
    task = load_vision_task(dataset, device=dev, seed=42)
    mlp_med = {"kind": "mlp", "dims": [task.flat_dim, 128, 64, task.num_classes], "act": "relu", "flatten": True}
    cnn_s = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [8, 16], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}
    cnn_m = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [16, 32], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}
    results: list[dict[str, Any]] = []

    # Candidate configs: (name, family, make_fn, bw_s, bw_l, lr, steps)
    configs = [
        # --- 2D-CNN End-to-End (including readout head, ZERO cheat!) ---
        ("H3_cnn2d_s_K64_3b", "H3", lambda: QuasiMorphoModel(cnn_s, K=64, Kb=8, global_shared=True, freeze_shared=True), 8, 3, 3.0e-2, steps_cnn),
        ("H3_cnn2d_m_K128_3b", "H3", lambda: QuasiMorphoModel(cnn_m, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 3, 3.0e-2, steps_cnn),
        ("H3_cnn2d_m_K128_4b", "H3", lambda: QuasiMorphoModel(cnn_m, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2, steps_cnn),
        ("H3_cnn2d_m_K255_2b", "H3", lambda: QuasiMorphoModel(cnn_m, K=255, Kb=16, global_shared=True, freeze_shared=True), 8, 2, 3.0e-2, steps_cnn),
        ("H3_cnn2d_m_K255_3b", "H3", lambda: QuasiMorphoModel(cnn_m, K=255, Kb=16, global_shared=True, freeze_shared=True), 8, 3, 3.0e-2, steps_cnn),
        ("H3_cnn2d_m_K255_4b", "H3", lambda: QuasiMorphoModel(cnn_m, K=255, Kb=16, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2, steps_cnn),
        ("H3_cnn2d_m_K128_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(cnn_m, K=128, Kb=8, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2, steps_cnn),
        ("H1_cnn2d_m_C6_6b4b", "H1", lambda: MitoticTuringModel(cnn_m, C=6, turing_enabled=True), 6, 4, 1.2e-2, steps_cnn),
        ("H1_cnn2d_m_C10_6b4b", "H1", lambda: MitoticTuringModel(cnn_m, C=10, turing_enabled=True), 6, 4, 1.0e-2, steps_cnn),
        ("H1_cnn2d_m_C6_ablat_noTuring", "H1_ablat", lambda: MitoticTuringModel(cnn_m, C=6, turing_enabled=False), 6, 4, 1.2e-2, steps_cnn),
        ("H1_cnn2d_m_C6_unfold", "H1", lambda: MitoticTuringModel(cnn_m, C=6, turing_enabled=True, unfold_layers=True), 6, 4, 1.2e-2, steps_cnn),
        ("M1_cnn2d_m_C6_diff_6b4b", "M1", lambda: JsrRgMeraModel(cnn_m, C=6, disentangler=True, channel_diff=True), 6, 4, 1.2e-2, steps_cnn),
        ("M1_cnn2d_m_C6_ablat_unif", "M1_ablat", lambda: JsrRgMeraModel(cnn_m, C=6, disentangler=True, channel_diff=False), 6, 4, 1.2e-2, steps_cnn),
        ("M4_cnn2d_m_P6_6b4b", "M4", lambda: TuringSpecWeightModel(cnn_m, n_pairs=6, coupled_J=True), 8, 4, 2.0e-2, steps_cnn),

        # --- MLP [784, 128, 64, 10] End-to-End ---
        ("H3_mlp_K64_4b", "H3", lambda: QuasiMorphoModel(mlp_med, K=64, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2, steps_mlp),
        ("H3_mlp_K128_4b", "H3", lambda: QuasiMorphoModel(mlp_med, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2, steps_mlp),
        ("H3_mlp_K255_3b", "H3", lambda: QuasiMorphoModel(mlp_med, K=255, Kb=16, global_shared=True, freeze_shared=True), 8, 3, 3.0e-2, steps_mlp),
        ("H3_mlp_K255_4b", "H3", lambda: QuasiMorphoModel(mlp_med, K=255, Kb=16, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2, steps_mlp),
        ("H3_mlp_K255_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(mlp_med, K=255, Kb=16, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2, steps_mlp),
        ("H1_mlp_C6_6b4b", "H1", lambda: MitoticTuringModel(mlp_med, C=6, turing_enabled=True), 6, 4, 1.2e-2, steps_mlp),
        ("H1_mlp_C10_6b4b", "H1", lambda: MitoticTuringModel(mlp_med, C=10, turing_enabled=True), 6, 4, 1.0e-2, steps_mlp),
        ("M1_mlp_C6_diff_6b4b", "M1", lambda: JsrRgMeraModel(mlp_med, C=6, disentangler=True, channel_diff=True), 6, 4, 1.2e-2, steps_mlp),
    ]

    for seed in seeds:
        vsub = (seed == seeds[0])
        for idx, (name, fam, make_fn, bws, bwl, lr, st) in enumerate(configs):
            t0 = time.perf_counter()
            torch.manual_seed(4000 + seed * 50 + idx)
            m = make_fn().to(dev)
            train_vision_qat(m, task, steps=st, batch_size=512, lr=lr, bw_shared=bws, bw_layer=bwl)
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            rec = eval_and_record(name, fam, dataset, seed, ref, gb, dec, bd, task, dt, dec_ms, verify_sub=(vsub and idx < 4))
            results.append(rec)
            print(
                f"  [{dataset:13s} s={seed}] {name:30s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                f"id={rec['metrics']['id_acc']:.4f} | ood={rec['metrics']['ood_mean_acc']:.4f} "
                f"(sh={rec['metrics']['ood_shift_acc']:.3f} rt={rec['metrics']['ood_rot_acc']:.3f}) | {dt:.1f}s"
            )
    return results


def run_zero_shot_width_scaling(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2)) -> dict[str, Any]:
    """Train compact MLP at H=32, then unfold the EXACT SAME genome zero-shot to H=64, 128, 256!"""
    task = load_vision_task("mnist", device=dev, seed=42)
    base_spec = {"kind": "mlp", "dims": [784, 32, 32, 10], "act": "relu", "flatten": True}
    widths = (32, 64, 128, 256)
    records = []

    models_to_test = [
        ("H3_Continuum_MeanField_K128", lambda: QuasiMorphoModel(base_spec, K=128, Kb=8, continuum_coords=True, macro_env=True, mean_field=True, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2),
        ("H3_Index_NoCont_K128_ctrl", lambda: QuasiMorphoModel(base_spec, K=128, Kb=8, continuum_coords=False, macro_env=True, mean_field=False, global_shared=True, freeze_shared=True), 8, 4, 3.0e-2),
        ("H1_MitoticTuring_MeanField_C8", lambda: MitoticTuringModel(base_spec, C=8, turing_enabled=True, mean_field=True), 6, 4, 1.2e-2),
        ("M1_JSR_MERA_MeanField_C8", lambda: JsrRgMeraModel(base_spec, C=8, disentangler=True, channel_diff=True, mean_field=True), 6, 4, 1.2e-2),
    ]

    for name, make_fn, bws, bwl, lr in models_to_test:
        per_w: dict[int, list[float]] = {w: [] for w in widths}
        per_w_ood: dict[int, list[float]] = {w: [] for w in widths}
        coded_bits = []
        for seed in seeds:
            torch.manual_seed(9000 + seed)
            m = make_fn().to(dev)
            train_vision_qat(m, task, steps=800, batch_size=512, lr=lr, bw_shared=bws, bw_layer=bwl)
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            rep = account_model(name, "mnist_width_scale", dec, gb, ref, task.val_x[:8].cpu(), device="cpu", verify_subprocess=(seed == 0))
            assert rep.passed, rep.errors
            coded_bits.append(rep.genome_coded_bits)
            for w in widths:
                w_spec = {"kind": "mlp", "dims": [784, w, w, 10], "act": "relu", "flatten": True}
                gb_w = retarget_genome_arch(gb, w_spec)
                mw, _ = clean_room_reconstruct(dec, gb_w, device="cpu")
                ev = task.evaluate(mw.to(dev))
                per_w[w].append(ev["id_acc"])
                per_w_ood[w].append(ev["ood_mean_acc"])
        entry = {
            "method": name,
            "genome_coded_bits": round(float(np.mean(coded_bits)), 1),
            "widths": {
                str(w): {
                    "id_acc_mean": round(float(np.mean(per_w[w])), 4),
                    "id_acc_std": round(float(np.std(per_w[w])), 4),
                    "ood_acc_mean": round(float(np.mean(per_w_ood[w])), 4),
                }
                for w in widths
            },
        }
        records.append(entry)
        w_str = " | ".join(f"H={w}: {entry['widths'][str(w)]['id_acc_mean']:.4f}" for w in widths)
        print(f"  [WidthScale] {name:32s} ({int(entry['genome_coded_bits']):4d}b) | {w_str}")
    return {"train_width": 32, "eval_widths": list(widths), "results": records}


def summarize(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_key: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        by_key[(r["task"], r["method"])].append(r)
    summary = []
    for (task, method), rows in sorted(by_key.items()):
        m_agg = {}
        for mk in rows[0]["metrics"]:
            vals = [r["metrics"][mk] for r in rows]
            m_agg[f"{mk}_mean"] = round(float(np.mean(vals)), 5)
            m_agg[f"{mk}_std"] = round(float(np.std(vals)), 5)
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
    ap.add_argument("--steps", type=int, default=1000)
    args = ap.parse_args()

    dev = torch.device("mps")
    t0 = time.perf_counter()
    print("=== Domain 1A: MNIST (MLP + 2D-CNN + OOD) ===")
    r_m = run_vision_dataset(dev, "mnist", tuple(args.seeds), steps_cnn=args.steps, steps_mlp=args.steps)
    print("\n=== Domain 1B: Fashion-MNIST (MLP + 2D-CNN + OOD) ===")
    r_f = run_vision_dataset(dev, "fashion_mnist", tuple(args.seeds), steps_cnn=args.steps, steps_mlp=args.steps)
    print("\n=== Domain 1C: Zero-Shot Width Scaling (H=32 -> 64 -> 128 -> 256) ===")
    ws = run_zero_shot_width_scaling(dev, tuple(args.seeds))

    all_recs = r_m + r_f
    dt = time.perf_counter() - t0
    out = {
        "domain": "domain1_vision",
        "device": str(dev),
        "wall_sec": round(dt, 2),
        "peak_memory_mb": _peak_mem_mb(dev),
        "summary": summarize(all_recs),
        "zero_shot_width_scaling": ws,
        "runs": all_recs,
    }
    out_path = CAMPAIGN_DIR / "experiments/morpho/results/exp1_vision.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {len(all_recs)} verified runs + width scaling ({dt:.1f}s) -> {out_path}")


if __name__ == "__main__":
    main()
