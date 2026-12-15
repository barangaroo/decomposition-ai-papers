#!/usr/bin/env python3
"""Domain 4 Deep Dive: PDE Operators (1D Burgers 32->64->128 & 2D RD 32->64).

Tests:
  - M4 (Turing-SpecNet) native resolution-invariant spectral PDE operator across
    bit budgets (~400 b to ~4,500 b) on BOTH burgers_1d (32->64->128) and rd_2d (32->64)
  - Clean M4 Ablation: coupled multi-species J (Turing resonance) vs diagonal J=0
  - H1 (Mitotic-Turing), M1 (JSR-RG-MERA), H3 (Quasi-Morpho) generating circular
    PDE Conv1D/2D networks end-to-end vs B0/B1 references
  - Full Gate G0-G3 clean-room verification (verify_subprocess=True on seed 0)
    and 3-seed statistics.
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

from experiments.morpho.mechanisms import (
    JsrRgMeraModel,
    MitoticTuringModel,
    QuasiMorphoModel,
    TuringSpecOperatorModel,
)
from harness.baselines import build_target_model, compress_dense_model
from harness.bit_accounting import account_model
from harness.tasks import PDEOperatorBenchmark, sync_device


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


def train_pde_qat(
    model: nn.Module,
    task: PDEOperatorBenchmark,
    *,
    steps: int,
    batch_size: int = 256,
    lr: float = 1e-2,
    weight_decay: float = 1e-4,
    bw_shared: int | None = None,
    bw_layer: int | None = None,
    qat_start_frac: float = 0.60,
) -> float:
    """High-utilization MPS training loop: zero inner-loop syncs, FP32 -> STE QAT."""
    model.train()
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=weight_decay)
    sched = _warmup_cosine(opt, steps)
    n = task.train_x.shape[0]
    bs = min(batch_size, n)
    qat_step = int(round(steps * qat_start_frac))
    running = torch.zeros((), device=task.device)

    if hasattr(model, "set_qat"):
        model.set_qat(None, None)

    for step in range(steps):
        if step == qat_step and hasattr(model, "set_qat") and bw_layer is not None:
            model.set_qat(bw_shared, bw_layer)
        idx = torch.randint(0, n, (bs,), device=task.device)
        xb, yb = task.train_x[idx], task.train_y[idx]
        opt.zero_grad(set_to_none=True)
        pred = model(xb)
        diff = pred - yb
        mse = diff.pow(2).mean()
        rel = (diff.flatten(1).norm(dim=1) / yb.flatten(1).norm(dim=1).clamp(min=1e-5)).mean()
        loss = mse + 0.05 * rel
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        sched.step()
        running += mse.detach()
    return float((running / max(1, steps)).item())


def eval_and_record(
    name: str,
    family: str,
    pde_name: str,
    seed: int,
    ref_model: nn.Module,
    gb: bytes,
    dec: str,
    bd: dict[str, int],
    task: PDEOperatorBenchmark,
    wall_sec: float,
    dec_ms: float,
    verify_sub: bool,
) -> dict[str, Any]:
    probe = task.val_x[:8].detach().cpu()
    rep = account_model(
        method_name=name,
        task_name=f"pde_{pde_name}",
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
    assert rep.passed, f"Accounting FAILED for {name} (seed {seed}): {rep.errors}"
    ref_gpu = ref_model.to(task.device)
    metrics = task.evaluate(ref_gpu)
    return {
        "family": family,
        "method": name,
        "task": f"pde_{pde_name}",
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
        "max_weight_err": rep.max_weight_abs_err,
        "max_fwd_err": rep.max_forward_abs_err,
        "cross_process_deterministic": rep.cross_process_deterministic,
        "sha256_decoder": rep.sha256_decoder,
    }


def run_burgers_1d(dev: torch.device, seeds: tuple[int, ...], steps: int = 1000) -> list[dict[str, Any]]:
    task = PDEOperatorBenchmark(
        "burgers_1d", train_res=32, eval_resolutions=(32, 64, 128),
        n_train=2048, n_val=256, n_test=256, device=dev, seed=42,
    )
    results: list[dict[str, Any]] = []
    conv_spec = {"kind": "pde_conv1d", "channels": [1, 16, 16, 1], "k": 5}

    m4_configs = [
        # (name, n_layers, hidden_ch, n_pairs, coupled_J, bw_s, bw_l, lr)
        ("M4_op1d_L2_h4_P1_4b", 2, 4, 1, True, 8, 4, 1.5e-2),
        ("M4_op1d_L2_h4_P1_6b", 2, 4, 1, True, 8, 6, 1.5e-2),
        ("M4_op1d_L3_h6_P2_6b", 3, 6, 2, True, 8, 6, 1.2e-2),
        ("M4_op1d_L3_h8_P2_4b", 3, 8, 2, True, 8, 4, 1.0e-2),
        ("M4_op1d_L3_h8_P2_6b", 3, 8, 2, True, 8, 6, 1.0e-2),
        ("M4_op1d_L3_h8_P2_6b_ablat_Jdiag", 3, 8, 2, False, 8, 6, 1.0e-2),
        ("M4_op1d_L4_h10_P2_6b", 4, 10, 2, True, 8, 6, 8e-3),
    ]

    for seed in seeds:
        vsub = (seed == seeds[0])
        for cfg in m4_configs:
            name, nl, hc, P, cj, bws, bwl, lr = cfg
            t0 = time.perf_counter()
            torch.manual_seed(1000 + seed)
            m = TuringSpecOperatorModel(is_2d=False, n_layers=nl, hidden_ch=hc, n_pairs=P, act="gelu", coupled_J=cj).to(dev)
            train_pde_qat(m, task, steps=steps, batch_size=256, lr=lr, bw_shared=bws, bw_layer=bwl)
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            rec = eval_and_record(name, "M4", "burgers_1d", seed, ref, gb, dec, bd, task, dt, dec_ms, verify_sub=vsub)
            results.append(rec)
            print(
                f"  [burgers_1d s={seed}] {name:34s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                f"id={rec['metrics']['id_rel_l2']:.4f} | r64={rec['metrics']['ood_res64_rel_l2']:.4f} | "
                f"r128={rec['metrics']['ood_res128_rel_l2']:.4f} | hf={rec['metrics']['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s"
            )

        # Also test H1, M1, H3 generating standard Conv1D PDE surrogate (for architectural contrast!)
        conv_gens = [
            ("H1_conv1d_C4_6b4b", "H1", lambda: MitoticTuringModel(conv_spec, C=4), 6, 4, 8e-3),
            ("M1_conv1d_C4_6b4b", "M1", lambda: JsrRgMeraModel(conv_spec, C=4), 6, 4, 8e-3),
            ("H3_conv1d_K32_4b", "H3", lambda: QuasiMorphoModel(conv_spec, K=32, Kb=4, global_shared=True), 8, 4, 1.5e-2),
        ]
        for name, fam, make_fn, bws, bwl, lr in conv_gens:
            t0 = time.perf_counter()
            torch.manual_seed(2000 + seed)
            m = make_fn().to(dev)
            train_pde_qat(m, task, steps=steps, batch_size=256, lr=lr, bw_shared=bws, bw_layer=bwl)
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            rec = eval_and_record(name, fam, "burgers_1d", seed, ref, gb, dec, bd, task, dt, dec_ms, verify_sub=vsub)
            results.append(rec)
            print(
                f"  [burgers_1d s={seed}] {name:34s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                f"id={rec['metrics']['id_rel_l2']:.4f} | r64={rec['metrics']['ood_res64_rel_l2']:.4f} | "
                f"r128={rec['metrics']['ood_res128_rel_l2']:.4f} | hf={rec['metrics']['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s"
            )
    return results


def run_rd_2d(dev: torch.device, seeds: tuple[int, ...], steps: int = 500) -> list[dict[str, Any]]:
    task = PDEOperatorBenchmark(
        "rd_2d", train_res=32, eval_resolutions=(32, 64),
        n_train=1024, n_val=128, n_test=128, device=dev, seed=42,
    )
    results: list[dict[str, Any]] = []
    conv2_spec = {"kind": "pde_conv2d", "channels": [1, 8, 8, 1], "k": 5}

    # 0-bit identity reference metric for context
    with torch.no_grad():
        id_mod = nn.Identity().to(dev)
        print("  [rd_2d] 0-bit Identity floor:", task.evaluate(id_mod))

    m4_2d_configs = [
        ("M4_op2d_L2_h4_P1_4b", 2, 4, 1, True, 8, 4, 1.5e-2),
        ("M4_op2d_L2_h4_P1_6b", 2, 4, 1, True, 8, 6, 1.5e-2),
        ("M4_op2d_L2_h6_P2_6b", 2, 6, 2, True, 8, 6, 1.2e-2),
        ("M4_op2d_L2_h8_P2_6b", 2, 8, 2, True, 8, 6, 1.0e-2),
        ("M4_op2d_L2_h8_P2_6b_ablat_Jdiag", 2, 8, 2, False, 8, 6, 1.0e-2),
    ]

    for seed in seeds:
        vsub = (seed == seeds[0])
        for name, nl, hc, P, cj, bws, bwl, lr in m4_2d_configs:
            t0 = time.perf_counter()
            torch.manual_seed(3000 + seed)
            m = TuringSpecOperatorModel(is_2d=True, n_layers=nl, hidden_ch=hc, n_pairs=P, act="gelu", coupled_J=cj).to(dev)
            train_pde_qat(m, task, steps=steps, batch_size=128, lr=lr, bw_shared=bws, bw_layer=bwl)
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            rec = eval_and_record(name, "M4", "rd_2d", seed, ref, gb, dec, bd, task, dt, dec_ms, verify_sub=vsub)
            results.append(rec)
            print(
                f"  [rd_2d      s={seed}] {name:34s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                f"id={rec['metrics']['id_rel_l2']:.4f} | r64={rec['metrics']['ood_res64_rel_l2']:.4f} | "
                f"hf={rec['metrics']['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s"
            )

        # Fair B1 Conv2D reference on rd_2d + H1 / H3 Conv2D
        t0 = time.perf_counter()
        torch.manual_seed(3500 + seed)
        mb1 = build_target_model(conv2_spec).to(dev)
        train_pde_qat(mb1, task, steps=steps, batch_size=128, lr=5e-3)
        sync_device(dev)
        dt = time.perf_counter() - t0
        td0 = time.perf_counter()
        ref_b1, gb_b1, dec_b1, bd_b1 = compress_dense_model(mb1, conv2_spec, sparsity=0.5, bit_width=4)
        dec_ms = (time.perf_counter() - td0) * 1000.0
        rec = eval_and_record("B1_conv2d_s8_p50_4b", "B1_ref", "rd_2d", seed, ref_b1, gb_b1, dec_b1, bd_b1, task, dt, dec_ms, verify_sub=False)
        results.append(rec)
        print(
            f"  [rd_2d      s={seed}] {'B1_conv2d_s8_p50_4b':34s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
            f"id={rec['metrics']['id_rel_l2']:.4f} | r64={rec['metrics']['ood_res64_rel_l2']:.4f} | "
            f"hf={rec['metrics']['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s"
        )

        for name, fam, make_fn, bws, bwl, lr in [
            ("H1_conv2d_C4_6b4b", "H1", lambda: MitoticTuringModel(conv2_spec, C=4), 6, 4, 8e-3),
            ("H3_conv2d_K32_4b", "H3", lambda: QuasiMorphoModel(conv2_spec, K=32, Kb=4, global_shared=True), 8, 4, 1.5e-2),
        ]:
            t0 = time.perf_counter()
            torch.manual_seed(3600 + seed)
            m = make_fn().to(dev)
            train_pde_qat(m, task, steps=steps, batch_size=128, lr=lr, bw_shared=bws, bw_layer=bwl)
            sync_device(dev)
            dt = time.perf_counter() - t0
            td0 = time.perf_counter()
            ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
            dec_ms = (time.perf_counter() - td0) * 1000.0
            rec = eval_and_record(name, fam, "rd_2d", seed, ref, gb, dec, bd, task, dt, dec_ms, verify_sub=vsub)
            results.append(rec)
            print(
                f"  [rd_2d      s={seed}] {name:34s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                f"id={rec['metrics']['id_rel_l2']:.4f} | r64={rec['metrics']['ood_res64_rel_l2']:.4f} | "
                f"hf={rec['metrics']['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s"
            )
    return results


def summarize(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    by_key: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        by_key[(r["task"], r["method"])].append(r)
    summary = []
    for (task, method), rows in sorted(by_key.items()):
        m_keys = list(rows[0]["metrics"].keys())
        m_agg = {}
        for mk in m_keys:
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
    ap.add_argument("--steps-1d", type=int, default=1000)
    ap.add_argument("--steps-2d", type=int, default=500)
    args = ap.parse_args()

    dev = torch.device("mps")
    t0 = time.perf_counter()
    print("=== Domain 4: 1D Burgers (32 -> 64 -> 128 + HighFreq OOD) ===")
    r1 = run_burgers_1d(dev, tuple(args.seeds), steps=args.steps_1d)
    print("\n=== Domain 4: 2D Reaction-Diffusion (32 -> 64 + HighFreq OOD) ===")
    r2 = run_rd_2d(dev, tuple(args.seeds), steps=args.steps_2d)
    all_recs = r1 + r2
    summary = summarize(all_recs)
    dt = time.perf_counter() - t0

    out = {
        "domain": "domain4_pde",
        "device": str(dev),
        "wall_sec": round(dt, 2),
        "peak_memory_mb": _peak_mem_mb(dev),
        "summary": summary,
        "runs": all_recs,
    }
    out_path = CAMPAIGN_DIR / "experiments/morpho/results/exp4_pde.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {len(all_recs)} verified runs ({dt:.1f}s) -> {out_path}")


if __name__ == "__main__":
    main()
