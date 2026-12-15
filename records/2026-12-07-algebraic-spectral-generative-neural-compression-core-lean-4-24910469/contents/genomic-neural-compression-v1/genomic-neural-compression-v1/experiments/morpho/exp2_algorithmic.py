#!/usr/bin/env python3
"""Domain 2 Deep Dive: Algorithmic Groups (Z_31, D_4, Q_8, S_4) & Sequence RoPE Transformers.

Tests H4 (Wolpert Cell-Lineage Morphogen Connectome), H3 (Quasi-Morpho),
H1 (Mitotic-Turing), M1 (JSR-RG-MERA), and ablations end-to-end (including token
embeddings, QKV, proj, FFN, LayerNorms, biases, AND readout head — ZERO PRNG!)
across:
  2A. Finite Group Composition:
      - Z_31 modular addition (mod_add_31)
      - D_4 (dihedral, order 8), Q_8 (quaternion, order 8), S_4 (symmetric, order 24)
  2B. Sequence RoPE Transformers (zero-shot length generalization L=16 -> 32 -> 64):
      - associative_recall (vocab=64, d=64, H=4, L=2, d_ff=128 — exact harness match!)
      - parity (vocab=4), copy (vocab=16), reverse (vocab=16)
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
    WolpertMorphoModel,
)
from harness.bit_accounting import account_model
from harness.tasks import (
    GroupCompositionBenchmark,
    SequenceAlgoBenchmark,
    load_group_task,
    sync_device,
)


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


def train_group_qat(
    model: nn.Module,
    task: GroupCompositionBenchmark,
    *,
    steps: int = 2400,
    lr: float = 2.5e-2,
    weight_decay: float = 3e-2,
    bw_shared: int | None = None,
    bw_layer: int | None = None,
    qat_start_frac: float = 0.85,
) -> float:
    model.train()
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=weight_decay)
    qat_step = int(round(steps * qat_start_frac))
    running = torch.zeros((), device=task.device)
    if hasattr(model, "set_qat"):
        model.set_qat(None, None)
    for step in range(steps):
        if step == qat_step and hasattr(model, "set_qat") and bw_layer is not None:
            model.set_qat(bw_shared, bw_layer)
            for pg in opt.param_groups:
                pg["lr"] = lr * 0.25
        opt.zero_grad(set_to_none=True)
        loss = F.cross_entropy(model(task.train_x), task.train_y)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def train_seq_qat(
    model: nn.Module,
    task: SequenceAlgoBenchmark,
    *,
    steps: int = 2500,
    batch_size: int = 256,
    lr: float = 1.2e-2,
    weight_decay: float = 1e-3,
    bw_shared: int | None = None,
    bw_layer: int | None = None,
    qat_start_frac: float = 0.72,
) -> float:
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
        inp, tgt, mask = task.sample_batch(batch_size)
        opt.zero_grad(set_to_none=True)
        logits = model(inp)
        loss = F.cross_entropy(logits[mask], tgt[mask])
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
        sched.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def eval_and_record(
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
    verify_sub: bool,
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
        verify_subprocess=verify_sub,
    )
    assert rep.passed, f"Accounting FAILED for {name} (seed {seed}) on {task_name}: {rep.errors}"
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
        "ref_param_count": rep.reference_param_count,
        "compression_ratio_genome": rep.compression_ratio_genome_only,
        "max_weight_err": rep.max_weight_abs_err,
        "max_fwd_err": rep.max_forward_abs_err,
        "cross_process_deterministic": rep.cross_process_deterministic,
        "sha256_decoder": rep.sha256_decoder,
    }


def run_groups(dev: torch.device, seeds: tuple[int, ...], steps: int = 2400) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    group_specs = [
        ("mod_add", 31, "group_z31"),
        ("d4", 8, "group_d4"),
        ("q8", 8, "group_q8"),
        ("s4", 24, "group_s4"),
    ]
    for gname, order_p, tag in group_specs:
        task = load_group_task(gname, order_param=order_p, device=dev, seed=42)
        h_dim = 64 if order_p >= 24 else 32
        g_mlp = {"kind": "mlp", "dims": [task.input_dim, h_dim, h_dim, task.num_classes], "act": "gelu", "flatten": False}
        probe = task.val_x[:16]
        print(f"\n--- Group {tag} (order={task.order}, train={task.train_x.shape[0]}, test={task.test_x.shape[0]}) ---")

        if tag == "group_z31":
            configs = [
                ("H3_K64_4b", "H3", lambda: QuasiMorphoModel(g_mlp, K=64, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 3e-2, steps),
                ("H3_K128_4b", "H3", lambda: QuasiMorphoModel(g_mlp, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 5e-2, steps),
                ("H3_K128_6b", "H3", lambda: QuasiMorphoModel(g_mlp, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 6, 3e-2, 8e-2, steps),
                ("H3_K128_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(g_mlp, K=128, Kb=8, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 5e-2, steps),
                ("H1_C6_6b4b", "H1", lambda: MitoticTuringModel(g_mlp, C=6, turing_enabled=True), 6, 4, 1.5e-2, 2e-2, int(steps * 0.5)),
                ("M1_C6_diff_6b4b", "M1", lambda: JsrRgMeraModel(g_mlp, C=6, disentangler=True, channel_diff=True), 6, 4, 1.5e-2, 2e-2, int(steps * 0.5)),
            ]
        elif tag == "group_s4":
            configs = [
                ("H3_K64_4b", "H3", lambda: QuasiMorphoModel(g_mlp, K=64, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 5e-2, steps),
                ("H3_K128_4b", "H3", lambda: QuasiMorphoModel(g_mlp, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 8e-2, steps),
                ("H3_K128_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(g_mlp, K=128, Kb=8, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 8e-2, steps),
                ("H4_Wlp_Q2_ord1_4b", "H4", lambda: WolpertMorphoModel(g_mlp, Q_blk=2, order=1), 8, 4, 2e-2, 5e-2, steps),
                ("H1_C6_6b4b", "H1", lambda: MitoticTuringModel(g_mlp, C=6, turing_enabled=True), 6, 4, 1.5e-2, 2e-2, int(steps * 0.5)),
                ("M1_C6_diff_6b4b", "M1", lambda: JsrRgMeraModel(g_mlp, C=6, disentangler=True, channel_diff=True), 6, 4, 1.5e-2, 2e-2, int(steps * 0.5)),
            ]
        else:
            configs = [
                ("H3_K32_4b", "H3", lambda: QuasiMorphoModel(g_mlp, K=32, Kb=4, global_shared=True, freeze_shared=True), 8, 4, 3e-2, 3e-2, int(steps * 0.6)),
                ("H4_Wlp_Q2_ord1_4b", "H4", lambda: WolpertMorphoModel(g_mlp, Q_blk=2, order=1), 8, 4, 2e-2, 3e-2, int(steps * 0.6)),
                ("H1_C4_6b4b", "H1", lambda: MitoticTuringModel(g_mlp, C=4, turing_enabled=True), 6, 4, 1.5e-2, 2e-2, int(steps * 0.5)),
                ("M1_C4_diff_6b4b", "M1", lambda: JsrRgMeraModel(g_mlp, C=4, disentangler=True, channel_diff=True), 6, 4, 1.5e-2, 2e-2, int(steps * 0.5)),
            ]

        for seed in seeds:
            vsub = (seed == seeds[0])
            for idx, (name, fam, make_fn, bws, bwl, lr, wd, st) in enumerate(configs):
                t0 = time.perf_counter()
                torch.manual_seed(7000 + seed * 30 + idx)
                m = make_fn().to(dev)
                train_group_qat(m, task, steps=st, lr=lr, weight_decay=wd, bw_shared=bws, bw_layer=bwl)
                sync_device(dev)
                dt = time.perf_counter() - t0
                td0 = time.perf_counter()
                ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
                dec_ms = (time.perf_counter() - td0) * 1000.0
                metrics = task.evaluate(ref.to(dev))
                rec = eval_and_record(name, fam, tag, seed, ref, gb, dec, bd, probe, metrics, dt, dec_ms, dev, verify_sub=(vsub and idx < 2))
                results.append(rec)
                print(
                    f"  [{tag:9s} s={seed}] {name:24s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                    f"tr={metrics['train_acc']:.3f} val={metrics['val_acc']:.3f} test={metrics['test_unseen_acc']:.4f} | {dt:.1f}s"
                )
    return results


def run_sequences(dev: torch.device, seeds: tuple[int, ...], steps: int = 2500) -> list[dict[str, Any]]:
    results: list[dict[str, Any]] = []
    seq_jobs = [
        ("associative_recall", 64, {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}, steps),
        ("parity", 4, {"kind": "transformer", "vocab": 4, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": True}, 1000),
        ("copy", 16, {"kind": "transformer", "vocab": 16, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": True}, 1200),
        ("reverse", 16, {"kind": "transformer", "vocab": 16, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": True}, 1200),
    ]

    for task_name, vocab, tf_spec, st in seq_jobs:
        seq_task = SequenceAlgoBenchmark(task_name, vocab_size=vocab, train_len=16, eval_lengths=(16, 32, 64), device=dev, seed=42)
        probe, _, _ = seq_task.sample_batch(8, seq_len=16, seed=0)
        tag = f"seq_{task_name}"
        print(f"\n--- Sequence RoPE Transformer: {tag} (V={vocab}, d={tf_spec['d_model']}, L=16->32->64) ---")

        if task_name == "associative_recall":
            configs = [
                ("H4_Wlp_Q2_ord1_4b", "H4", lambda: WolpertMorphoModel(tf_spec, Q_blk=2, order=1), 8, 4, 1.2e-2, st),
                ("H4_Wlp_Q4_ord1_3b", "H4", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1), 8, 3, 1.2e-2, st),
                ("H4_Wlp_Q4_ord1_4b", "H4", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1), 8, 4, 1.2e-2, st),
                ("H4_Wlp_Q4_ord2_4b", "H4", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=2), 8, 4, 1.2e-2, st),
                ("H4_Wlp_Q4_ablat_NoWlp", "H4_ablat", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1, use_wolpert=False), 8, 4, 1.2e-2, st),
                ("H4_Wlp_Q4_ablat_NoSgn", "H4_ablat", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1, use_sgn=False), 8, 4, 1.2e-2, st),
                ("H3_tf_K128_4b", "H3", lambda: QuasiMorphoModel(tf_spec, K=128, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2, 1200),
                ("H3_tf_K128_ablat_smooth", "H3_ablat", lambda: QuasiMorphoModel(tf_spec, K=128, Kb=8, quasi_enabled=False, macro_env=True, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2, 1200),
                ("H1_tf_C6_6b4b", "H1", lambda: MitoticTuringModel(tf_spec, C=6, turing_enabled=True), 6, 4, 1.0e-2, 900),
                ("M1_tf_C6_diff_6b4b", "M1", lambda: JsrRgMeraModel(tf_spec, C=6, disentangler=True, channel_diff=True), 6, 4, 1.0e-2, 900),
            ]
        else:
            configs = [
                ("H4_Wlp_Q2_ord1_4b", "H4", lambda: WolpertMorphoModel(tf_spec, Q_blk=2, order=1), 8, 4, 1.5e-2, st),
                ("H4_Wlp_Q4_ord1_4b", "H4", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1), 8, 4, 1.5e-2, st),
                ("H4_Wlp_Q4_ablat_NoWlp", "H4_ablat", lambda: WolpertMorphoModel(tf_spec, Q_blk=4, order=1, use_wolpert=False), 8, 4, 1.5e-2, st),
                ("H3_tf_K64_4b", "H3", lambda: QuasiMorphoModel(tf_spec, K=64, Kb=8, global_shared=True, freeze_shared=True), 8, 4, 2.0e-2, st),
                ("H1_tf_C6_6b4b", "H1", lambda: MitoticTuringModel(tf_spec, C=6, turing_enabled=True), 6, 4, 1.0e-2, 800),
                ("M1_tf_C6_diff_6b4b", "M1", lambda: JsrRgMeraModel(tf_spec, C=6, disentangler=True, channel_diff=True), 6, 4, 1.0e-2, 800),
            ]

        for seed in seeds:
            vsub = (seed == seeds[0])
            for idx, (name, fam, make_fn, bws, bwl, lr, s_cur) in enumerate(configs):
                t0 = time.perf_counter()
                torch.manual_seed(8000 + seed * 30 + idx)
                m = make_fn().to(dev)
                train_seq_qat(m, seq_task, steps=s_cur, batch_size=256, lr=lr, bw_shared=bws, bw_layer=bwl)
                sync_device(dev)
                dt = time.perf_counter() - t0
                td0 = time.perf_counter()
                ref, gb, dec, bd = m.export_compressed(bw_shared=bws, bw_layer=bwl)
                dec_ms = (time.perf_counter() - td0) * 1000.0
                metrics = seq_task.evaluate(ref.to(dev), batch_size=256)
                rec = eval_and_record(name, fam, tag, seed, ref, gb, dec, bd, probe, metrics, dt, dec_ms, dev, verify_sub=(vsub and idx < 4))
                results.append(rec)
                print(
                    f"  [{tag:22s} s={seed}] {name:24s} | cod={rec['four_numbers']['genome_coded_bits']:5d}b | "
                    f"L16={metrics['id_tok_acc']:.3f} L32={metrics['ood_L32_tok_acc']:.3f} L64={metrics['ood_L64_tok_acc']:.3f} | {dt:.1f}s"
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
            dd = 1 if len(vals) > 1 else 0
            m_agg[f"{mk}_mean"] = round(float(np.mean(vals)), 5)
            m_agg[f"{mk}_std"] = round(float(np.std(vals, ddof=dd)), 5)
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
    ap.add_argument("--steps-group", type=int, default=2400)
    ap.add_argument("--steps-seq", type=int, default=2500)
    args = ap.parse_args()

    dev = torch.device("mps")
    t0 = time.perf_counter()
    r_g = run_groups(dev, tuple(args.seeds), steps=args.steps_group)
    r_s = run_sequences(dev, tuple(args.seeds), steps=args.steps_seq)
    all_recs = r_g + r_s
    dt = time.perf_counter() - t0
    out = {
        "domain": "domain2_algorithmic",
        "device": str(dev),
        "wall_sec": round(dt, 2),
        "peak_memory_mb": _peak_mem_mb(dev),
        "summary": summarize(all_recs),
        "runs": all_recs,
    }
    out_path = CAMPAIGN_DIR / "experiments/morpho/results/exp2_algorithmic.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {len(all_recs)} verified algorithmic runs ({dt:.1f}s) -> {out_path}")


if __name__ == "__main__":
    main()
