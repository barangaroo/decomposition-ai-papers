#!/usr/bin/env python3
"""5-Seed Headline Winners Verification Suite (Gates G0-G5, Track A + Track C).

ALL models across ALL 4 domains (Vision MLP/CNN2D, Sequence RoPE Transformer,
Continuous Control MLP, and 1D/2D Resolution-Invariant Spectral PDE Operators)
are decoded by the EXACT SAME unmodified <=4,096 B universal zero-PRNG decoder
(`experiments/spectral/decoder_trackc.py`, identical to `decoder.py`), with:
  - 5 pre-registered seeds [0, 1, 2, 3, 4] (n_candidates_evaluated=1, zero tuning on test)
  - Clean-room subprocess round-trip verification (`verify_subprocess=True`) on EVERY seed
  - Unbiased sample std (`ddof=1`), 95% Student-t CI (t_{4,0.975}=2.776445),
    two-sided Welch's t-test and Mann-Whitney U p-values vs locked 5-seed baselines
    in `harness/baseline_5seed_and_fno.json`.
"""
from __future__ import annotations

import argparse
import hashlib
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
from scipy import stats
import torch

from experiments.spectral.run_algorithmic import train_sequence_qadmm
from experiments.spectral.run_control import (
    train_acrobot_shac,
    train_pendulum_shac,
    train_reacher2d_shac,
)
from experiments.spectral.run_pde import train_pde
from experiments.spectral.run_vision import train_vision_gen
from experiments.spectral.spectral_engines import (
    DEC_TC_SRC,
    M2WeilSubspaceNet,
    peak_mem_mb,
    verify_and_account,
)
from harness.bit_accounting import audit_decoder_source
from harness.tasks import (
    BatchedControlEnv,
    PDEOperatorBenchmark,
    SequenceAlgoBenchmark,
    get_device,
    load_vision_task,
    sync_device,
)
from verify.test_bit_accounting_tamper import audit_decoder_ast

T_CRIT_DF4_95 = 2.7764451051977987


def _stats_5(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    n = len(a)
    mean = float(a.mean())
    std = float(a.std(ddof=1)) if n > 1 else 0.0
    t_crit = float(stats.t.ppf(0.975, df=n - 1)) if n > 1 else 0.0
    ci95 = t_crit * std / math.sqrt(n) if n > 1 else 0.0
    return {
        "mean": round(mean, 5),
        "std": round(std, 5),
        "ci95_half": round(ci95, 5),
        "min": round(float(a.min()), 5),
        "max": round(float(a.max()), 5),
    }


def _compare_vs_baselines(
    records: list[dict[str, Any]],
    baseline_path: Path,
) -> list[dict[str, Any]]:
    if not baseline_path.exists():
        return []
    bdata = json.loads(baseline_path.read_text())
    brecs = bdata.get("all_5seed_records", bdata.get("records", []))

    # Index baseline per-seed values by (task, method)
    b_idx: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in brecs:
        b_idx[(r["task"], r["method"])].append(r)

    o_idx: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        o_idx[(r["task"], r["method"])].append(r)

    # Pre-registered head-to-head comparison pairs: (task, our_method, base_method, metric_key, higher_is_better)
    pairs = [
        # Domain 1A: MNIST
        ("mnist", "TC_M2_Cauchy256_cnns_d512_3b", "B5_sublora_d768_4bit", "id_acc", True),
        ("mnist", "TC_M2_Cauchy256_cnns_d512_3b", "B5_sublora_d768_4bit", "ood_mean_acc", True),
        ("mnist", "TC_M2_Cauchy256_cnns_d512_3b", "B2_kronecker_r1_4bit", "id_acc", True),
        ("mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B1_cnn2d_m_p0_4bit", "ood_mean_acc", True),
        ("mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B3_zador_learned_latent_c8_h32_6b", "id_acc", True),
        ("mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B3_zador_learned_latent_c8_h32_6b", "ood_mean_acc", True),
        ("mnist", "TC_M2_Cauchy256_cnnm_d2048_3b", "B1_cnn2d_m_p0_4bit", "id_acc", True),
        ("mnist", "TC_M2_Cauchy256_cnnm_d2048_3b", "B1_cnn2d_m_p0_4bit", "ood_mean_acc", True),
        ("mnist", "TC_M2_Cauchy256_mlp_d1024_3b", "B5_sublora_d768_4bit", "id_acc", True),
        ("mnist", "TC_M2_Cauchy256_mlp_d1024_3b", "B5_sublora_d768_4bit", "ood_mean_acc", True),
        # Domain 1B: Fashion-MNIST
        ("fashion_mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B5_sublora_d768_4bit", "id_acc", True),
        ("fashion_mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B5_sublora_d768_4bit", "ood_mean_acc", True),
        ("fashion_mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B2_kronecker_r4_4bit", "id_acc", True),
        ("fashion_mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B1_cnn2d_m_p0_4bit", "id_acc", True),
        ("fashion_mnist", "TC_M2_Cauchy256_cnns_d1024_3b", "B3_zador_learned_latent_c8_h32_6b", "ood_mean_acc", True),
        ("fashion_mnist", "TC_M2_Cauchy256_cnnm_d2048_3b", "B0_linear_4bit", "id_acc", True),
        ("fashion_mnist", "TC_M2_Cauchy256_cnnm_d2048_3b", "B0_linear_4bit", "ood_mean_acc", True),
        # Domain 2: Sequence Transformer Associative Recall (V=64, L=16 -> 32 -> 64)
        ("seq_associative_recall", "TC_M2_Cauchy256_tf32_d2560_4b_QADMM", "B1_tf_p75_3bit", "id_tok_acc", True),
        ("seq_associative_recall", "TC_M2_Cauchy256_tf32_d2560_4b_QADMM", "B1_tf_p75_3bit", "ood_L32_tok_acc", True),
        ("seq_associative_recall", "TC_M2_Cauchy256_tf32_d4096_3b_QADMM", "B1_tf_p75_3bit", "id_tok_acc", True),
        ("seq_associative_recall", "TC_M2_Cauchy256_tf32_d4096_3b_QADMM", "B1_tf_p75_3bit", "ood_L32_tok_acc", True),
        ("seq_associative_recall", "TC_M2_Cauchy256_tf64_d4096_3b_QADMM", "B1_tf_p75_3bit", "id_tok_acc", True),
        ("seq_associative_recall", "TC_M2_Cauchy256_tf64_d4096_3b_QADMM", "B1_tf_p75_3bit", "ood_L64_tok_acc", True),
        # Domain 3: Control Pendulum
        ("ctrl_pendulum", "TC_M2_Cauchy64_ctrl_d128_4b_g4", "B1_mlp_tiny8_4bit", "id_return", True),
        ("ctrl_pendulum", "TC_M2_Cauchy64_ctrl_d128_4b_g4", "B1_mlp_tiny8_4bit", "ood_mean_return", True),
        ("ctrl_pendulum", "TC_M2_Cauchy64_ctrl_d128_4b_g4", "B2_kronecker_r2_4bit", "id_return", True),
        ("ctrl_pendulum", "TC_M2_Cauchy64_ctrl_d192_4b_g4", "B3_zador_binary_index_6bit", "id_return", True),
        ("ctrl_pendulum", "TC_M2_Cauchy64_ctrl_d192_4b_g4", "B3_zador_binary_index_6bit", "ood_mean_return", True),
        ("ctrl_pendulum", "TC_M2_Cauchy64_ctrl_d192_4b_g4", "B1_mlp32_p0_6bit", "id_return", True),
        # Domain 4: PDE 1D Burgers (32 -> 64 -> 128 + High-Freq vs B2_FNO & Conv1D)
        ("pde_burgers_1d", "TC_M2_Cauchy64_spec1d_d160_4b_g4", "B2_fno1d_w8_m6_L2_4bit", "ood_res128_rel_l2", False),
        ("pde_burgers_1d", "TC_M2_Cauchy64_spec1d_d160_4b_g4", "B2_fno1d_w8_m6_L2_4bit", "ood_highfreq_rel_l2", False),
        ("pde_burgers_1d", "TC_M2_Cauchy64_spec1d_d192_5b_g4", "B2_fno1d_w8_m8_L2_6bit", "ood_res128_rel_l2", False),
        ("pde_burgers_1d", "TC_M2_Cauchy64_spec1d_d192_5b_g4", "B2_fno1d_w8_m8_L2_6bit", "ood_highfreq_rel_l2", False),
        ("pde_burgers_1d", "TC_M2_Cauchy64_spec1d_d192_5b_g4_700st", "B2_fno1d_w4_m4_L2_4bit", "ood_res128_rel_l2", False),
        ("pde_burgers_1d", "TC_M2_Cauchy64_spec1d_d192_5b_g4", "B1_conv1d_m16_p0_6bit", "ood_res128_rel_l2", False),
    ]

    out: list[dict[str, Any]] = []
    for task, om, bm, mk, hib in pairs:
        orows = o_idx.get((task, om), [])
        brows = b_idx.get((task, bm), [])
        if not orows or not brows:
            continue
        ov = [float(r["metrics"][mk]) for r in orows if mk in r["metrics"]]
        bv = [float(r["metrics"][mk]) for r in brows if mk in r["metrics"]]
        if len(ov) < 2 or len(bv) < 2:
            continue
        obits = float(np.mean([r["four_numbers"]["genome_coded_bits"] for r in orows]))
        bbits = float(np.mean([r.get("four_numbers", r["accounting"])["genome_coded_bits"] for r in brows]))
        t_stat, p_welch = stats.ttest_ind(ov, bv, equal_var=False)
        u_stat, p_mwu = stats.mannwhitneyu(ov, bv, alternative="two-sided")
        out.append({
            "task": task,
            "our_method": om,
            "baseline_method": bm,
            "metric": mk,
            "higher_is_better": hib,
            "our_coded_bits_mean": round(obits, 1),
            "baseline_coded_bits_mean": round(bbits, 1),
            "bit_compression_factor": round(bbits / max(1.0, obits), 3),
            "our_metric": _stats_5(ov),
            "baseline_metric": _stats_5(bv),
            "welch_t": round(float(t_stat), 4) if math.isfinite(float(t_stat)) else None,
            "welch_p": round(float(p_welch), 6) if math.isfinite(float(p_welch)) else None,
            "mannwhitney_u": round(float(u_stat), 4),
            "mannwhitney_p": round(float(p_mwu), 6),
        })
    return out


def run_all_5seed(seeds: tuple[int, ...], device: torch.device) -> dict[str, Any]:
    # Hard pre-flight Track-C <= 4,096 B audit
    dec_path = SPECTRAL_DIR / "decoder_trackc.py"
    dec_copy = SPECTRAL_DIR / "decoder.py"
    raw_bytes = dec_path.read_bytes()
    assert len(raw_bytes) <= 4096, f"decoder_trackc.py exceeds 4096 B: {len(raw_bytes)}"
    if dec_copy.exists():
        assert dec_copy.read_bytes() == raw_bytes, "decoder.py differs from decoder_trackc.py"
    a_src = audit_decoder_source(DEC_TC_SRC)
    a_ast = audit_decoder_ast(DEC_TC_SRC)
    assert a_src["passed"] and a_ast.passed, f"Track-C decoder failed audit: {a_src} {a_ast}"
    dec_sha = hashlib.sha256(raw_bytes).hexdigest()
    print(
        f"=== Track-C Universal Decoder Audit PASS ===\n"
        f"  path={dec_path.name} | raw_bytes={len(raw_bytes)} B (<=4096) | "
        f"decoder_code_bits={a_src['decoder_code_bits']} b | sha256={dec_sha[:16]}...",
        flush=True,
    )

    records: list[dict[str, Any]] = []

    # =========================================================================
    # DOMAIN 1: VISION (MNIST & Fashion-MNIST, 5 seeds, Track-C universal decoder)
    # =========================================================================
    cnn_s = {"kind": "cnn2d", "in_ch": 1, "channels": [8, 16], "k": 3, "num_classes": 10, "pool_hw": 2}
    cnn_m = {"kind": "cnn2d", "in_ch": 1, "channels": [16, 32], "k": 3, "num_classes": 10, "pool_hw": 2}
    mlp_m = {"kind": "mlp", "dims": [784, 128, 64, 10], "act": "relu", "flatten": True}

    vision_specs = {
        "mnist": [
            ("TC_M2_Cauchy256_cnns_d512_3b", cnn_s, dict(subspace_dim=512, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4), 3, 8e-2, 0.22, 1800),
            ("TC_M2_Cauchy256_cnns_d1024_3b_750st", cnn_s, dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4), 3, 8e-2, 0.25, 750),
            ("TC_M2_Cauchy256_cnns_d1024_3b", cnn_s, dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4), 3, 8e-2, 0.25, 2200),
            ("TC_M2_Cauchy256_cnnm_d2048_3b", cnn_m, dict(subspace_dim=2048, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4), 3, 8e-2, 0.45, 2400),
            ("TC_M2_Cauchy256_mlp_d1024_3b", mlp_m, dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4), 3, 8e-2, 0.25, 2200),
        ],
        "fashion_mnist": [
            ("TC_M2_Cauchy256_cnns_d1024_3b", cnn_s, dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4), 3, 8e-2, 0.25, 2200),
            ("TC_M2_Cauchy256_cnnm_d2048_3b", cnn_m, dict(subspace_dim=2048, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4), 3, 8e-2, 0.45, 2400),
        ],
    }
    for ds_name, cfgs in vision_specs.items():
        vtask = load_vision_task(ds_name, device=device)
        probe_v = vtask.val_x[:16].detach().cpu()
        for ci, (name, arch, kw, bw, lr, ent, steps) in enumerate(cfgs):
            for seed in seeds:
                torch.manual_seed(70000 + ci * 100 + seed)
                t0 = time.perf_counter()
                model = M2WeilSubspaceNet(arch, device=device, **kw).to(device)
                train_vision_gen(model, vtask, steps=steps, batch_size=512, lr=lr, qat_bw=bw, ent_reg=ent)
                sync_device(device)
                dt = time.perf_counter() - t0
                ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=bw, trackc=True)
                metrics = vtask.evaluate(ref_cpu.to(device))
                rec = verify_and_account(name, ds_name, ref_cpu.cpu(), gb, dec_src, bd, probe_v, metrics, dt, device, seed=seed, verify_subprocess=True)
                records.append(rec)
                fn = rec["four_numbers"]
                print(f"[{ds_name:13s}|s={seed}] {name:34s} | coded={fn['genome_coded_bits']:5d} b | ID={metrics['id_acc']*100:5.2f}% OOD={metrics['ood_mean_acc']*100:5.2f}% | {dt:.1f}s | {rec['recon_ms']:.1f}ms", flush=True)

    # =========================================================================
    # DOMAIN 2: SEQUENCE TRANSFORMER (Associative Recall V=64, L=16->32->64)
    # =========================================================================
    stask = SequenceAlgoBenchmark("associative_recall", vocab_size=64, train_len=16, eval_lengths=(16, 32, 64), device=device)
    probe_s, _, _ = stask.sample_batch(8, seq_len=16, seed=0)
    probe_s = probe_s.detach().cpu()
    tf32 = {"kind": "transformer", "vocab": 64, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": True}
    tf64 = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}
    tf_cfgs = [
        ("TC_M2_Cauchy256_tf32_d2560_4b_QADMM", tf32, dict(subspace_dim=2560, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True, gain_bw=4), 4, 0.006),
        ("TC_M2_Cauchy256_tf32_d4096_3b_QADMM", tf32, dict(subspace_dim=4096, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True, gain_bw=4), 3, 0.015),
        ("TC_M2_Cauchy256_tf64_d4096_3b_QADMM", tf64, dict(subspace_dim=4096, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True, gain_bw=4), 3, 0.015),
    ]
    for ci, (name, arch, kw, bw, ent) in enumerate(tf_cfgs):
        for seed in seeds:
            torch.manual_seed(75000 + ci * 100 + seed)
            t0 = time.perf_counter()
            model = M2WeilSubspaceNet(arch, device=device, **kw).to(device)
            train_sequence_qadmm(model, stask, bw=bw, s1_steps=1300, s2a_steps=1200, s2b_steps=700, s3_steps=1000, batch_size=256, ent_reg=ent)
            sync_device(device)
            dt = time.perf_counter() - t0
            ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=bw, trackc=True)
            metrics = stask.evaluate(ref_cpu.to(device), batch_size=256)
            rec = verify_and_account(name, "seq_associative_recall", ref_cpu.cpu(), gb, dec_src, bd, probe_s, metrics, dt, device, seed=seed, verify_subprocess=True)
            records.append(rec)
            fn = rec["four_numbers"]
            print(f"[seq_assoc_rec|s={seed}] {name:34s} | coded={fn['genome_coded_bits']:5d} b | L16={metrics['id_tok_acc']*100:5.1f}% L32={metrics['ood_L32_tok_acc']*100:5.1f}% L64={metrics['ood_L64_tok_acc']*100:5.1f}% | {dt:.1f}s | {rec['recon_ms']:.1f}ms", flush=True)

    # =========================================================================
    # DOMAIN 3: CONTINUOUS CONTROL (Pendulum, Reacher2D, Acrobot)
    # =========================================================================
    ctrl_train_dev = torch.device("cpu")
    ctrl_specs = [
        ("pendulum", "ctrl_pendulum", [3, 32, 32, 1], "TC_M2_Cauchy64_ctrl_d128_4b_g4", dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True, gain_bw=4), 4, 5e-2, 0.0, 480, train_pendulum_shac),
        ("pendulum", "ctrl_pendulum", [3, 32, 32, 1], "TC_M2_Cauchy64_ctrl_d192_4b_g4", dict(subspace_dim=192, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True, gain_bw=4), 4, 5e-2, 0.0, 480, train_pendulum_shac),
        ("reacher2d", "ctrl_reacher2d", [8, 32, 32, 2], "TC_M2_Cauchy64_ctrl_d128_4b_g4", dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True, gain_bw=4), 4, 5e-2, 0.0, 340, train_reacher2d_shac),
        ("acrobot", "ctrl_acrobot", [6, 32, 32, 3], "TC_M2_Cauchy64_ctrl_d64_4b_g4", dict(subspace_dim=64, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True, gain_bw=4), 4, 5e-2, 0.0, 320, train_acrobot_shac),
    ]
    for ci, (env_name, task_name, dims, name, kw, bw, lr, ent, steps, trainer) in enumerate(ctrl_specs):
        env = BatchedControlEnv(env_name, device=device)
        arch = {"kind": "mlp", "dims": dims, "act": "tanh", "flatten": False}
        probe_c = torch.randn(16, env.obs_dim)
        for seed in seeds:
            torch.manual_seed(80000 + ci * 100 + seed)
            t0 = time.perf_counter()
            model = M2WeilSubspaceNet(arch, device=ctrl_train_dev, **kw).to(ctrl_train_dev)
            trainer(model, ctrl_train_dev, steps=steps, lr=lr, qat_bw=bw, ent_reg=ent)
            dt = time.perf_counter() - t0
            ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=bw, trackc=True)
            metrics = env.evaluate(ref_cpu.to(device), batch_size=512, seed=100)
            sync_device(device)
            rec = verify_and_account(name, task_name, ref_cpu.cpu(), gb, dec_src, bd, probe_c, metrics, dt, device, seed=seed, verify_subprocess=True)
            records.append(rec)
            fn = rec["four_numbers"]
            print(f"[{task_name:13s}|s={seed}] {name:34s} | coded={fn['genome_coded_bits']:5d} b | ID={metrics['id_return']:7.2f} OOD={metrics['ood_mean_return']:7.2f} | {dt:.1f}s | {rec['recon_ms']:.1f}ms", flush=True)

    # =========================================================================
    # DOMAIN 4: PHYSICS PDE OPERATORS (1D Burgers 32->64->128 & 2D RD 32->64)
    # =========================================================================
    pde1 = PDEOperatorBenchmark("burgers_1d", train_res=32, eval_resolutions=(32, 64, 128), n_train=2048, n_val=256, n_test=256, device=device)
    probe_p1 = pde1.val_x[:8].detach().cpu()
    spec1_8 = {"kind": "pde_spec1d", "channels": [1, 8, 8, 1], "n_poles": 4}
    pde1_cfgs = [
        ("TC_M2_Cauchy64_spec1d_d160_4b_g4", spec1_8, dict(subspace_dim=160, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True, gain_bw=4), 4, 2.5e-2, 0.0005, 2400),
        ("TC_M2_Cauchy64_spec1d_d192_5b_g4", spec1_8, dict(subspace_dim=192, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True, gain_bw=4), 5, 2.5e-2, 0.0005, 2600),
        ("TC_M2_Cauchy64_spec1d_d192_5b_g4_700st", spec1_8, dict(subspace_dim=192, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True, gain_bw=4), 5, 2.5e-2, 0.0005, 700),
    ]
    for ci, (name, arch, kw, bw, lr, ent, steps) in enumerate(pde1_cfgs):
        for seed in seeds:
            torch.manual_seed(85000 + ci * 100 + seed)
            t0 = time.perf_counter()
            model = M2WeilSubspaceNet(arch, device=device, **kw).to(device)
            train_pde(model, pde1, steps=steps, lr=lr, qat_bw=bw, ent_reg=ent)
            sync_device(device)
            dt = time.perf_counter() - t0
            ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=bw, trackc=True)
            metrics = pde1.evaluate(ref_cpu.to(device))
            rec = verify_and_account(name, "pde_burgers_1d", ref_cpu.cpu(), gb, dec_src, bd, probe_p1, metrics, dt, device, seed=seed, verify_subprocess=True)
            records.append(rec)
            fn = rec["four_numbers"]
            print(f"[pde_burgers1d|s={seed}] {name:38s} | coded={fn['genome_coded_bits']:5d} b | r32={metrics['id_rel_l2']:.4f} r64={metrics['ood_res64_rel_l2']:.4f} r128={metrics['ood_res128_rel_l2']:.4f} hf={metrics['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s | {rec['recon_ms']:.1f}ms", flush=True)

    pde2 = PDEOperatorBenchmark("rd_2d", train_res=32, eval_resolutions=(32, 64), n_train=512, n_val=64, n_test=64, device=device)
    probe_p2 = pde2.val_x[:4].detach().cpu()
    spec2_6 = {"kind": "pde_spec2d", "channels": [1, 6, 6, 1], "n_poles": 3}
    for seed in seeds:
        torch.manual_seed(88000 + seed)
        t0 = time.perf_counter()
        model = M2WeilSubspaceNet(spec2_6, device=device, subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True, gain_bw=4).to(device)
        train_pde(model, pde2, steps=1800, lr=2.5e-2, qat_bw=5, ent_reg=0.0005, batch_size=32)
        sync_device(device)
        dt = time.perf_counter() - t0
        ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=5, trackc=True)
        metrics = pde2.evaluate(ref_cpu.to(device))
        rec = verify_and_account("TC_M2_Cauchy64_spec2d_d128_5b_g4", "pde_rd_2d", ref_cpu.cpu(), gb, dec_src, bd, probe_p2, metrics, dt, device, seed=seed, verify_subprocess=True)
        records.append(rec)
        fn = rec["four_numbers"]
        print(f"[pde_rd_2d    |s={seed}] {'TC_M2_Cauchy64_spec2d_d128_5b_g4':38s} | coded={fn['genome_coded_bits']:5d} b | r32={metrics['id_rel_l2']:.4f} r64={metrics['ood_res64_rel_l2']:.4f} hf={metrics['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s | {rec['recon_ms']:.1f}ms", flush=True)

    # Aggregate 5-seed statistics (ddof=1 + 95% Student-t CI)
    grp = defaultdict(list)
    for r in records:
        grp[(r["task"], r["method"])].append(r)
    aggregated = []
    for (task, method), rows in sorted(grp.items()):
        mks = sorted(rows[0]["metrics"].keys())
        aggregated.append({
            "task": task,
            "method": method,
            "n_seeds": len(rows),
            "all_subprocess_verified": all(bool(r["accounting"].get("cross_process_deterministic")) and bool(r["accounting"].get("passed")) for r in rows),
            "max_weight_err": max(float(r["accounting"]["max_weight_abs_err"]) for r in rows),
            "max_forward_err": max(float(r["accounting"]["max_forward_abs_err"]) for r in rows),
            "bits": {k: _stats_5([float(r["four_numbers"][k]) for r in rows]) for k in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits")},
            "metrics": {mk: _stats_5([float(r["metrics"][mk]) for r in rows]) for mk in mks},
            "recon_ms": _stats_5([float(r["recon_ms"]) for r in rows]),
            "mean_wall_sec": round(float(np.mean([r["wall_sec"] for r in rows])), 2),
        })

    comparisons = _compare_vs_baselines(records, CAMPAIGN_DIR / "harness" / "baseline_5seed_and_fno.json")
    all_ok = all(
        bool(r["accounting"].get("passed"))
        and bool(r["accounting"].get("cross_process_deterministic"))
        and float(r["accounting"].get("max_forward_abs_err", 1.0)) <= 1e-6
        and float(r["accounting"].get("max_weight_abs_err", 1.0)) <= 1e-6
        for r in records
    )
    return {
        "suite": "track_c_and_track_a_5seed_winners",
        "universal_decoder": {
            "path": "experiments/spectral/decoder_trackc.py",
            "raw_bytes": len(raw_bytes),
            "le_4096_bytes": len(raw_bytes) <= 4096,
            "decoder_code_bits": int(a_src["decoder_code_bits"]),
            "sha256": dec_sha,
            "audit_source_passed": bool(a_src["passed"]),
            "audit_ast_passed": bool(a_ast.passed),
            "uses_prng_basis": False,
        },
        "seeds": list(seeds),
        "n_records": len(records),
        "all_clean_room_subprocess_verified": all_ok,
        "aggregated": aggregated,
        "comparisons_vs_5seed_baselines": comparisons,
        "records": records,
    }


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=str, default="0,1,2,3,4")
    ap.add_argument("--json-out", type=str, default=str(SPECTRAL_DIR / "results" / "winners_5seed.json"))
    args = ap.parse_args()
    dev = get_device("auto")
    seeds = tuple(int(s) for s in args.seeds.split(",") if s.strip())
    t0 = time.perf_counter()
    res = run_all_5seed(seeds, dev)
    res["device"] = str(dev)
    res["total_wall_sec"] = round(time.perf_counter() - t0, 2)
    res["peak_memory_mb"] = peak_mem_mb(dev)
    p = Path(args.json_out)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(json.dumps(res, indent=2) + "\n")
    print(f"\nSaved {res['n_records']} verified 5-seed Track-C winners (all_verified={res['all_clean_room_subprocess_verified']}) to {p} ({res['total_wall_sec']}s, peak {res['peak_memory_mb']:.1f} MB)", flush=True)


if __name__ == "__main__":
    main()
