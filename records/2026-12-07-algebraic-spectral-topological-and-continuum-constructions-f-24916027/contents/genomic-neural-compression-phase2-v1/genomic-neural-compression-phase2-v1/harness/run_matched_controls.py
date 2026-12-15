#!/usr/bin/env python3
"""Gate G4 Matched-Compute & Matched-Architecture 5-Seed Baseline Control Suite.

Addresses skeptic-auditor parity flags (#51) and coordinator directive (#53) by
evaluating published baselines (B1, B2_FNO, B5) at the EXACT architecture width
and training step counts used by Phase 3 discovery runners (`exp-spectral` and
`exp-morpho`), across 5 pre-registered seeds [0, 1, 2, 3, 4]:

  1. Algorithmic (`seq_associative_recall`, V=64, L=16->32->64, bs=256):
     - `B1_tf32` (`d_model=32, n_heads=4, n_layers=2, d_ff=64`, matching spectral):
       `p0`, `p50`, `p75` x {3-bit, 4-bit} at BOTH 2,600 AND 4,200 total steps.
     - `B1_tf64` (`d_model=64, n_heads=4, n_layers=2, d_ff=128`, matching morpho H4):
       `p75_3bit` and `p50_4bit` at 2,600 total steps (exceeding H4's 2,500 steps).
  2. PDE (`pde_burgers_1d`, 32->64->128 + high-freq OOD, bs=256):
     - `B2_FNO` at 2,600 steps: (w=4,m=4,L=2,4b), (w=4,m=6,L=2,3b),
       (w=8,m=6,L=2,4b), (w=8,m=8,L=2,6b).
  3. Vision (`mnist` and `fashion_mnist`, bs=512):
     - `B1_cnn2d_s_p50_3bit`, `B1_cnn2d_s_p50_4bit` (2,000 dense + 400 FT = 2,400),
       `B1_cnn2d_m_p0_4bit` (2,400 steps), `B5_sublora_d768_4bit` (`mlp_m`, 2,400),
       and `B5_sublora_cnns_d768_4bit` (`cnn_s`, 2,400; PRNG-disclosed).
  4. Control (`ctrl_pendulum`, EMA-SHAC, eval seed=100, batch_size=512):
     - `B1_mlp_tiny8_4bit` (480 steps) and `B1_mlp16_p50_4bit` (200 dense + 280 FT = 480),
       matching spectral's 480-step SHAC budget.

All earlier JSONs (`harness/baseline_pareto_full.json` and
`harness/baseline_5seed_and_fno.json`) are kept strictly immutable.
Every single record passes clean-room `verify_subprocess=True`,
`cross_process_deterministic=True`, `max_forward_abs_err <= 1e-6`, and reports
unbiased sample std (`ddof=1`) + two-sided 95% Student-t CI (`t_{4,0.975}`).
"""
from __future__ import annotations

import copy
import json
import math
import os
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

CAMPAIGN_DIR = Path(__file__).resolve().parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from harness.baselines import (
    SubLoRAModel,
    build_target_model,
    compress_dense_model,
)
from harness.run_5seed_and_fno import QATFNO1D
from harness.run_baselines import (
    _compute_magnitude_masks,
    _package_and_verify,
    _peak_mem_mb,
    _prune_and_finetune,
    _train_control_pendulum_shac,
    _train_loop_generic,
)
from harness.tasks import (
    BatchedControlEnv,
    PDEOperatorBenchmark,
    SequenceAlgoBenchmark,
    get_device,
    load_vision_task,
    sync_device,
)

HARNESS_DIR = Path(__file__).resolve().parent
T_CRIT_DF4 = 2.7764451051977987  # exact two-sided 95% Student-t critical value for df=4 (n=5)
SEEDS: tuple[int, ...] = (0, 1, 2, 3, 4)


def _attach_meta(
    rec: dict[str, Any],
    *,
    train_steps_total: int,
    dense_steps: int,
    ft_steps: int,
    batch_size: int,
    matched_against: str,
    arch_tag: str,
) -> dict[str, Any]:
    rec["control_meta"] = {
        "train_steps_total": int(train_steps_total),
        "dense_steps": int(dense_steps),
        "ft_steps": int(ft_steps),
        "batch_size": int(batch_size),
        "matched_against": matched_against,
        "arch_tag": arch_tag,
    }
    return rec


# ===========================================================================
# 1. Domain 2: Algorithmic (`seq_associative_recall`, V=64, L=16->32->64)
# ===========================================================================

def run_algorithmic_controls(device: torch.device, seeds: tuple[int, ...] = SEEDS) -> list[dict[str, Any]]:
    print("\n=== [Matched Controls] Domain 2: Associative Recall (V=64, L=16->32->64) ===", flush=True)
    seq_task = SequenceAlgoBenchmark(
        "associative_recall",
        vocab_size=64,
        train_len=16,
        eval_lengths=(16, 32, 64),
        device=device,
    )
    probe_s, _, _ = seq_task.sample_batch(8, seq_len=16, seed=0)
    bs = 256

    def seq_loss(m: nn.Module) -> torch.Tensor:
        inp, tgt, mask = seq_task.sample_batch(bs)
        return F.cross_entropy(m(inp)[mask], tgt[mask])

    tf32 = {"kind": "transformer", "vocab": 64, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": True}
    tf64 = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}

    records: list[dict[str, Any]] = []

    for seed in seeds:
        # --- B1_tf32 at 2,600 steps AND 4,200 steps ---
        for total_steps, dense_pruned, ft_steps, seed_base, match_lbl in [
            (2600, 2200, 400, 31000, "spectral_tf32_2600"),
            (4200, 3600, 600, 32000, "spectral_tf32_4200"),
        ]:
            # p0 trained for exact total_steps
            t0 = time.perf_counter()
            torch.manual_seed(seed_base + seed)
            m_p0 = build_target_model(tf32).to(device)
            _train_loop_generic(m_p0, seq_loss, steps=total_steps, lr=4e-3, weight_decay=1e-2, device=device)
            sync_device(device)
            dt_p0 = time.perf_counter() - t0
            for bw in (3, 4):
                tag = f"B1_tf32_p0_{bw}bit_s{total_steps}"
                r, gb, dec, bd = compress_dense_model(m_p0, tf32, sparsity=0.0, bit_width=bw)
                r = r.to(device)
                ev = seq_task.evaluate(r, batch_size=256)
                rec = _package_and_verify(
                    tag, "B1", "seq_associative_recall", seed, r, gb, dec, bd,
                    probe_s, ev, dt_p0, device, verify_subprocess=True,
                )
                _attach_meta(
                    rec, train_steps_total=total_steps, dense_steps=total_steps, ft_steps=0,
                    batch_size=bs, matched_against=match_lbl, arch_tag="tf32",
                )
                records.append(rec)
                print(
                    f"  [seq_ar s={seed}] {tag:28s} | cod={rec['accounting']['genome_coded_bits']:6d}b | "
                    f"L16={ev['id_tok_acc']*100:5.1f}% L32={ev['ood_L32_tok_acc']*100:5.1f}% L64={ev['ood_L64_tok_acc']*100:5.1f}% | {dt_p0:.1f}s",
                    flush=True,
                )

            # p50 & p75: dense_pruned + ft_steps == total_steps
            t0 = time.perf_counter()
            torch.manual_seed(seed_base + 100 + seed)
            m_base = build_target_model(tf32).to(device)
            _train_loop_generic(m_base, seq_loss, steps=dense_pruned, lr=4e-3, weight_decay=1e-2, device=device)
            sync_device(device)
            dt_base = time.perf_counter() - t0
            for sp, sp_tag in [(0.50, "p50"), (0.75, "p75")]:
                t_ft = time.perf_counter()
                torch.manual_seed(seed_base + 200 + int(sp * 100) + seed)
                m_ft = _prune_and_finetune(
                    m_base, seq_loss, sparsity=sp, ft_steps=ft_steps, lr=2e-3, weight_decay=1e-2, device=device
                )
                sync_device(device)
                dt_ft = time.perf_counter() - t_ft
                for bw in (3, 4):
                    tag = f"B1_tf32_{sp_tag}_{bw}bit_s{total_steps}"
                    r, gb, dec, bd = compress_dense_model(m_ft, tf32, sparsity=sp, bit_width=bw)
                    r = r.to(device)
                    ev = seq_task.evaluate(r, batch_size=256)
                    rec = _package_and_verify(
                        tag, "B1", "seq_associative_recall", seed, r, gb, dec, bd,
                        probe_s, ev, dt_base + dt_ft, device, verify_subprocess=True,
                    )
                    _attach_meta(
                        rec, train_steps_total=total_steps, dense_steps=dense_pruned, ft_steps=ft_steps,
                        batch_size=bs, matched_against=match_lbl, arch_tag="tf32",
                    )
                    records.append(rec)
                    print(
                        f"  [seq_ar s={seed}] {tag:28s} | cod={rec['accounting']['genome_coded_bits']:6d}b | "
                        f"L16={ev['id_tok_acc']*100:5.1f}% L32={ev['ood_L32_tok_acc']*100:5.1f}% L64={ev['ood_L64_tok_acc']*100:5.1f}% | {dt_base+dt_ft:.1f}s",
                        flush=True,
                    )

        # --- B1_tf64 at 2,600 total steps (2,200 dense + 400 FT; matches/exceeds morpho H4's 2,500 steps) ---
        t0 = time.perf_counter()
        torch.manual_seed(33000 + seed)
        m64 = build_target_model(tf64).to(device)
        _train_loop_generic(m64, seq_loss, steps=2200, lr=4e-3, weight_decay=1e-2, device=device)
        sync_device(device)
        dt64 = time.perf_counter() - t0
        for tag, sp, bw in [
            ("B1_tf64_p75_3bit_s2600", 0.75, 3),
            ("B1_tf64_p50_4bit_s2600", 0.50, 4),
        ]:
            t_ft = time.perf_counter()
            torch.manual_seed(33100 + int(sp * 100) + seed)
            m_ft = _prune_and_finetune(
                m64, seq_loss, sparsity=sp, ft_steps=400, lr=2e-3, weight_decay=1e-2, device=device
            )
            sync_device(device)
            dt_ft = time.perf_counter() - t_ft
            r, gb, dec, bd = compress_dense_model(m_ft, tf64, sparsity=sp, bit_width=bw)
            r = r.to(device)
            ev = seq_task.evaluate(r, batch_size=256)
            rec = _package_and_verify(
                tag, "B1", "seq_associative_recall", seed, r, gb, dec, bd,
                probe_s, ev, dt64 + dt_ft, device, verify_subprocess=True,
            )
            _attach_meta(
                rec, train_steps_total=2600, dense_steps=2200, ft_steps=400,
                batch_size=bs, matched_against="morpho_H4_tf64_2500", arch_tag="tf64",
            )
            records.append(rec)
            print(
                f"  [seq_ar s={seed}] {tag:28s} | cod={rec['accounting']['genome_coded_bits']:6d}b | "
                f"L16={ev['id_tok_acc']*100:5.1f}% L32={ev['ood_L32_tok_acc']*100:5.1f}% L64={ev['ood_L64_tok_acc']*100:5.1f}% | {dt64+dt_ft:.1f}s",
                flush=True,
            )

    return records


# ===========================================================================
# 2. Domain 4: PDE (`pde_burgers_1d`, 32->64->128 + high-freq, B2_FNO 2,600 steps)
# ===========================================================================

def run_pde_fno_controls(device: torch.device, seeds: tuple[int, ...] = SEEDS) -> list[dict[str, Any]]:
    print("\n=== [Matched Controls] Domain 4: 1D Burgers B2_FNO at 2,600 steps (bs=256) ===", flush=True)
    pde = PDEOperatorBenchmark(
        "burgers_1d",
        train_res=32,
        eval_resolutions=(32, 64, 128),
        n_train=2048,
        n_val=128,
        n_test=256,
        device=device,
    )
    probe = pde.val_x[:8]
    bs = 256
    steps = 2600

    def pde_loss(m: nn.Module) -> torch.Tensor:
        idx = torch.randint(0, pde.train_x.shape[0], (bs,), device=device)
        return F.mse_loss(m(pde.train_x[idx]), pde.train_y[idx])

    configs = [
        (4, 4, 2, 4),
        (4, 6, 2, 3),
        (8, 6, 2, 4),
        (8, 8, 2, 6),
    ]
    records: list[dict[str, Any]] = []
    for seed in seeds:
        for idx, (w, modes, nl, bw) in enumerate(configs):
            t0 = time.perf_counter()
            torch.manual_seed(34000 + seed * 30 + idx)
            m = QATFNO1D(width=w, modes=modes, n_layers=nl).to(device)
            _train_loop_generic(m, pde_loss, steps=steps, lr=8e-3, weight_decay=1e-4, device=device, qat_bits=bw)
            sync_device(device)
            dt = time.perf_counter() - t0
            ref, gb, dec, bd = m.export_compressed(bit_width=bw)
            ref = ref.to(device)
            ev = pde.evaluate(ref)
            tag = f"B2_fno1d_w{w}_m{modes}_L{nl}_{bw}bit_s{steps}"
            rec = _package_and_verify(
                tag, "B2_FNO", "pde_burgers_1d", seed, ref, gb, dec, bd,
                probe, ev, dt, device, verify_subprocess=True,
            )
            _attach_meta(
                rec, train_steps_total=steps, dense_steps=steps, ft_steps=0,
                batch_size=bs, matched_against="spectral_morpho_pde_2600", arch_tag=f"fno1d_w{w}_m{modes}_L{nl}",
            )
            records.append(rec)
            print(
                f"  [burgers s={seed}] {tag:30s} | cod={rec['accounting']['genome_coded_bits']:5d}b | "
                f"r32={ev['id_rel_l2']:.4f} r64={ev['ood_res64_rel_l2']:.4f} r128={ev['ood_res128_rel_l2']:.4f} hf={ev['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s",
                flush=True,
            )
    return records


# ===========================================================================
# 3. Domain 1: Vision (MNIST & Fashion-MNIST at 2,400 steps, bs=512)
# ===========================================================================

def run_vision_controls(device: torch.device, seeds: tuple[int, ...] = SEEDS) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []
    bs = 512

    for ds_idx, dataset in enumerate(("mnist", "fashion_mnist")):
        print(f"\n=== [Matched Controls] Domain 1 Vision: {dataset} at 2,400 steps (bs=512) ===", flush=True)
        task = load_vision_task(dataset, device=device)
        probe = task.val_x[:16]

        def vis_loss(m: nn.Module) -> torch.Tensor:
            xb, yb = task.sample_batch(bs, split="train")
            return F.cross_entropy(m(xb), yb)

        mlp_m = {"kind": "mlp", "dims": [task.flat_dim, 128, 64, task.num_classes], "act": "relu", "flatten": True}
        cnn_s = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [8, 16], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}
        cnn_m = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [16, 32], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}

        for seed in seeds:
            # B1_cnn2d_s_p50_{3,4}bit_s2400 (2,000 dense + 400 masked-FT = 2,400 total)
            t0 = time.perf_counter()
            torch.manual_seed(35000 + ds_idx * 500 + seed)
            mcs = build_target_model(cnn_s).to(device)
            _train_loop_generic(mcs, vis_loss, steps=2000, lr=4e-3, weight_decay=1e-3, device=device)
            mcs_ft = _prune_and_finetune(mcs, vis_loss, sparsity=0.50, ft_steps=400, lr=1.5e-3, weight_decay=1e-3, device=device)
            sync_device(device)
            dt_cs = time.perf_counter() - t0
            for bw in (3, 4):
                tag = f"B1_cnn2d_s_p50_{bw}bit_s2400"
                refs, gbs, decs, bds = compress_dense_model(mcs_ft, cnn_s, sparsity=0.50, bit_width=bw)
                refs = refs.to(device)
                ev = task.evaluate(refs)
                rec = _package_and_verify(
                    tag, "B1", dataset, seed, refs, gbs, decs, bds,
                    probe, ev, dt_cs, device, verify_subprocess=True,
                )
                _attach_meta(
                    rec, train_steps_total=2400, dense_steps=2000, ft_steps=400,
                    batch_size=bs, matched_against="spectral_vision_2400", arch_tag="cnn_s",
                )
                records.append(rec)
                print(
                    f"  [{dataset:13s} s={seed}] {tag:30s} | cod={rec['accounting']['genome_coded_bits']:5d}b | "
                    f"ID={ev['id_acc']*100:5.2f}% OOD={ev['ood_mean_acc']*100:5.2f}% | {dt_cs:.1f}s",
                    flush=True,
                )

            # B1_cnn2d_m_p0_4bit_s2400 (2,400 dense steps)
            t0 = time.perf_counter()
            torch.manual_seed(35100 + ds_idx * 500 + seed)
            mcm = build_target_model(cnn_m).to(device)
            _train_loop_generic(mcm, vis_loss, steps=2400, lr=4e-3, weight_decay=1e-3, device=device)
            sync_device(device)
            dt_cm = time.perf_counter() - t0
            refm, gbm, decm, bdm = compress_dense_model(mcm, cnn_m, sparsity=0.0, bit_width=4)
            refm = refm.to(device)
            ev = task.evaluate(refm)
            tag_cm = "B1_cnn2d_m_p0_4bit_s2400"
            rec = _package_and_verify(
                tag_cm, "B1", dataset, seed, refm, gbm, decm, bdm,
                probe, ev, dt_cm, device, verify_subprocess=True,
            )
            _attach_meta(
                rec, train_steps_total=2400, dense_steps=2400, ft_steps=0,
                batch_size=bs, matched_against="spectral_vision_2400", arch_tag="cnn_m",
            )
            records.append(rec)
            print(
                f"  [{dataset:13s} s={seed}] {tag_cm:30s} | cod={rec['accounting']['genome_coded_bits']:5d}b | "
                f"ID={ev['id_acc']*100:5.2f}% OOD={ev['ood_mean_acc']*100:5.2f}% | {dt_cm:.1f}s",
                flush=True,
            )

            # B5_sublora_d768_4bit_s2400 (mlp_m, exact match to baseline B5_sublora_d768_4bit)
            t0 = time.perf_counter()
            torch.manual_seed(35200 + ds_idx * 500 + seed)
            m5 = SubLoRAModel(mlp_m, subspace_dim=768, prng_seed=20261206 + seed, device=device).to(device)
            _train_loop_generic(m5, vis_loss, steps=2400, lr=8e-2, weight_decay=0.0, device=device)
            sync_device(device)
            dt_s5 = time.perf_counter() - t0
            ref5, gb5, dec5, bd5 = m5.export_compressed(bit_width=4)
            ref5 = ref5.to(device)
            ev = task.evaluate(ref5)
            tag_s5 = "B5_sublora_d768_4bit_s2400"
            rec = _package_and_verify(
                tag_s5, "B5", dataset, seed, ref5, gb5, dec5, bd5, probe,
                ev, dt_s5, device,
                uses_prng_basis=True, prng_seed_bits=bd5["prng_seed_bits"], prng_basis_elements=bd5["prng_basis_elements"],
                verify_subprocess=True,
            )
            _attach_meta(
                rec, train_steps_total=2400, dense_steps=2400, ft_steps=0,
                batch_size=bs, matched_against="spectral_vision_2400", arch_tag="mlp_m",
            )
            records.append(rec)
            print(
                f"  [{dataset:13s} s={seed}] {tag_s5:30s} | cod={rec['accounting']['genome_coded_bits']:5d}b | "
                f"ID={ev['id_acc']*100:5.2f}% OOD={ev['ood_mean_acc']*100:5.2f}% | {dt_s5:.1f}s",
                flush=True,
            )

            # B5_sublora_cnns_d768_4bit_s2400 (cnn_s matched-arch PRNG SubLoRA control)
            t0 = time.perf_counter()
            torch.manual_seed(35300 + ds_idx * 500 + seed)
            m5c = SubLoRAModel(cnn_s, subspace_dim=768, prng_seed=20261306 + seed, device=device).to(device)
            _train_loop_generic(m5c, vis_loss, steps=2400, lr=8e-2, weight_decay=0.0, device=device)
            sync_device(device)
            dt_s5c = time.perf_counter() - t0
            ref5c, gb5c, dec5c, bd5c = m5c.export_compressed(bit_width=4)
            ref5c = ref5c.to(device)
            ev = task.evaluate(ref5c)
            tag_s5c = "B5_sublora_cnns_d768_4bit_s2400"
            rec = _package_and_verify(
                tag_s5c, "B5", dataset, seed, ref5c, gb5c, dec5c, bd5c, probe,
                ev, dt_s5c, device,
                uses_prng_basis=True, prng_seed_bits=bd5c["prng_seed_bits"], prng_basis_elements=bd5c["prng_basis_elements"],
                verify_subprocess=True,
            )
            _attach_meta(
                rec, train_steps_total=2400, dense_steps=2400, ft_steps=0,
                batch_size=bs, matched_against="spectral_vision_2400_cnns", arch_tag="cnn_s",
            )
            records.append(rec)
            print(
                f"  [{dataset:13s} s={seed}] {tag_s5c:30s} | cod={rec['accounting']['genome_coded_bits']:5d}b | "
                f"ID={ev['id_acc']*100:5.2f}% OOD={ev['ood_mean_acc']*100:5.2f}% | {dt_s5c:.1f}s",
                flush=True,
            )

    return records


# ===========================================================================
# 4. Domain 3: Control (`ctrl_pendulum`, EMA-SHAC at 480 steps, eval seed=100)
# ===========================================================================

def run_control_pendulum_controls(device: torch.device, seeds: tuple[int, ...] = SEEDS) -> list[dict[str, Any]]:
    print("\n=== [Matched Controls] Domain 3: Pendulum-Swingup at 480 SHAC steps (eval seed=100) ===", flush=True)
    env = BatchedControlEnv("pendulum", device=device)
    probe_c = torch.randn(16, env.obs_dim, device=device)
    tiny8 = {"kind": "mlp", "dims": [env.obs_dim, 8, 8, env.act_dim], "act": "tanh", "flatten": False}
    mlp16 = {"kind": "mlp", "dims": [env.obs_dim, 16, 16, env.act_dim], "act": "tanh", "flatten": False}
    records: list[dict[str, Any]] = []

    for seed in seeds:
        # B1_mlp_tiny8_4bit_s480 (480 SHAC steps; seed-pinned init + training)
        torch.manual_seed(36000 + seed)
        mt = build_target_model(tiny8)
        dtt = _train_control_pendulum_shac(mt, steps=480, lr_pi=1.5e-2, seed=36000 + seed)
        rt, gbt, dect, bdt = compress_dense_model(mt, tiny8, sparsity=0.0, bit_width=4, per_channel=False)
        rt = rt.to(device)
        ev_t = env.evaluate(rt, batch_size=512, seed=100)
        tag_t = "B1_mlp_tiny8_4bit_s480"
        rec_t = _package_and_verify(
            tag_t, "B1", "ctrl_pendulum", seed, rt, gbt, dect, bdt,
            probe_c, ev_t, dtt, device, verify_subprocess=True,
        )
        _attach_meta(
            rec_t, train_steps_total=480, dense_steps=480, ft_steps=0,
            batch_size=512, matched_against="spectral_ctrl_480", arch_tag="mlp_tiny8",
        )
        records.append(rec_t)
        print(
            f"  [pendulum s={seed}] {tag_t:28s} | cod={rec_t['accounting']['genome_coded_bits']:5d}b | "
            f"ID={ev_t['id_return']:7.2f} OOD={ev_t['ood_mean_return']:7.2f} | {dtt:.1f}s",
            flush=True,
        )

        # B1_mlp16_p50_4bit_s480 (200 dense + 280 masked-FT = 480 total SHAC steps;
        # 280 FT steps ensures the SHAC critic recovers swingup after 50% pruning)
        torch.manual_seed(36100 + seed)
        m16 = build_target_model(mlp16)
        dt1 = _train_control_pendulum_shac(m16, steps=200, lr_pi=1.2e-2, seed=36100 + seed)
        m16_ft = copy.deepcopy(m16)
        masks = _compute_magnitude_masks(m16_ft, 0.50)
        dt2 = _train_control_pendulum_shac(m16_ft, steps=280, lr_pi=1.2e-2, seed=36200 + seed, masks=masks)
        r16, gb16, dec16, bd16 = compress_dense_model(m16_ft, mlp16, sparsity=0.50, bit_width=4, per_channel=False)
        r16 = r16.to(device)
        ev_16 = env.evaluate(r16, batch_size=512, seed=100)
        tag_16 = "B1_mlp16_p50_4bit_s480"
        rec_16 = _package_and_verify(
            tag_16, "B1", "ctrl_pendulum", seed, r16, gb16, dec16, bd16,
            probe_c, ev_16, dt1 + dt2, device, verify_subprocess=True,
        )
        _attach_meta(
            rec_16, train_steps_total=480, dense_steps=200, ft_steps=280,
            batch_size=512, matched_against="spectral_ctrl_480", arch_tag="mlp_16",
        )
        records.append(rec_16)
        print(
            f"  [pendulum s={seed}] {tag_16:28s} | cod={rec_16['accounting']['genome_coded_bits']:5d}b | "
            f"ID={ev_16['id_return']:7.2f} OOD={ev_16['ood_mean_return']:7.2f} | {dt1+dt2:.1f}s",
            flush=True,
        )

    return records


# ===========================================================================
# Aggregation (`ddof=1`, exact two-sided 95% Student-t CI)
# ===========================================================================

def aggregate_5seed(records: list[dict[str, Any]]) -> list[dict[str, Any]]:
    grouped: dict[tuple[str, str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        grouped[(r["task"], r["family"], r["method"])].append(r)

    out: list[dict[str, Any]] = []
    for (task, family, method), rows in sorted(grouped.items()):
        rows = sorted(rows, key=lambda x: x["seed"])
        seeds = [r["seed"] for r in rows]
        n = len(rows)

        def _stats(vals: list[float]) -> dict[str, float]:
            arr = np.asarray(vals, dtype=np.float64)
            sd1 = float(np.std(arr, ddof=1)) if n > 1 else 0.0
            sd0 = float(np.std(arr, ddof=0))
            ci95 = (T_CRIT_DF4 * sd1 / math.sqrt(n)) if n == 5 else (1.96 * sd1 / math.sqrt(max(1, n)))
            return {
                "mean": round(float(np.mean(arr)), 5),
                "std_ddof1": round(sd1, 5),
                "std_ddof0": round(sd0, 5),
                "ci95_half": round(ci95, 5),
                "min": round(float(np.min(arr)), 5),
                "max": round(float(np.max(arr)), 5),
            }

        mkeys = sorted(rows[0]["metrics"].keys())
        out.append({
            "task": task,
            "family": family,
            "method": method,
            "control_meta": rows[0]["control_meta"],
            "n_seeds": n,
            "seeds": seeds,
            "all_passed": all(r["accounting"]["passed"] for r in rows),
            "all_cross_process_deterministic": all(r["accounting"]["cross_process_deterministic"] is True for r in rows),
            "uses_prng_basis": bool(rows[0]["accounting"]["uses_prng_basis"]),
            "reference_param_count": int(rows[0]["accounting"]["reference_param_count"]),
            "max_fwd_err": max(float(r["accounting"]["max_forward_abs_err"]) for r in rows),
            "bits": {
                k: _stats([float(r["accounting"][k]) for r in rows])
                for k in ("genome_raw_bits", "genome_coded_bits", "decoder_code_bits", "total_executable_bits")
            },
            "metrics": {mk: _stats([float(r["metrics"][mk]) for r in rows]) for mk in mkeys},
            "mean_wall_sec": round(float(np.mean([r["wall_sec"] for r in rows])), 3),
        })
    return out


def main() -> None:
    device = get_device("auto")
    t0 = time.perf_counter()

    records: list[dict[str, Any]] = []
    # Run fastest domains first (Control -> PDE -> Vision -> Algorithmic)
    records.extend(run_control_pendulum_controls(device, SEEDS))
    records.extend(run_pde_fno_controls(device, SEEDS))
    records.extend(run_vision_controls(device, SEEDS))
    records.extend(run_algorithmic_controls(device, SEEDS))

    sync_device(device)
    wall_sec = time.perf_counter() - t0

    agg = aggregate_5seed(records)

    for row in agg:
        assert row["seeds"] == [0, 1, 2, 3, 4], f"Seed mismatch: {row['task']} {row['method']} -> {row['seeds']}"
        assert row["all_passed"] and row["all_cross_process_deterministic"], f"Audit failed: {row}"
        assert row["max_fwd_err"] <= 1e-6, f"Forward parity error too large: {row['max_fwd_err']}"

    payload = {
        "status": "PASS",
        "suite": "gate_g4_matched_compute_and_arch_controls",
        "device": str(device),
        "seeds": [0, 1, 2, 3, 4],
        "immutable_earlier_baselines": [
            "harness/baseline_pareto_full.json",
            "harness/baseline_5seed_and_fno.json",
        ],
        "n_configs": len(agg),
        "n_total_records": len(records),
        "all_clean_room_passed": all(r["accounting"]["passed"] for r in records),
        "all_cross_process_deterministic": all(r["accounting"]["cross_process_deterministic"] is True for r in records),
        "max_forward_abs_err_global": max(float(r["accounting"]["max_forward_abs_err"]) for r in records),
        "wall_sec": round(wall_sec, 3),
        "peak_memory_mb": _peak_mem_mb(device),
        "aggregated": agg,
        "all_5seed_records": records,
    }

    out_path = HARNESS_DIR / "baseline_matched_controls.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print("\n=== SUMMARY ===", flush=True)
    print(json.dumps({
        k: v for k, v in payload.items()
        if k not in ("aggregated", "all_5seed_records")
    }, indent=2), flush=True)


if __name__ == "__main__":
    main()
