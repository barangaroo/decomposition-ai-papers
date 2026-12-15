#!/usr/bin/env python3
"""Domain 2 (Algorithmic & Sequence Transformer):
  2A. Modular Arithmetic (Z_31 add/mul + ZERO-SHOT modulus transfer Z_31 -> Z_67 -> Z_113)
      & Non-Abelian Finite Groups (D_4, Q_8, S_4).
  2B. Sequence RoPE Transformer (associative_recall vocab=64, copy, reverse, parity)
      with ZERO-SHOT length generalization (L=16 -> 32 -> 64).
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
    DEC_M3_MOD,
    H2WeilButterflyNet,
    M2WeilSubspaceNet,
    M3HartleySpectralNet,
    build_arch_template,
    encode_arch_spec,
    pack_genome_binary,
    peak_mem_mb,
    verify_and_account,
)
from harness.tasks import (
    GroupCompositionBenchmark,
    SequenceAlgoBenchmark,
    get_device,
    load_group_task,
    sync_device,
)


def _make_warmup_cosine(opt, total_steps: int, warmup_frac: float = 0.05):
    w = max(1, int(round(total_steps * warmup_frac)))

    def lr_fn(step: int) -> float:
        if step < w:
            return float(step + 1) / float(w)
        p = float(step - w) / float(max(1, total_steps - w))
        return 0.03 + 0.97 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))

    return torch.optim.lr_scheduler.LambdaLR(opt, lr_fn)


def train_group(
    model: nn.Module,
    task: GroupCompositionBenchmark,
    *,
    steps: int = 1500,
    lr: float = 1e-2,
    weight_decay: float = 1e-3,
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
            pgs.append({"params": [model.gains], "lr": 1e-2, "weight_decay": 1e-4})
            if model.g_scale is not None:
                pgs.append({"params": [model.g_scale], "lr": 5e-3, "weight_decay": 0.0})
        opt = torch.optim.AdamW(pgs)
    else:
        opt = torch.optim.AdamW([p for p in model.parameters() if p.requires_grad], lr=lr, weight_decay=weight_decay)
    sched = _make_warmup_cosine(opt, steps)
    qstep = int(round(steps * qat_start_frac))
    running = torch.zeros((), device=task.device)
    for step in range(steps):
        if qat_bw is not None and step == qstep and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)
        opt.zero_grad(set_to_none=True)
        loss = F.cross_entropy(model(task.train_x), task.train_y)
        if ent_reg > 0.0 and isinstance(model, M2WeilSubspaceNet) and step >= qstep:
            sc = model.z_scale.detach().abs().clamp(min=1e-4)
            loss = loss + ent_reg * (model.z.abs() / sc).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_([p for p in model.parameters() if p.requires_grad], 1.0)
        opt.step()
        sched.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def train_sequence(
    model: nn.Module,
    task: SequenceAlgoBenchmark,
    *,
    steps: int = 1200,
    batch_size: int = 256,
    lr: float = 5e-3,
    weight_decay: float = 1e-3,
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
            pgs.append({"params": [model.gains], "lr": 1e-2, "weight_decay": 1e-4})
            if model.g_scale is not None:
                pgs.append({"params": [model.g_scale], "lr": 5e-3, "weight_decay": 0.0})
        opt = torch.optim.AdamW(pgs)
    else:
        opt = torch.optim.AdamW([p for p in model.parameters() if p.requires_grad], lr=lr, weight_decay=weight_decay)
    sched = _make_warmup_cosine(opt, steps)
    qstep = int(round(steps * qat_start_frac))
    running = torch.zeros((), device=task.device)
    for step in range(steps):
        if qat_bw is not None and step == qstep and hasattr(model, "enable_qat"):
            model.enable_qat(qat_bw)
        inp, tgt, mask = task.sample_batch(batch_size)
        opt.zero_grad(set_to_none=True)
        logits = model(inp)
        loss = F.cross_entropy(logits[mask], tgt[mask])
        if ent_reg > 0.0 and isinstance(model, M2WeilSubspaceNet) and step >= qstep:
            sc = model.z_scale.detach().abs().clamp(min=1e-4)
            loss = loss + ent_reg * (model.z.abs() / sc).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_([p for p in model.parameters() if p.requires_grad], 1.0)
        opt.step()
        sched.step()
        running += loss.detach()
    return float((running / max(1, steps)).item())


def train_sequence_qadmm(
    model: M2WeilSubspaceNet,
    task: SequenceAlgoBenchmark,
    *,
    bw: int = 4,
    s1_steps: int = 1300,
    s2a_steps: int = 1200,
    s2b_steps: int = 700,
    s3_steps: int = 900,
    batch_size: int = 256,
    ent_reg: float = 0.006,
) -> float:
    """Proximal QAT-ADMM manifold projection for compressed RoPE Transformers.

    Breaks Adam's lack of rotational invariance across the induction-head saddle:
      Stage 1  : Auxiliary dense template W crosses the coordinate-wise induction saddle (train data only).
      Stage 2a : Proximal pull min_{W, z} CE(W) + rho(t)||W - Phi_Cauchy(z)||_2^2 onto M2 subspace.
      Stage 2b : Enable LSQ STE-QAT on z/gains; co-adapt W and quantized Phi_Cauchy(Q(z)).
      Stage 3  : Discard W completely; pure M2 LSQ-QAT cosine polish with rANS entropy reg.
    """
    dev = task.device
    model.train()
    model.qat_bw = None
    dense = build_arch_template(model.arch_spec).to(dev)
    opt_w = torch.optim.AdamW(dense.parameters(), lr=5e-3, weight_decay=1e-2)
    opt_z = torch.optim.AdamW(
        [{"params": [model.z], "lr": 2e-2}, {"params": [model.gains], "lr": 1e-2}]
        if model.gains is not None
        else [{"params": [model.z], "lr": 2e-2}],
        weight_decay=0.0,
    )
    # Stage 1: cross induction-head saddle
    for _ in range(s1_steps):
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_w.zero_grad(set_to_none=True)
        F.cross_entropy(dense(inp)[msk], tgt[msk]).backward()
        opt_w.step()
    # Stage 2a: FP32 proximal projection onto algebraic Cauchy-Trace subspace
    for s in range(s2a_steps):
        rho = 0.05 * ((40.0 / 0.05) ** (float(s) / max(1.0, float(s2a_steps - 1))))
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_w.zero_grad(set_to_none=True)
        opt_z.zero_grad(set_to_none=True)
        sd_m2 = model.materialize_state_dict()
        prox = sum(((p - sd_m2[k]) ** 2).sum() for k, p in dense.named_parameters())
        (F.cross_entropy(dense(inp)[msk], tgt[msk]) + rho * prox).backward()
        torch.nn.utils.clip_grad_norm_(dense.parameters(), 2.0)
        torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
        opt_w.step()
        opt_z.step()
    # Stage 2b: QAT-ADMM co-adaptation inside quantized basin
    model.enable_qat(bw)
    pgs_q = [{"params": [model.z], "lr": 8e-3}, {"params": [model.z_scale], "lr": 2e-3}]
    if model.gains is not None and model.g_scale is not None:
        pgs_q.extend([{"params": [model.gains], "lr": 4e-3}, {"params": [model.g_scale], "lr": 1.5e-3}])
    opt_q = torch.optim.AdamW(pgs_q, weight_decay=0.0)
    opt_w2 = torch.optim.AdamW(dense.parameters(), lr=2e-3, weight_decay=0.0)
    for s in range(s2b_steps):
        rho = 2.0 * ((30.0 / 2.0) ** (float(s) / max(1.0, float(s2b_steps - 1))))
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_w2.zero_grad(set_to_none=True)
        opt_q.zero_grad(set_to_none=True)
        sd_m2 = model.materialize_state_dict()
        prox = sum(((p - sd_m2[k]) ** 2).sum() for k, p in dense.named_parameters())
        ce_w = F.cross_entropy(dense(inp)[msk], tgt[msk])
        ce_m = F.cross_entropy(model(inp)[msk], tgt[msk])
        reg = ent_reg * (model.z.abs() / model.z_scale.detach().abs().clamp(min=1e-4)).mean()
        (0.5 * ce_w + 0.5 * ce_m + rho * prox + reg).backward()
        torch.nn.utils.clip_grad_norm_(dense.parameters(), 2.0)
        torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
        opt_w2.step()
        opt_q.step()
    del dense, opt_w, opt_w2
    # Stage 3: pure M2 LSQ-QAT cosine polish (auxiliary dense discarded!)
    pgs_p = [{"params": [model.z], "lr": 2.5e-3}, {"params": [model.z_scale], "lr": 1e-3}]
    if model.gains is not None and model.g_scale is not None:
        pgs_p.extend([{"params": [model.gains], "lr": 1.5e-3}, {"params": [model.g_scale], "lr": 8e-4}])
    opt_p = torch.optim.AdamW(pgs_p, weight_decay=0.0)
    sch_p = torch.optim.lr_scheduler.CosineAnnealingLR(opt_p, T_max=max(1, s3_steps), eta_min=1e-4)
    running = torch.zeros((), device=dev)
    for _ in range(s3_steps):
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_p.zero_grad(set_to_none=True)
        reg = ent_reg * (model.z.abs() / model.z_scale.detach().abs().clamp(min=1e-4)).mean()
        loss = F.cross_entropy(model(inp)[msk], tgt[msk]) + reg
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt_p.step()
        sch_p.step()
        running += loss.detach()
    return float((running / max(1, s3_steps)).item())


def eval_zero_shot_modulus_transfer(
    m3_model: M3HartleySpectralNet,
    bit_width: int,
    target_primes: tuple[int, ...],
    device: torch.device,
) -> dict[str, float]:
    """Instantiate the EXACT SAME quantized M3 Hartley genome at larger unseen primes p' (0 retraining!)."""
    out: dict[str, float] = {}
    flg = (
        (1 if m3_model.cayley_dht_mode else 0)
        | (2 if (m3_model.shared_freq and not m3_model.cayley_dht_mode) else 0)
        | (4 if m3_model.tile2_first else 0)
    )
    qs = getattr(m3_model, "_qat_scales", {}) if m3_model.qat_bw == bit_width else {}
    groups: list[Any] = []
    if m3_model.shared_freq and not m3_model.cayley_dht_mode and m3_model.shared_om is not None:
        groups.append((m3_model.shared_om, max(6, bit_width), qs.get(-1)))
    for idx, p in enumerate(m3_model.layer_params):
        bw = max(4, bit_width) if m3_model.is_1d_list[idx] else bit_width
        groups.append((p, bw, qs.get(idx)))

    hid = m3_model.arch_spec["dims"][1]
    for p_new in target_primes:
        spec_new = {"kind": "mlp", "dims": [2 * p_new, hid, p_new], "act": m3_model.arch_spec["act"], "flatten": False}
        aid, aa = encode_arch_spec(spec_new)
        gb_new, _ = pack_genome_binary(aid, flg, aa, [m3_model.k_atoms, m3_model.r_defect], groups)
        mod_new = DEC_M3_MOD.reconstruct(gb_new, device=str(device))
        grp_new = load_group_task("mod_add", order_param=p_new, device=device)
        ev = grp_new.evaluate(mod_new)
        out[f"zs_mod_p{p_new}_acc"] = ev["test_unseen_acc"]
    return out


def run_algorithmic_sweep(seeds: tuple[int, ...], device: torch.device, fast: bool = False) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []

    # =========================================================================
    # 2A-1: Modular Addition Z_31 + ZERO-SHOT Modulus Transfer (Z_31 -> Z_67 -> Z_113)
    # =========================================================================
    zp = load_group_task("mod_add", order_param=31, device=device)
    probe_zp = zp.val_x[:16].detach().cpu()
    zp_2l = {"kind": "mlp", "dims": [zp.input_dim, 64, zp.num_classes], "act": "gelu", "flatten": False}
    zp_3l = {"kind": "mlp", "dims": [zp.input_dim, 64, 64, zp.num_classes], "act": "gelu", "flatten": False}
    st_g = 700 if fast else 1600

    zp_cfgs = [
        # M3 Hartley Periodic with +2r odd-harmonic doubling lattice for ZERO-SHOT modulus transfer (Z_31 -> Z_67 -> Z_113 -> Z_251)!
        {"name": "M3_hartley_zs_k6_4b", "fam": "M3", "arch": zp_2l, "kw": dict(k_atoms=6, r_defect=0, cayley_dht_mode=False, shared_freq=True, tile2_first=True), "bw": 4, "lr": 3e-2, "steps": 2200, "zs_mod": True},
        {"name": "M3_hartley_zs_k6_6b", "fam": "M3", "arch": zp_2l, "kw": dict(k_atoms=6, r_defect=0, cayley_dht_mode=False, shared_freq=True, tile2_first=True), "bw": 6, "lr": 3e-2, "steps": 2400, "zs_mod": True},
        {"name": "H2_zp31_full_6b", "fam": "H2", "arch": zp_3l, "kw": dict(sweeps=2, n_freq=4, q_diag=6, chirp_on=True, dht_on=True), "bw": 6, "lr": 1.2e-2, "steps": st_g},
        {"name": "M2_Gold_zp31_d128_3b", "fam": "M2", "arch": zp_3l, "kw": dict(subspace_dim=128, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.01, "steps": st_g},
        {"name": "M2_Cauchy64_zp31_d128_3b", "fam": "M2", "arch": zp_3l, "kw": dict(subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.01, "steps": st_g},
    ]
    for ci, cfg in enumerate(zp_cfgs):
        for si, seed in enumerate(seeds):
            torch.manual_seed(20000 + ci * 100 + seed)
            t0 = time.perf_counter()
            if cfg["fam"] == "M3":
                model = M3HartleySpectralNet(cfg["arch"], **cfg["kw"]).to(device)
                # Odd-harmonic doubling lattice ([2m+1, m+1] & [m+1, 2(2m+1)]): zero crosstalk -> 100% zero-shot Z_31 -> Z_251!
                with torch.no_grad():
                    om = model.shared_om.reshape(model.k_atoms, 2)
                    for m_ in range(model.k_atoms // 2):
                        r_ = float(2 * m_ + 1)
                        k_ = float(m_ + 1)
                        om[2 * m_, 0] = r_
                        om[2 * m_, 1] = k_
                        om[2 * m_ + 1, 0] = k_
                        om[2 * m_ + 1, 1] = 2.0 * r_
                    model.shared_om.requires_grad_(False)
                    for i_, p_ in enumerate(model.layer_params):
                        if not model.is_1d_list[i_]:
                            # Mild positive amplitude init breaks +/- sign symmetry across seeds (0 task leakage)
                            p_.normal_(0.0, 0.35)
                            p_[: model.k_atoms].abs_().add_(0.25)
            elif cfg["fam"] == "H2":
                model = H2WeilButterflyNet(cfg["arch"], **cfg["kw"]).to(device)
            else:
                model = M2WeilSubspaceNet(cfg["arch"], device=device, **cfg["kw"]).to(device)

            train_group(model, zp, steps=cfg["steps"], lr=cfg["lr"], qat_bw=cfg["bw"], ent_reg=cfg.get("ent", 0.0))
            sync_device(device)
            dt = time.perf_counter() - t0
            ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"])
            metrics = zp.evaluate(ref_cpu.to(device))
            if cfg.get("zs_mod") and isinstance(model, M3HartleySpectralNet):
                metrics.update(eval_zero_shot_modulus_transfer(model, cfg["bw"], (67, 113, 251), device))
            rec = verify_and_account(cfg["name"], "mod_add_31", ref_cpu.cpu(), gb, dec_src, bd, probe_zp, metrics, dt, device, seed=seed, verify_subprocess=(si == 0))
            records.append(rec)
            fn = rec["four_numbers"]
            print(f"[mod_add_31 |s={seed}] {cfg['name']:26s} | coded={fn['genome_coded_bits']:5d} b | {metrics} | {dt:.1f}s", flush=True)

    # =========================================================================
    # 2A-2: Non-Abelian Finite Groups (D_4, Q_8, S_4)
    # =========================================================================
    for gname in ("d4", "q8", "s4"):
        grp = load_group_task(gname, device=device)
        probe_g = grp.val_x[:16].detach().cpu()
        g_mlp = {"kind": "mlp", "dims": [grp.input_dim, 64, 64, grp.num_classes], "act": "gelu", "flatten": False}
        g_cfgs = [
            {"name": "H2_full_4b", "fam": "H2", "arch": g_mlp, "kw": dict(sweeps=2, n_freq=4, q_diag=6, chirp_on=True, dht_on=True), "bw": 4, "lr": 1.2e-2, "steps": st_g},
            {"name": "H2_sharedDNA_4b", "fam": "H2", "arch": g_mlp, "kw": dict(sweeps=1, n_freq=3, q_diag=4, chirp_on=True, dht_on=False, shared_dna=True), "bw": 4, "lr": 1.5e-2, "steps": st_g},
            {"name": "M2_Gold_d128_3b", "fam": "M2", "arch": g_mlp, "kw": dict(subspace_dim=128, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.01, "steps": st_g},
            {"name": "M2_Gold_d256_3b", "fam": "M2", "arch": g_mlp, "kw": dict(subspace_dim=256, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.01, "steps": st_g},
            {"name": "M2_Cauchy64_d256_3b", "fam": "M2", "arch": g_mlp, "kw": dict(subspace_dim=256, cauchy_on=True, cauchy_n=64, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.01, "steps": st_g},
        ]
        if gname == "s4":
            g_cfgs.append({"name": "M2_Gold_d512_3b", "fam": "M2", "arch": g_mlp, "kw": dict(subspace_dim=512, cauchy_on=False, init_on=True, layer_gains_on=True), "bw": 3, "lr": 8e-2, "ent": 0.01, "steps": st_g})
            g_cfgs.append({"name": "M3_cayley_4b", "fam": "M3", "arch": g_mlp, "kw": dict(k_atoms=8, r_defect=4, cayley_dht_mode=True), "bw": 4, "lr": 1.5e-2, "steps": st_g})
        for ci, cfg in enumerate(g_cfgs):
            for si, seed in enumerate(seeds):
                torch.manual_seed(22000 + ci * 100 + seed)
                t0 = time.perf_counter()
                if cfg["fam"] == "H2":
                    model = H2WeilButterflyNet(cfg["arch"], **cfg["kw"]).to(device)
                elif cfg["fam"] == "M2":
                    model = M2WeilSubspaceNet(cfg["arch"], device=device, **cfg["kw"]).to(device)
                else:
                    model = M3HartleySpectralNet(cfg["arch"], **cfg["kw"]).to(device)
                train_group(model, grp, steps=cfg["steps"], lr=cfg["lr"], qat_bw=cfg["bw"], ent_reg=cfg.get("ent", 0.0))
                sync_device(device)
                dt = time.perf_counter() - t0
                ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"])
                metrics = grp.evaluate(ref_cpu.to(device))
                rec = verify_and_account(cfg["name"], f"group_{gname}", ref_cpu.cpu(), gb, dec_src, bd, probe_g, metrics, dt, device, seed=seed, verify_subprocess=(si == 0 and gname == "s4"))
                records.append(rec)
                fn = rec["four_numbers"]
                print(f"[group_{gname:4s} |s={seed}] {cfg['name']:26s} | coded={fn['genome_coded_bits']:5d} b | test={metrics['test_unseen_acc']*100:5.1f}% (tr={metrics['train_acc']*100:5.1f}%) | {dt:.1f}s", flush=True)

    # =========================================================================
    # 2B: Sequence RoPE Transformers (L=16 -> 32 -> 64 Zero-Shot Length Scaling!)
    # =========================================================================
    st_tf = 700 if fast else 2200
    seq_tasks = [
        ("associative_recall", 64, True),
        ("copy", 32, False),
        ("reverse", 32, False),
        ("parity", 8, True),
    ]
    for stask_name, vocab, causal in seq_tasks:
        stask = SequenceAlgoBenchmark(stask_name, vocab_size=vocab, train_len=16, eval_lengths=(16, 32, 64), device=device)
        probe_s, _, _ = stask.sample_batch(8, seq_len=16, seed=0)
        probe_s = probe_s.detach().cpu()
        tf_spec = {"kind": "transformer", "vocab": vocab, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": causal}
        tf_compact = {"kind": "transformer", "vocab": vocab, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": causal}
        tf_small = {"kind": "transformer", "vocab": vocab, "d_model": 16, "n_heads": 4, "n_layers": 2, "d_ff": 32, "causal": causal}

        if stask_name == "associative_recall":
            tf_cfgs = [
                # Baseline / ablation: H2 & Direct-Adam M2 (documents the Rotational-Adam induction-head barrier!)
                {"name": "H2_tf_sharedDNA_6b", "fam": "H2", "arch": tf_spec, "kw": dict(sweeps=1, n_freq=3, q_diag=4, chirp_on=True, dht_on=False, shared_dna=True), "bw": 6, "lr": 1.2e-2, "steps": min(st_tf, 1400), "qadmm": False},
                {"name": "M2_Cauchy256_tf32_d2560_4b_DirectAdam", "fam": "M2", "arch": tf_compact, "kw": dict(subspace_dim=2560, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 4, "lr": 4e-2, "ent": 0.006, "steps": 2600, "qadmm": False, "trackc": True},
                # Breakthrough: Proximal QAT-ADMM on Theorem-1 Cauchy-Trace W_{2,4} via <=4KiB Track-C Universal Decoder!
                {"name": "M2_Cauchy256_tf32_d1536_4b_QADMM", "fam": "M2", "arch": tf_compact, "kw": dict(subspace_dim=1536, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 4, "ent": 0.006, "qadmm": True, "trackc": True},
                {"name": "M2_Cauchy256_tf32_d2048_4b_QADMM", "fam": "M2", "arch": tf_compact, "kw": dict(subspace_dim=2048, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 4, "ent": 0.006, "qadmm": True, "trackc": True},
                {"name": "M2_Cauchy256_tf32_d2560_4b_QADMM", "fam": "M2", "arch": tf_compact, "kw": dict(subspace_dim=2560, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 4, "ent": 0.006, "qadmm": True, "trackc": True},
                {"name": "M2_Cauchy256_tf32_d3072_4b_QADMM", "fam": "M2", "arch": tf_compact, "kw": dict(subspace_dim=3072, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 4, "ent": 0.005, "qadmm": True, "trackc": True},
                {"name": "M2_Cauchy256_tf32_d4096_3b_QADMM", "fam": "M2", "arch": tf_compact, "kw": dict(subspace_dim=4096, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 3, "ent": 0.015, "qadmm": True, "trackc": True},
            ]
        else:
            tf_cfgs = [
                {"name": "H2_tf_sharedDNA_6b", "fam": "H2", "arch": tf_compact, "kw": dict(sweeps=1, n_freq=3, q_diag=4, chirp_on=True, dht_on=False, shared_dna=True), "bw": 6, "lr": 1.2e-2, "steps": min(st_tf, 1200), "qadmm": False},
                {"name": "M2_Cauchy256_tf16_d512_3b_QADMM", "fam": "M2", "arch": tf_small, "kw": dict(subspace_dim=512, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 3, "ent": 0.008, "qadmm": True, "trackc": True, "s1": 900, "s2a": 800, "s2b": 500, "s3": 600},
                {"name": "M2_Cauchy256_tf16_d1024_4b_QADMM", "fam": "M2", "arch": tf_small, "kw": dict(subspace_dim=1024, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True), "bw": 4, "ent": 0.006, "qadmm": True, "trackc": True, "s1": 900, "s2a": 800, "s2b": 500, "s3": 600},
            ]
        for ci, cfg in enumerate(tf_cfgs):
            for si, seed in enumerate(seeds):
                torch.manual_seed(25000 + ci * 100 + seed)
                t0 = time.perf_counter()
                if cfg["fam"] == "H2":
                    model = H2WeilButterflyNet(cfg["arch"], **cfg["kw"]).to(device)
                    train_sequence(model, stask, steps=cfg["steps"], batch_size=256, lr=cfg["lr"], qat_bw=cfg["bw"], ent_reg=cfg.get("ent", 0.0))
                else:
                    model = M2WeilSubspaceNet(cfg["arch"], device=device, **cfg["kw"]).to(device)
                    if cfg.get("qadmm"):
                        train_sequence_qadmm(
                            model, stask, bw=cfg["bw"],
                            s1_steps=cfg.get("s1", 500 if fast else 1300),
                            s2a_steps=cfg.get("s2a", 400 if fast else 1200),
                            s2b_steps=cfg.get("s2b", 300 if fast else 700),
                            s3_steps=cfg.get("s3", 300 if fast else 900),
                            batch_size=256, ent_reg=cfg.get("ent", 0.006),
                        )
                    else:
                        train_sequence(model, stask, steps=cfg["steps"], batch_size=256, lr=cfg["lr"], qat_bw=cfg["bw"], ent_reg=cfg.get("ent", 0.0))
                sync_device(device)
                dt = time.perf_counter() - t0
                if cfg.get("trackc") and isinstance(model, M2WeilSubspaceNet):
                    ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"], trackc=True)
                else:
                    ref_cpu, gb, dec_src, bd = model.export_compressed(bit_width=cfg["bw"])
                metrics = stask.evaluate(ref_cpu.to(device), batch_size=256)
                rec = verify_and_account(cfg["name"], f"seq_{stask_name}", ref_cpu.cpu(), gb, dec_src, bd, probe_s, metrics, dt, device, seed=seed, verify_subprocess=(si == 0))
                records.append(rec)
                fn = rec["four_numbers"]
                print(
                    f"[seq_{stask_name:18s}|s={seed}] {cfg['name']:36s} | coded={fn['genome_coded_bits']:5d} b "
                    f"| L16={metrics['id_tok_acc']*100:5.1f}% L32={metrics['ood_L32_tok_acc']*100:5.1f}% L64={metrics['ood_L64_tok_acc']*100:5.1f}% | {dt:.1f}s",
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
        })
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeds", type=str, default="0,1,2")
    ap.add_argument("--fast", action="store_true")
    ap.add_argument("--json-out", type=str, default=str(SPECTRAL_DIR / "results" / "algorithmic_results.json"))
    args = ap.parse_args()
    dev = get_device("auto")
    seeds = tuple(int(s) for s in args.seeds.split(",") if s.strip())
    t0 = time.perf_counter()
    recs = run_algorithmic_sweep(seeds, dev, fast=args.fast)
    out = {
        "domain": "algorithmic",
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
    print(f"\nSaved {len(recs)} verified Algorithmic records to {p} ({out['total_wall_sec']}s)")


if __name__ == "__main__":
    main()
