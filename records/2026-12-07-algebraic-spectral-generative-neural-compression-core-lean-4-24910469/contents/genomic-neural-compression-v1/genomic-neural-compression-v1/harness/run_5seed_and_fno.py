#!/usr/bin/env python3
"""Supplement Runner: 5-Seed Compact Quantized FNO-1D Baseline & 5-Seed Envelope Promotion.

Preserves harness/baseline_pareto_full.json immutably; merges its seeds [0,1,2]
for the tightest non-dominated baseline Pareto envelope points with newly run
seeds [3,4], plus runs a full 5-seed (0..4) compact quantized FNO-1D sweep on
pde_burgers_1d (32->64->128 zero-shot + high-freq OOD).

Saves exact 5-seed (ddof=1, 95% Student-t CI) statistics + full per-seed
records to harness/baseline_5seed_and_fno.json.
"""
from __future__ import annotations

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
    StructuredMatrixModel,
    SubLoRAModel,
    ZadorGNetModel,
    build_target_model,
    compress_dense_model,
    _ste_quantize,
)
from harness.bit_accounting import (
    account_model,
    encode_genome_payload,
    pack_tensor_stream,
    quantize_uniform_symmetric,
    serialize_raw_tensor,
)
from harness.decoder_fno import _FNO1DNet
from harness.run_baselines import (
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
FNO_DECODER_SRC = (HARNESS_DIR / "decoder_fno.py").read_text(encoding="utf-8")
T_CRIT_DF4 = 2.7764451051977987  # exact two-sided 95% Student-t critical value for df=4 (n=5)


# ===========================================================================
# 1. Trainable STE-QAT FNO-1D Wrapper & Compact Exporter
# ===========================================================================

class QATFNO1D(nn.Module):
    """Wraps _FNO1DNet with optional STE fake-quantization during late-stage QAT."""

    def __init__(self, width: int, modes: int, n_layers: int = 2) -> None:
        super().__init__()
        self.width = int(width)
        self.modes = int(modes)
        self.n_layers = int(n_layers)
        self.net = _FNO1DNet(1, 1, self.width, self.modes, self.n_layers)
        self.qat_bits: int | None = None

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        if self.qat_bits is None:
            return self.net(x)
        q_sd = {}
        for k, p in self.net.named_parameters():
            if p.numel() > 2:
                bw = self.qat_bits if ("wr" in k or "wi" in k or "weight" in k) else max(6, self.qat_bits)
                q_sd[k] = _ste_quantize(p, bw)
            else:
                q_sd[k] = p
        return torch.func.functional_call(self.net, q_sd, (x,))

    def export_compressed(self, bit_width: int = 4) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        sd = self.net.state_dict()
        keys = sorted(sd.keys())
        q_list: list[dict[str, Any]] = []
        deq_sd: dict[str, torch.Tensor] = {}
        pbits_spec = 0
        pbits_other = 0
        for k in keys:
            v = sd[k]
            is_spec = ("wr" in k) or ("wi" in k)
            is_w = is_spec or ("weight" in k)
            if v.numel() <= 2:
                q = serialize_raw_tensor(v, "float16")
            elif is_w:
                q = quantize_uniform_symmetric(v, bit_width=bit_width, per_channel_axis=None)
            else:
                q = quantize_uniform_symmetric(v, bit_width=max(6, min(8, bit_width)), per_channel_axis=None)
            q_list.append(q)
            deq_sd[k] = torch.from_numpy(q["dequant_np"]).to(torch.float32)
            if is_spec:
                pbits_spec += int(q["parametric_bits"])
            else:
                pbits_other += int(q["parametric_bits"])

        manifest = [1, 1, self.width, self.modes, self.n_layers]
        genome_bytes = encode_genome_payload(manifest, {"": pack_tensor_stream(q_list, omit_shapes=True)}, compact=True)
        ref = _FNO1DNet(1, 1, self.width, self.modes, self.n_layers)
        ref.load_state_dict(deq_sd)
        return ref, genome_bytes, FNO_DECODER_SRC, {
            "spectral_weight_bits": pbits_spec,
            "pointwise_bias_bits": pbits_other,
        }


def run_fno1d_5seed(device: torch.device, seeds: tuple[int, ...] = (0, 1, 2, 3, 4)) -> list[dict[str, Any]]:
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
    steps = 700

    def pde_loss(m: nn.Module) -> torch.Tensor:
        idx = torch.randint(0, pde.train_x.shape[0], (bs,), device=device)
        return F.mse_loss(m(pde.train_x[idx]), pde.train_y[idx])

    configs = [
        # (width, modes, n_layers, bit_width) spanning ~450 b to ~16 kb
        (2, 4, 1, 4),
        (2, 4, 1, 6),
        (4, 4, 2, 4),
        (4, 4, 2, 6),
        (8, 6, 2, 4),
        (8, 6, 2, 6),
        (8, 8, 2, 4),
        (8, 8, 2, 6),
        (16, 8, 1, 4),
        (16, 8, 1, 6),
    ]
    records: list[dict[str, Any]] = []
    for seed in seeds:
        for idx, (w, modes, nl, bw) in enumerate(configs):
            t0 = time.perf_counter()
            torch.manual_seed(9600 + seed * 30 + idx)
            m = QATFNO1D(width=w, modes=modes, n_layers=nl).to(device)
            _train_loop_generic(m, pde_loss, steps=steps, lr=8e-3, weight_decay=1e-4, device=device, qat_bits=bw)
            ref, gb, dec, bd = m.export_compressed(bit_width=bw)
            ref = ref.to(device)
            tag = f"B2_fno1d_w{w}_m{modes}_L{nl}_{bw}bit"
            records.append(_package_and_verify(
                tag, "B2_FNO", "pde_burgers_1d", seed, ref, gb, dec, bd,
                probe, pde.evaluate(ref), time.perf_counter() - t0, device,
                verify_subprocess=True,
            ))
    return records


# ===========================================================================
# 2. Extra Seeds (3, 4) for Tightest Non-Dominated Baseline Envelope Points
# ===========================================================================

ENVELOPE_TARGETS: dict[str, set[str]] = {
    "mnist": {
        "B0_linear_4bit",
        "B1_cnn2d_s_p50_4bit",
        "B1_cnn2d_m_p0_4bit",
        "B2_kronecker_r1_4bit",
        "B2_kronecker_r4_4bit",
        "B3_zador_learned_latent_c8_h32_6b",
        "B5_sublora_d768_4bit",
    },
    "fashion_mnist": {
        "B0_linear_4bit",
        "B1_cnn2d_s_p50_4bit",
        "B1_cnn2d_m_p0_4bit",
        "B2_kronecker_r1_4bit",
        "B2_kronecker_r4_4bit",
        "B3_zador_learned_latent_c8_h32_6b",
        "B5_sublora_d768_4bit",
    },
    "seq_associative_recall": {
        "B1_tf_p75_3bit",
        "B1_tf_p50_4bit",
        "B1_tf_p0_6bit",
    },
    "ctrl_pendulum": {
        "B0_linear_feedback_4bit",
        "B1_mlp_tiny8_4bit",
        "B2_kronecker_r2_4bit",
        "B3_zador_binary_index_6bit",
        "B1_mlp32_p0_6bit",
    },
    "pde_burgers_1d": {
        "B0_linear_stencil_6bit",
        "B1_conv1d_s8_p50_4bit",
        "B1_conv1d_m16_p0_6bit",
        "B3_zador_binary_6bit",
    },
}


def run_envelope_extra_seeds(device: torch.device, extra_seeds: tuple[int, ...] = (3, 4)) -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = []

    # --- Vision (MNIST & Fashion-MNIST) ---
    for dataset in ("mnist", "fashion_mnist"):
        task = load_vision_task(dataset, device=device)
        probe = task.val_x[:16]
        bs = 512

        def vis_loss(m: nn.Module) -> torch.Tensor:
            xb, yb = task.sample_batch(bs, split="train")
            return F.cross_entropy(m(xb), yb)

        lin_spec = {"kind": "mlp", "dims": [task.flat_dim, task.num_classes], "act": "relu", "flatten": True}
        mlp_m = {"kind": "mlp", "dims": [task.flat_dim, 128, 64, task.num_classes], "act": "relu", "flatten": True}
        cnn_s = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [8, 16], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}
        cnn_m = {"kind": "cnn2d", "in_ch": task.in_channels, "channels": [16, 32], "k": 3, "num_classes": task.num_classes, "pool_hw": 2}

        for seed in extra_seeds:
            # B0_linear_4bit
            t0 = time.perf_counter()
            torch.manual_seed(1000 + seed)
            m0 = build_target_model(lin_spec).to(device)
            _train_loop_generic(m0, vis_loss, steps=325, lr=8e-3, weight_decay=1e-3, device=device)
            ref0, gb0, dec0, bd0 = compress_dense_model(m0, lin_spec, bit_width=4)
            ref0 = ref0.to(device)
            records.append(_package_and_verify("B0_linear_4bit", "B0", dataset, seed, ref0, gb0, dec0, bd0, probe, task.evaluate(ref0), time.perf_counter() - t0, device))

            # B1_cnn2d_s_p50_4bit
            t0 = time.perf_counter()
            torch.manual_seed(1400 + seed)
            mcs = build_target_model(cnn_s).to(device)
            _train_loop_generic(mcs, vis_loss, steps=750, lr=4e-3, weight_decay=1e-3, device=device)
            mcs_ft = _prune_and_finetune(mcs, vis_loss, sparsity=0.5, ft_steps=200, lr=2e-3, weight_decay=1e-3, device=device)
            refs, gbs, decs, bds = compress_dense_model(mcs_ft, cnn_s, sparsity=0.5, bit_width=4)
            refs = refs.to(device)
            records.append(_package_and_verify("B1_cnn2d_s_p50_4bit", "B1", dataset, seed, refs, gbs, decs, bds, probe, task.evaluate(refs), time.perf_counter() - t0, device))

            # B1_cnn2d_m_p0_4bit
            t0 = time.perf_counter()
            torch.manual_seed(1450 + seed)
            mcm = build_target_model(cnn_m).to(device)
            _train_loop_generic(mcm, vis_loss, steps=750, lr=4e-3, weight_decay=1e-3, device=device)
            refm, gbm, decm, bdm = compress_dense_model(mcm, cnn_m, sparsity=0.0, bit_width=4)
            refm = refm.to(device)
            records.append(_package_and_verify("B1_cnn2d_m_p0_4bit", "B1", dataset, seed, refm, gbm, decm, bdm, probe, task.evaluate(refm), time.perf_counter() - t0, device))

            # B2_kronecker_r1_4bit & B2_kronecker_r4_4bit (match exact seed offsets idx=2, 3 from run_baselines.py)
            for idx, rank in [(2, 1), (3, 4)]:
                t0 = time.perf_counter()
                torch.manual_seed(2000 + seed * 20 + idx)
                m2 = StructuredMatrixModel(mlp_m, mode="kronecker", rank=rank).to(device)
                _train_loop_generic(m2, vis_loss, steps=650, lr=4e-3, weight_decay=1e-3, device=device)
                ref2, gb2, dec2, bd2 = m2.export_compressed(bit_width=4)
                ref2 = ref2.to(device)
                records.append(_package_and_verify(f"B2_kronecker_r{rank}_4bit", "B2", dataset, seed, ref2, gb2, dec2, bd2, probe, task.evaluate(ref2), time.perf_counter() - t0, device))

            # B3_zador_learned_latent_c8_h32_6b (idx=3)
            t0 = time.perf_counter()
            torch.manual_seed(3000 + seed * 20 + 3)
            m3 = ZadorGNetModel(mlp_m, code_dim=8, g_hidden=32, code_mode="learned_latent").to(device)
            _train_loop_generic(m3, vis_loss, steps=550, lr=8e-3, weight_decay=1e-4, device=device, qat_bits=6, code_qat_bits=4)
            ref3, gb3, dec3, bd3 = m3.export_compressed(bit_width=6, code_bit_width=4)
            ref3 = ref3.to(device)
            records.append(_package_and_verify("B3_zador_learned_latent_c8_h32_6b", "B3", dataset, seed, ref3, gb3, dec3, bd3, probe, task.evaluate(ref3), time.perf_counter() - t0, device))

            # B5_sublora_d768_4bit (idx=2)
            t0 = time.perf_counter()
            torch.manual_seed(5000 + seed * 10 + 2)
            m5 = SubLoRAModel(mlp_m, subspace_dim=768, prng_seed=20261206 + seed, device=device).to(device)
            _train_loop_generic(m5, vis_loss, steps=750, lr=8e-2, weight_decay=0.0, device=device)
            ref5, gb5, dec5, bd5 = m5.export_compressed(bit_width=4)
            ref5 = ref5.to(device)
            records.append(_package_and_verify(
                "B5_sublora_d768_4bit", "B5", dataset, seed, ref5, gb5, dec5, bd5, probe,
                task.evaluate(ref5), time.perf_counter() - t0, device,
                uses_prng_basis=True, prng_seed_bits=bd5["prng_seed_bits"], prng_basis_elements=bd5["prng_basis_elements"],
            ))

    # --- Algorithmic: Sequence Associative Recall RoPE Transformer (V=64) ---
    seq_task = SequenceAlgoBenchmark("associative_recall", vocab_size=64, train_len=16, eval_lengths=(16, 32, 64), device=device)
    probe_s, _, _ = seq_task.sample_batch(8, seq_len=16, seed=0)
    tf_spec = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}

    def seq_loss(m: nn.Module) -> torch.Tensor:
        inp, tgt, mask = seq_task.sample_batch(256)
        return F.cross_entropy(m(inp)[mask], tgt[mask])

    for seed in extra_seeds:
        t0 = time.perf_counter()
        torch.manual_seed(7000 + seed)
        mtf = build_target_model(tf_spec).to(device)
        _train_loop_generic(mtf, seq_loss, steps=1100, lr=4e-3, weight_decay=1e-2, device=device)
        dt_tf = time.perf_counter() - t0
        for tag, sp, bw in [("B1_tf_p75_3bit", 0.75, 3), ("B1_tf_p50_4bit", 0.5, 4), ("B1_tf_p0_6bit", 0.0, 6)]:
            t_ft = time.perf_counter()
            m_ft = _prune_and_finetune(mtf, seq_loss, sparsity=sp, ft_steps=250, lr=2e-3, weight_decay=1e-2, device=device)
            r1, gb1, dec1, bd1 = compress_dense_model(m_ft, tf_spec, sparsity=sp, bit_width=bw)
            r1 = r1.to(device)
            records.append(_package_and_verify(tag, "B1", "seq_associative_recall", seed, r1, gb1, dec1, bd1, probe_s, seq_task.evaluate(r1, batch_size=256), dt_tf + (time.perf_counter() - t_ft), device))

    # --- Control: Pendulum-Swingup (EMA-SHAC) ---
    env = BatchedControlEnv("pendulum", device=device)
    probe_c = torch.randn(16, env.obs_dim, device=device)
    lin_c = {"kind": "mlp", "dims": [env.obs_dim, env.act_dim], "act": "tanh", "flatten": False}
    tiny_c = {"kind": "mlp", "dims": [env.obs_dim, 8, 8, env.act_dim], "act": "tanh", "flatten": False}
    mlp_c = {"kind": "mlp", "dims": [env.obs_dim, 32, 32, env.act_dim], "act": "tanh", "flatten": False}

    for seed in extra_seeds:
        m0 = build_target_model(lin_c)
        dt0 = _train_control_pendulum_shac(m0, steps=360, lr_pi=2e-2, seed=8000 + seed)
        r0, gb0, dec0, bd0 = compress_dense_model(m0, lin_c, bit_width=4, per_channel=False)
        records.append(_package_and_verify("B0_linear_feedback_4bit", "B0", "ctrl_pendulum", seed, r0.to(device), gb0, dec0, bd0, probe_c, env.evaluate(r0.to(device), batch_size=512), dt0, device))

        mt = build_target_model(tiny_c)
        dtt = _train_control_pendulum_shac(mt, steps=360, lr_pi=1.5e-2, seed=8050 + seed)
        rt, gbt, dect, bdt = compress_dense_model(mt, tiny_c, bit_width=4, per_channel=False)
        records.append(_package_and_verify("B1_mlp_tiny8_4bit", "B1", "ctrl_pendulum", seed, rt.to(device), gbt, dect, bdt, probe_c, env.evaluate(rt.to(device), batch_size=512), dtt, device))

        m1 = build_target_model(mlp_c)
        dt1 = _train_control_pendulum_shac(m1, steps=360, lr_pi=1e-2, seed=8100 + seed)
        r1, gb1, dec1, bd1 = compress_dense_model(m1, mlp_c, sparsity=0.0, bit_width=6, per_channel=False)
        records.append(_package_and_verify("B1_mlp32_p0_6bit", "B1", "ctrl_pendulum", seed, r1.to(device), gb1, dec1, bd1, probe_c, env.evaluate(r1.to(device), batch_size=512), dt1, device))

        m2 = StructuredMatrixModel(mlp_c, mode="kronecker", rank=2)
        dt2 = _train_control_pendulum_shac(m2, steps=360, lr_pi=1e-2, seed=8200 + seed * 10 + 1)
        r2, gb2, dec2, bd2 = m2.export_compressed(bit_width=4)
        records.append(_package_and_verify("B2_kronecker_r2_4bit", "B2", "ctrl_pendulum", seed, r2.to(device), gb2, dec2, bd2, probe_c, env.evaluate(r2.to(device), batch_size=512), dt2, device))

        m3 = ZadorGNetModel(mlp_c, code_dim=6, g_hidden=16, code_mode="binary_index")
        dt3 = _train_control_pendulum_shac(m3, steps=360, lr_pi=1e-2, seed=8300 + seed, qat_bits=6, code_qat_bits=4)
        r3, gb3, dec3, bd3 = m3.export_compressed(bit_width=6, code_bit_width=4)
        records.append(_package_and_verify("B3_zador_binary_index_6bit", "B3", "ctrl_pendulum", seed, r3.to(device), gb3, dec3, bd3, probe_c, env.evaluate(r3.to(device), batch_size=512), dt3, device))

    # --- PDE: 1D Burgers (Conv1D & Zador envelope) ---
    pde = PDEOperatorBenchmark("burgers_1d", train_res=32, eval_resolutions=(32, 64, 128), n_train=2048, n_val=128, n_test=256, device=device)
    probe_p = pde.val_x[:8]

    def pde_loss(m: nn.Module) -> torch.Tensor:
        idx = torch.randint(0, pde.train_x.shape[0], (256,), device=device)
        return F.mse_loss(m(pde.train_x[idx]), pde.train_y[idx])

    b0_spec = {"kind": "pde_conv1d", "channels": [1, 1], "k": 3}
    conv_s = {"kind": "pde_conv1d", "channels": [1, 8, 8, 1], "k": 5}
    conv_m = {"kind": "pde_conv1d", "channels": [1, 16, 16, 1], "k": 5}

    for seed in extra_seeds:
        t0 = time.perf_counter()
        torch.manual_seed(9000 + seed)
        m0 = build_target_model(b0_spec).to(device)
        _train_loop_generic(m0, pde_loss, steps=500, lr=1e-2, weight_decay=1e-4, device=device)
        r0, gb0, dec0, bd0 = compress_dense_model(m0, b0_spec, bit_width=6, per_channel=False)
        records.append(_package_and_verify("B0_linear_stencil_6bit", "B0", "pde_burgers_1d", seed, r0.to(device), gb0, dec0, bd0, probe_p, pde.evaluate(r0.to(device)), time.perf_counter() - t0, device))

        t0 = time.perf_counter()
        torch.manual_seed(9050 + seed)
        ms = build_target_model(conv_s).to(device)
        _train_loop_generic(ms, pde_loss, steps=500, lr=5e-3, weight_decay=1e-4, device=device)
        ms_ft = _prune_and_finetune(ms, pde_loss, sparsity=0.5, ft_steps=150, lr=2e-3, weight_decay=1e-4, device=device)
        rs, gbs, decs, bds = compress_dense_model(ms_ft, conv_s, sparsity=0.5, bit_width=4)
        records.append(_package_and_verify("B1_conv1d_s8_p50_4bit", "B1", "pde_burgers_1d", seed, rs.to(device), gbs, decs, bds, probe_p, pde.evaluate(rs.to(device)), time.perf_counter() - t0, device))

        t0 = time.perf_counter()
        torch.manual_seed(9100 + seed)
        m1 = build_target_model(conv_m).to(device)
        _train_loop_generic(m1, pde_loss, steps=500, lr=4e-3, weight_decay=1e-4, device=device)
        r1, gb1, dec1, bd1 = compress_dense_model(m1, conv_m, sparsity=0.0, bit_width=6)
        records.append(_package_and_verify("B1_conv1d_m16_p0_6bit", "B1", "pde_burgers_1d", seed, r1.to(device), gb1, dec1, bd1, probe_p, pde.evaluate(r1.to(device)), time.perf_counter() - t0, device))

        t0 = time.perf_counter()
        torch.manual_seed(9300 + seed)
        m3 = ZadorGNetModel(conv_m, code_dim=6, g_hidden=16, code_mode="binary_index").to(device)
        _train_loop_generic(m3, pde_loss, steps=500, lr=8e-3, weight_decay=1e-4, device=device, qat_bits=6)
        r3, gb3, dec3, bd3 = m3.export_compressed(bit_width=6)
        records.append(_package_and_verify("B3_zador_binary_6bit", "B3", "pde_burgers_1d", seed, r3.to(device), gb3, dec3, bd3, probe_p, pde.evaluate(r3.to(device)), time.perf_counter() - t0, device))

    return records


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

    # 1. Load existing seeds [0,1,2] for targeted envelope models from IMMUTABLE baseline_pareto_full.json
    base_path = HARNESS_DIR / "baseline_pareto_full.json"
    base_data = json.loads(base_path.read_text(encoding="utf-8"))
    carried_records = [
        r for r in base_data["full_records"]
        if r["method"] in ENVELOPE_TARGETS.get(r["task"], set())
    ]

    # 2. Run new FNO-1D 5-seed sweep + extra seeds [3,4] for envelope models
    fno_records = run_fno1d_5seed(device, seeds=(0, 1, 2, 3, 4))
    extra_records = run_envelope_extra_seeds(device, extra_seeds=(3, 4))

    sync_device(device)
    wall_sec = time.perf_counter() - t0

    all_envelope_records = carried_records + extra_records
    all_records = fno_records + all_envelope_records

    agg_fno = aggregate_5seed(fno_records)
    agg_env = aggregate_5seed(all_envelope_records)

    # Assert every single promoted envelope point AND FNO config has exactly 5 seeds [0,1,2,3,4]!
    for row in agg_fno + agg_env:
        assert row["seeds"] == [0, 1, 2, 3, 4], f"Seed mismatch for {row['task']} {row['method']}: {row['seeds']}"
        assert row["all_passed"] and row["all_cross_process_deterministic"], f"Audit failed for {row}"

    payload = {
        "status": "PASS",
        "device": str(device),
        "seeds": [0, 1, 2, 3, 4],
        "source_base_immutable": "harness/baseline_pareto_full.json",
        "n_new_models_run": len(fno_records) + len(extra_records),
        "n_carried_models": len(carried_records),
        "n_total_records": len(all_records),
        "n_fno_configs": len(agg_fno),
        "n_envelope_points": len(agg_env),
        "all_clean_room_passed": all(r["accounting"]["passed"] for r in all_records),
        "all_cross_process_deterministic": all(r["accounting"]["cross_process_deterministic"] is True for r in all_records),
        "max_forward_abs_err_global": max(float(r["accounting"]["max_forward_abs_err"]) for r in all_records),
        "new_runs_wall_sec": round(wall_sec, 3),
        "peak_memory_mb": _peak_mem_mb(device),
        "fno1d_aggregated": agg_fno,
        "envelope_5seed_aggregated": agg_env,
        "new_records": fno_records + extra_records,
        "all_5seed_records": all_records,
    }

    out_path = HARNESS_DIR / "baseline_5seed_and_fno.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        k: v for k, v in payload.items()
        if k not in ("new_records", "all_5seed_records")
    }, indent=2))


if __name__ == "__main__":
    main()
