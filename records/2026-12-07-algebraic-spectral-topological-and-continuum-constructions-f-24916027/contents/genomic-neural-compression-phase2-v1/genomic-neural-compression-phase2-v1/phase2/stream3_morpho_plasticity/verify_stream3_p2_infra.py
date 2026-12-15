#!/usr/bin/env python3
"""Stream 3 End-to-End Integration & Verification against Phase 2 Shared Infrastructure.

Exercises ALL three Stream 3 hypotheses (`H-Morph-1`, `H-Morph-2`, `H-Morph-3`) through:
  - `phase2.infra.account_p2_model` (`GMDL02`, dual AST, `ComputeLedger`, subprocess `PYTHONHASHSEED=0 vs 42`)
  - `phase2.infra.account_p2_learning_rule` (`GMDL02`, dual AST, `ComputeLedger`, subprocess determinism)
  - `phase2.infra.WidthScalingHarness` (odd/prime widths + downscaling + effective rank + deep L=2,4,8 stability)
  - `phase2.infra.HeldOutAdaptationSuite(split="held_out_test")` (zero-leakage 4-task suite + all causal ablations)
  - Compact `< 4 kb` Doubly-Continuum 2D-Spatial-Fourier x 1D-Neuron-Fourier Vision SC-MIO (width + spatial resolution transfer)
"""
from __future__ import annotations

import json
import lzma
import math
import os
import struct
import sys
import time
import zlib
from pathlib import Path
from typing import Any

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

ROOT = Path(__file__).resolve().parents[2]  # campaign root
OUT_DIR = ROOT / "phase2" / "stream3_morpho_plasticity"
RES_DIR = OUT_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(OUT_DIR))

os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

from harness.bit_accounting import audit_decoder_source
from harness.tasks import BatchedControlEnv, load_vision_task
from verify.test_bit_accounting_tamper import audit_decoder_ast
from phase2.infra import (
    CapabilityTag,
    ComputeLedger,
    HeldOutAdaptationSuite,
    MarginalBitBreakdown,
    MultiscaleFunctionBenchmark,
    WidthScalingHarness,
    account_p2_learning_rule,
    account_p2_model,
    check_reference_env,
)
import decoder_scmio_compact as d_sc2
import decoder_pc_learner as d_pc2
import decoder_fw_delta as d_fw2
import decoder_wm_delta as d_wm2
import decoder_hamiltonian as d_hm1
import decoder_hamiltonian_module as d_hm2

DEVICE = torch.device("mps" if torch.backends.mps.is_available() else "cpu")


def sync_dev() -> None:
    if DEVICE.type == "mps":
        torch.mps.synchronize()


def effective_rank(W: torch.Tensor) -> float:
    s = torch.linalg.svdvals(W.detach().cpu().double())
    s = s[s > 1e-12]
    if s.numel() == 0:
        return 0.0
    p = s / s.sum()
    ent = float(-(p * torch.log(p)).sum().item())
    return round(math.exp(ent), 4)


# =============================================================================
# PART A: H-MORPH-1 COMPACT DOUBLY-CONTINUUM SC-MIO + PHASE 2 INFRA AUDIT
# =============================================================================

def _pack_u(q_ints: torch.Tensor, bits: int) -> bytes:
    if bits == 0:
        return b""
    vals = q_ints.detach().cpu().to(torch.int64).reshape(-1).tolist()
    out = bytearray()
    acc = 0
    nb = 0
    mask = (1 << bits) - 1
    for v in vals:
        acc = (acc << bits) | (int(v) & mask)
        nb += bits
        while nb >= 8:
            nb -= 8
            out.append((acc >> nb) & 0xFF)
    if nb > 0:
        out.append((acc << (8 - nb)) & 0xFF)
    return bytes(out)


def _quant_pack_tensor(t: torch.Tensor, bits: int) -> bytes:
    flat = t.detach().cpu().float().reshape(-1)
    qmax = (1 << (bits - 1)) - 1
    sc = float(flat.abs().max().item())
    sc_f16 = float(np.float16(max(sc, 1e-6)))
    if bits == 0:
        return struct.pack(">e", 0.0)
    q = torch.round(flat / (sc_f16 / max(1, qmax))).clamp(-qmax, qmax).to(torch.int64) + qmax
    return struct.pack(">e", sc_f16) + _pack_u(q, bits)


def _ste_quant(t: torch.Tensor, bits: int) -> torch.Tensor:
    if bits <= 0:
        return t
    qmax = (1 << (bits - 1)) - 1
    sc = t.detach().abs().max().clamp(min=1e-6)
    step = sc / float(qmax)
    tq = torch.round(t / step).clamp(-qmax, qmax) * step
    return t + (tq - t).detach()


class TrainableCompactSCMIO(nn.Module):
    """Differentiable SC-MIO (standard MLP or Doubly-Continuum 2D-Fourier Vision) with STE QAT."""

    def __init__(
        self,
        din: int,
        dout: int,
        H_train: int,
        B: int,
        n_hid: int = 2,
        aid: int = 2,
        kind: int = 0,
        Bi: int = 0,
        qbits: int = 4,
    ) -> None:
        super().__init__()
        self.din, self.dout, self.H_train = int(din), int(dout), int(H_train)
        self.B, self.n_hid, self.aid = int(B), int(n_hid), int(aid)
        self.kind, self.Bi, self.qbits = int(kind), int(Bi), int(qbits)
        self.M = 2 * self.B + 1
        self.eff_in = ((2 * self.Bi + 1) ** 2) * self.din if self.kind == 1 else self.din

        # Sobolev damping weights on latent Fourier modes (keeps Zone III smooth!)
        ks = [0] + [k for k in range(1, self.B + 1) for _ in range(2)]
        self.register_buffer("mode_k", torch.tensor(ks, dtype=torch.float32))

        self.A1 = nn.Parameter(torch.randn(self.M, self.eff_in) * (1.0 / math.sqrt(self.eff_in * self.M)))
        self.b1 = nn.Parameter(torch.zeros(self.M))
        self.Ks = nn.ParameterList([
            nn.Parameter(torch.randn(self.M, self.M) * (0.8 / math.sqrt(self.M)))
            for _ in range(self.n_hid - 1)
        ])
        self.bs = nn.ParameterList([nn.Parameter(torch.zeros(self.M)) for _ in range(self.n_hid - 1)])
        self.Ao = nn.Parameter(torch.randn(self.dout, self.M) * (1.0 / math.sqrt(self.M)))
        self.bo = nn.Parameter(torch.zeros(self.dout))

        U, wq = d_sc2._phi1d(self.H_train, self.B)
        self.register_buffer("U", U)
        self.register_buffer("UW", U * wq.unsqueeze(1))

    def _act(self, x: torch.Tensor) -> torch.Tensor:
        if self.aid == 0:
            return torch.relu(x)
        if self.aid == 1:
            return torch.tanh(x)
        if self.aid == 2:
            return F.gelu(x)
        return x * torch.sigmoid(x)

    def sobolev_reg(self, s: float = 2.0) -> torch.Tensor:
        w = (1.0 + self.mode_k.pow(2)).pow(s)
        reg = (w.unsqueeze(1) * self.A1.pow(2)).mean() + (w.unsqueeze(0) * self.Ao.pow(2)).mean()
        for K in self.Ks:
            w2 = w.unsqueeze(1) + w.unsqueeze(0)
            reg = reg + (w2 * K.pow(2)).mean()
        return reg

    def forward(self, x: torch.Tensor, use_ste: bool = True) -> torch.Tensor:
        qb = self.qbits if use_ste else 0
        if self.kind == 1:
            if x.ndim == 2:
                s = math.isqrt(x.shape[1])
                x = x.view(x.shape[0], 1, s, s)
            elif x.ndim == 3:
                x = x.unsqueeze(1)
            R, C = x.shape[-2], x.shape[-1]
            Ur, Uc = d_sc2._phi2d_mat(R, C, self.Bi, x.device)
            x = torch.matmul(Ur.t(), torch.matmul(x, Uc)).flatten(1)
        elif x.ndim > 2:
            x = x.flatten(1)

        A1 = _ste_quant(self.A1, qb)
        b1 = _ste_quant(self.b1, qb)
        W1 = self.U @ A1
        h = self._act(F.linear(x, W1, self.U @ b1))
        for K, b in zip(self.Ks, self.bs):
            Kq = _ste_quant(K, qb)
            bq = _ste_quant(b, qb)
            Wl = self.U @ (Kq @ self.UW.t())
            h = self._act(F.linear(h, Wl, self.U @ bq))
        Ao = _ste_quant(self.Ao, qb)
        bo = _ste_quant(self.bo, qb)
        Wo = Ao @ self.UW.t()
        return F.linear(h, Wo, bo)

    def pack_genome(self) -> bytes:
        hdr = struct.pack(">BBBBBBHHH", self.kind, self.aid, self.B, self.Bi, self.qbits, self.n_hid, self.din, self.dout, self.H_train)
        parts = [hdr, _quant_pack_tensor(self.A1, self.qbits), _quant_pack_tensor(self.b1, self.qbits)]
        for K, b in zip(self.Ks, self.bs):
            parts.append(_quant_pack_tensor(K, self.qbits))
            parts.append(_quant_pack_tensor(b, self.qbits))
        parts.append(_quant_pack_tensor(self.Ao, self.qbits))
        parts.append(_quant_pack_tensor(self.bo, self.qbits))
        raw = b"".join(parts)
        c0 = b"SC20\x00" + raw
        c1 = b"SC20\x01" + zlib.compress(raw, level=9)
        c2 = b"SC20\x02" + lzma.compress(raw, preset=9)
        return min((c0, c1, c2), key=len)


AUDITED_STAGE5A_DECODERS = (
    "decoder_scmio_compact.py",
    "decoder_pc_learner.py",
    "decoder_fw_delta.py",
    "decoder_wm_delta.py",
    "decoder_hamiltonian_module.py",
)


def audit_stream3_standalone_decoders() -> dict[str, Any]:
    """Explicit <= 4,096 B raw disk-size and dual-AST verification for all 5 Stage 5a live GMDL02 decoders.

    Note: `decoder_plasticity.py` is an unaudited spec/metadata stub returning a dict (not a live
    clean-room GMDL02 decoder), and `round2_cross_pollination/decoder_scmio_r2.py` is audited by Stage 5b.
    """
    print("\n=== STAGE 5a DECODER SIZE (<= 4,096 B) & DUAL-AST AUDIT ===")
    summary: dict[str, Any] = {}
    for fname in AUDITED_STAGE5A_DECODERS:
        p = OUT_DIR / fname
        assert p.exists(), f"Missing audited standalone decoder: {p}"
        src = p.read_text(encoding="utf-8")
        raw_b = len(src.encode("utf-8"))
        assert raw_b <= 4096, f"{fname} exceeds 4,096 B raw disk limit: {raw_b} B"
        r_ba = audit_decoder_source(src)
        r_tm = audit_decoder_ast(src)
        assert r_ba["passed"] and r_tm.passed, f"{fname} failed dual AST: {r_ba['violations']} | {r_tm.issues}"
        summary[fname] = {
            "raw_bytes": raw_b,
            "coded_bits": r_ba["decoder_code_bits"],
            "dual_ast_passed": True,
        }
        print(f"  [OK] {fname:32s}: {raw_b:4d} B (<=4096), coded={r_ba['decoder_code_bits']} b, dual_ast=True")
    return summary


def run_hmorph1_p2_infra() -> dict[str, Any]:
    print("\n=== PART A: H-MORPH-1 COMPACT DOUBLY-CONTINUUM SC-MIO + PHASE 2 INFRA ===")
    dec_src = (OUT_DIR / "decoder_scmio_compact.py").read_text(encoding="utf-8")
    out: dict[str, Any] = {}

    # ------------------------------------------------------------------
    # A0: Exact SC-MIO Nyquist Cliff Verification (B=8, H_crit = 2B+1 = 17)
    # ------------------------------------------------------------------
    nyq: dict[str, float] = {}
    for H_nyq in (16, 17, 31, 32):
        U_n, wq_n = d_sc2._phi1d(H_nyq, 8)
        G_n = (U_n.double().t() * wq_n.double()) @ U_n.double()
        nyq[f"H{H_nyq}_gram_err"] = float((G_n - torch.eye(17, dtype=torch.float64)).abs().max().item())
    assert nyq["H16_gram_err"] >= 0.99, f"Expected super-Nyquist aliasing at H=16: {nyq}"
    assert nyq["H17_gram_err"] < 1e-5, f"Expected exact orthogonality at prime H=17: {nyq}"
    assert nyq["H31_gram_err"] < 1e-5 and nyq["H32_gram_err"] < 1e-5, f"Sub-Nyquist orthogonality broken: {nyq}"
    out["A0_nyquist_cliff_B8"] = nyq
    print(f"  [A0] Nyquist Cliff (B=8, H_crit=17): H16={nyq['H16_gram_err']:.3e} -> H17={nyq['H17_gram_err']:.3e}, H31={nyq['H31_gram_err']:.3e}")

    # ------------------------------------------------------------------
    # A1: Deep-stack (L=2, 4, 8) + Odd/Prime Width + Effective Rank Test
    # ------------------------------------------------------------------
    print("  [A1] Deep-stack (L=2,4,8) & odd/prime width + effective rank stress test...")
    widths_stress = (16, 17, 23, 31, 32, 33, 47, 64, 65, 127, 128, 129, 256, 512)
    deep_res: dict[str, Any] = {}
    g_cpu = torch.Generator(device="cpu").manual_seed(2026)
    x_probe = torch.randn((128, 8), generator=g_cpu)
    for depth in (2, 4, 8):
        torch.manual_seed(100 + depth)
        B = 5
        M = 2 * B + 1
        # Build deterministic Zone III Sobolev-damped SC-MIO genome of depth L
        m = TrainableCompactSCMIO(din=8, dout=4, H_train=32, B=B, n_hid=depth, aid=2, kind=0, Bi=0, qbits=6)
        with torch.no_grad():
            damp = (1.0 + (m.mode_k / 3.0).pow(2)).pow(-0.5)
            m.A1.mul_(damp.unsqueeze(1))
            for K in m.Ks:
                # Scale kernel spectral norm ~2.15 to maintain true O(1) RMS across depth L=2,4,8 under GELU (GELU'(0)=0.5)
                K.mul_(damp.unsqueeze(1) * damp.unsqueeze(0))
                sv = torch.linalg.svdvals(K)[0].clamp(min=1e-6)
                K.mul_(2.15 / sv)
            m.Ao.mul_(damp.unsqueeze(0))
        gb = m.pack_genome()
        ref_net = d_sc2.reconstruct(gb, device="cpu", override_width=512)
        with torch.no_grad():
            y_ref = ref_net(x_probe)
            ref_norm = float(y_ref.pow(2).sum().sqrt().item()) + 1e-12
        by_w = {}
        for w in widths_stress:
            net_w = d_sc2.reconstruct(gb, device="cpu", override_width=w)
            with torch.no_grad():
                yw = net_w(x_probe)
                drift = float((yw - y_ref).pow(2).sum().sqrt().item()) / ref_norm
                out_rms = float(yw.pow(2).mean().sqrt().item())
            er_hid = effective_rank(net_w.ls[1].weight)
            by_w[f"H{w}"] = {"drift_vs_H512": round(drift, 7), "out_rms": round(out_rms, 5), "erank_W2": er_hid}
        # Compare against naive UNSCALED (missing 1/H quadrature weight) at H=512
        net_512 = d_sc2.reconstruct(gb, device="cpu", override_width=512)
        with torch.no_grad():
            for li in range(1, len(net_512.ls)):
                net_512.ls[li].weight.mul_(512.0)  # remove 1/H quadrature factor
            y_unscaled = net_512(x_probe)
            unscaled_rms = float(y_unscaled.pow(2).mean().sqrt().item())
        deep_res[f"L{depth}"] = {
            "genome_bits": len(gb) * 8,
            "by_width": by_w,
            "max_drift_H31_to_H512": max(by_w[f"H{w}"]["drift_vs_H512"] for w in widths_stress if w >= 31),
            "erank_at_H32": by_w["H32"]["erank_W2"],
            "erank_at_H512": by_w["H512"]["erank_W2"],
            "naive_unscaled_H512_rms": round(unscaled_rms, 4) if math.isfinite(unscaled_rms) else "inf",
        }
        assert deep_res[f"L{depth}"]["max_drift_H31_to_H512"] < 0.02, f"A1 L={depth} drift too high: {deep_res[f'L{depth}']}"
        assert abs(by_w["H32"]["erank_W2"] - by_w["H512"]["erank_W2"]) < 1e-2 and by_w["H512"]["erank_W2"] > 7.5, (
            f"A1 L={depth} erank invariance failed: {by_w['H32']['erank_W2']} vs {by_w['H512']['erank_W2']}"
        )
        assert (not math.isfinite(unscaled_rms)) or unscaled_rms > 1e3, f"Expected naive unscaled explosion at L={depth}: {unscaled_rms}"
        print(
            f"    L={depth}: max_drift(H>=31)={deep_res[f'L{depth}']['max_drift_H31_to_H512']:.2e} "
            f"erank(H32->512)={by_w['H32']['erank_W2']:.2f}->{by_w['H512']['erank_W2']:.2f} "
            f"rms@512={by_w['H512']['out_rms']:.4f} vs naive_unscaled={deep_res[f'L{depth}']['naive_unscaled_H512_rms']}"
        )
    out["A1_deep_odd_prime_erank"] = deep_res

    # ------------------------------------------------------------------
    # A2: Chebyshev-Sobolev MultiscaleFunctionBenchmark + WidthScalingHarness + GMDL02
    # ------------------------------------------------------------------
    print("  [A2] MultiscaleFunctionBenchmark('chebyshev_sobolev') + WidthScalingHarness + GMDL02...")
    bench_cheb = MultiscaleFunctionBenchmark("chebyshev_sobolev", device=DEVICE, seed=42)
    torch.manual_seed(0)
    m_cheb = TrainableCompactSCMIO(din=1, dout=1, H_train=32, B=5, n_hid=2, aid=2, kind=0, Bi=0, qbits=5).to(DEVICE)
    opt = torch.optim.Adam(m_cheb.parameters(), lr=8e-3)
    t0 = time.perf_counter()
    steps_cheb = 1200
    bs_cheb = 256
    for st in range(steps_cheb):
        xb, yb = bench_cheb.sample_batch(bs_cheb)
        opt.zero_grad(set_to_none=True)
        pred = m_cheb(xb, use_ste=(st >= 300))
        loss = F.mse_loss(pred, yb) + 5e-4 * m_cheb.sobolev_reg(1.5)
        loss.backward()
        opt.step()
    sync_dev()
    wall_cheb = time.perf_counter() - t0
    gb_cheb = m_cheb.pack_genome()

    w_harness = WidthScalingHarness(widths=(16, 17, 23, 31, 32, 33, 47, 64, 65, 127, 129, 256, 512), train_width=32)
    cheb_ws = w_harness.evaluate_width_transfer(
        unfold_fn=lambda w: d_sc2.reconstruct(gb_cheb, device=str(DEVICE), override_width=w),
        eval_fn=lambda mod: bench_cheb.evaluate(mod),
        probe_x=bench_cheb.test_x[:256],
        primary_metric="id_rel_l2",
        higher_is_better=False,
        collapse_rel_tol=0.10,
    )
    ref_cheb = d_sc2.reconstruct(gb_cheb, device="cpu")
    flops_cheb = float(steps_cheb * bs_cheb * 6 * (32 + 32 * 32 + 32))
    rep_cheb = account_p2_model(
        method_name="H_Morph_1_SCMIO_ChebSobolev",
        task_name="multiscale_chebyshev_sobolev",
        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
        decoder_source=dec_src,
        genome_bytes=gb_cheb,
        reference_model=ref_cheb,
        probe_inputs=bench_cheb.test_x[:32].cpu(),
        compute_ledger=ComputeLedger(
            train_steps=steps_cheb,
            train_flops_est=flops_cheb,
            search_candidates_evaluated=1,
            train_wall_sec=round(wall_cheb, 3),
        ),
        marginal_breakdown=MarginalBitBreakdown(
            precision_bits=8,
            architecture_bits=88,
            constants_bits=max(0, len(gb_cheb) * 8 - 96),
        ),
        verify_subprocess=True,
    )
    assert rep_cheb.passed and rep_cheb.cross_process_deterministic, rep_cheb.errors
    assert rep_cheb.max_weight_abs_err == 0.0 and rep_cheb.max_forward_abs_err == 0.0
    assert cheb_ws["no_collapse"], f"Cheb width transfer collapsed: {cheb_ws}"
    assert cheb_ws["metrics_by_width"]["H32"]["id_rel_l2"] < 0.05 and cheb_ws["metrics_by_width"]["H512"]["id_rel_l2"] < 0.05, (
        f"A2 Cheb rel_l2 regression: {cheb_ws['metrics_by_width']['H512']}"
    )
    assert cheb_ws["empirical_quadrature_rate_alpha"] > 2.0, f"A2 Cheb alpha_hat too low: {cheb_ws['empirical_quadrature_rate_alpha']}"
    print(
        f"    Cheb-Sobolev: marginal={rep_cheb.marginal_genome_total_bits}b, "
        f"id_relL2 H32={cheb_ws['metrics_by_width']['H32']['id_rel_l2']:.4f} -> "
        f"H512={cheb_ws['metrics_by_width']['H512']['id_rel_l2']:.4f}, "
        f"alpha_hat={cheb_ws['empirical_quadrature_rate_alpha']}, GMDL02_pass={rep_cheb.passed}"
    )
    out["A2_chebyshev_sobolev"] = {
        "width_scaling": cheb_ws,
        "p2_accounting": rep_cheb.to_dict(),
    }

    # ------------------------------------------------------------------
    # A3: Compact Doubly-Continuum 2D-Fourier Vision SC-MIO (MNIST + FMNIST, 3 seeds)
    # ------------------------------------------------------------------
    print("  [A3] Compact Doubly-Continuum 2D-Fourier Vision SC-MIO (MNIST & FMNIST, 3 seeds)...")
    vis_res: dict[str, Any] = {}
    for ds in ("mnist", "fmnist"):
        vtask = load_vision_task(ds, device=DEVICE, seed=42)
        ds_out: dict[str, Any] = {}
        for Bi, B, qbits, tag in [(3, 5, 4, "Bi3_B5_4b_compact"), (4, 5, 4, "Bi4_B5_4b_mid")]:
            seed_runs = []
            rep_last = None
            ws_last = None
            for sd in (0, 1, 2):
                torch.manual_seed(sd)
                net = TrainableCompactSCMIO(din=1, dout=10, H_train=32, B=B, n_hid=2, aid=2, kind=1, Bi=Bi, qbits=qbits).to(DEVICE)
                opt = torch.optim.AdamW(net.parameters(), lr=6e-3, weight_decay=1e-4)
                sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=1000)
                t0 = time.perf_counter()
                n_steps = 1000
                bs = 256
                N_tr = vtask.train_x.shape[0]
                for st in range(n_steps):
                    idx = torch.randint(0, N_tr, (bs,), device=DEVICE)
                    xb, yb = vtask.train_x[idx], vtask.train_y[idx]
                    opt.zero_grad(set_to_none=True)
                    logits = net(xb, use_ste=(st >= 250))
                    loss = F.cross_entropy(logits, yb) + 2e-4 * net.sobolev_reg(1.0)
                    loss.backward()
                    opt.step()
                    sched.step()
                sync_dev()
                wall = time.perf_counter() - t0
                gb = net.pack_genome()

                def _eval_vis(mod: nn.Module) -> dict[str, float]:
                    ev = vtask.evaluate(mod)
                    with torch.no_grad():
                        # Zero-shot spatial upsampling 28x28 -> 56x56 (0 extra bits!)
                        x56 = F.interpolate(vtask.test_x[:2000], size=(56, 56), mode="bilinear", align_corners=False)
                        acc_56 = float((mod(x56).argmax(-1) == vtask.test_y[:2000]).float().mean().item())
                    return {"id_acc": round(ev["id_acc"], 5), "ood_acc": round(ev["ood_mean_acc"], 5), "res56_acc": round(acc_56, 5)}

                ws = w_harness.evaluate_width_transfer(
                    unfold_fn=lambda w: d_sc2.reconstruct(gb, device=str(DEVICE), override_width=w),
                    eval_fn=_eval_vis,
                    probe_x=vtask.test_x[:256],
                    primary_metric="id_acc",
                    higher_is_better=True,
                    collapse_rel_tol=0.05,
                )
                assert ws["no_collapse"], f"Vision compact SC-MIO collapsed on {ds} {tag} seed {sd}"
                net32 = d_sc2.reconstruct(gb, device="cpu", override_width=32)
                net512 = d_sc2.reconstruct(gb, device="cpu", override_width=512)
                er32 = effective_rank(net32.ls[1].weight)
                er512 = effective_rank(net512.ls[1].weight)
                seed_runs.append({
                    "seed": sd,
                    "genome_bits": len(gb) * 8,
                    "H32_id": ws["metrics_by_width"]["H32"]["id_acc"],
                    "H31_id": ws["metrics_by_width"]["H31"]["id_acc"],
                    "H127_id": ws["metrics_by_width"]["H127"]["id_acc"],
                    "H512_id": ws["metrics_by_width"]["H512"]["id_acc"],
                    "H512_ood": ws["metrics_by_width"]["H512"]["ood_acc"],
                    "H32_res56": ws["metrics_by_width"]["H32"]["res56_acc"],
                    "H512_res56": ws["metrics_by_width"]["H512"]["res56_acc"],
                    "erank_H32": er32,
                    "erank_H512": er512,
                    "alpha_hat": ws["empirical_quadrature_rate_alpha"],
                })
                if sd == 0:
                    ws_last = ws
                    eff_in = (2 * Bi + 1) ** 2
                    flops_v = float(n_steps * bs * 6 * (eff_in * 32 + 32 * 32 + 32 * 10))
                    rep_last = account_p2_model(
                        method_name=f"H_Morph_1_SCMIO_2DFourier_{tag}",
                        task_name=f"vision_{ds}",
                        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                        decoder_source=dec_src,
                        genome_bytes=gb,
                        reference_model=net32,
                        probe_inputs=vtask.test_x[:16].cpu(),
                        compute_ledger=ComputeLedger(
                            train_steps=n_steps,
                            train_flops_est=flops_v,
                            search_candidates_evaluated=1,
                            train_wall_sec=round(wall, 3),
                        ),
                        marginal_breakdown=MarginalBitBreakdown(
                            precision_bits=8,
                            architecture_bits=88,
                            constants_bits=max(0, len(gb) * 8 - 96),
                        ),
                        verify_subprocess=True,
                    )
                    assert rep_last.passed and rep_last.cross_process_deterministic, rep_last.errors
                    assert rep_last.max_weight_abs_err == 0.0 and rep_last.max_forward_abs_err == 0.0

            def _ms(k: str) -> dict[str, float]:
                vals = [r[k] for r in seed_runs]
                return {"mean": round(float(np.mean(vals)), 5), "std": round(float(np.std(vals, ddof=1)), 5)}

            ds_out[tag] = {
                "n_seeds": len(seed_runs),
                "genome_bits_mean": round(float(np.mean([r["genome_bits"] for r in seed_runs])), 1),
                "H32_id": _ms("H32_id"),
                "H31_id": _ms("H31_id"),
                "H127_id": _ms("H127_id"),
                "H512_id": _ms("H512_id"),
                "H512_ood": _ms("H512_ood"),
                "H32_res56": _ms("H32_res56"),
                "H512_res56": _ms("H512_res56"),
                "erank_H32_mean": round(float(np.mean([r["erank_H32"] for r in seed_runs])), 3),
                "erank_H512_mean": round(float(np.mean([r["erank_H512"] for r in seed_runs])), 3),
                "alpha_hat_mean": round(float(np.mean([r["alpha_hat"] for r in seed_runs])), 3),
                "seed0_width_scaling": ws_last,
                "seed0_p2_accounting": rep_last.to_dict() if rep_last else None,
            }
            min_id = (0.87 if Bi == 3 else 0.89) if ds == "mnist" else (0.75 if Bi == 3 else 0.77)
            min_r56 = (0.84 if Bi == 3 else 0.86) if ds == "mnist" else (0.75 if Bi == 3 else 0.77)
            assert ds_out[tag]["H512_id"]["mean"] >= min_id, f"A3 {ds} {tag} H512_id too low: {ds_out[tag]['H512_id']}"
            assert ds_out[tag]["H512_res56"]["mean"] >= min_r56, f"A3 {ds} {tag} res56 too low: {ds_out[tag]['H512_res56']}"
            assert abs(ds_out[tag]["H32_id"]["mean"] - ds_out[tag]["H512_id"]["mean"]) < 0.005, f"A3 {ds} {tag} width drift exceeded 0.5 pp"
            assert abs(ds_out[tag]["erank_H32_mean"] - ds_out[tag]["erank_H512_mean"]) < 0.01, f"A3 {ds} {tag} erank drift"
            print(
                f"    {ds} {tag}: bits={ds_out[tag]['genome_bits_mean']:.0f}b, "
                f"H32={ds_out[tag]['H32_id']['mean']*100:.2f}% -> H512={ds_out[tag]['H512_id']['mean']*100:.2f}% "
                f"(res56={ds_out[tag]['H512_res56']['mean']*100:.2f}%), "
                f"erank={ds_out[tag]['erank_H32_mean']:.2f}->{ds_out[tag]['erank_H512_mean']:.2f}, GMDL02_pass={rep_last.passed}"
            )
        vis_res[ds] = ds_out
    out["A3_compact_2d_vision_scmio"] = vis_res

    # ------------------------------------------------------------------
    # A4: Pendulum Control 1 kb Zone III SC-MIO (EMA-SHAC) + WidthScalingHarness + GMDL02
    # ------------------------------------------------------------------
    print("  [A4] Pendulum Control SC-MIO (EMA-SHAC) + WidthScalingHarness + GMDL02...")
    import copy
    ctrl = BatchedControlEnv("pendulum", device="cpu")
    torch.manual_seed(6100 + 5)
    m_pend = TrainableCompactSCMIO(din=3, dout=1, H_train=32, B=5, n_hid=2, aid=1, kind=0, Bi=0, qbits=4)
    critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1))
    tc = copy.deepcopy(critic)
    opt_pi = torch.optim.Adam(m_pend.parameters(), lr=1.5e-2)
    opt_v = torch.optim.Adam(critic.parameters(), lr=3e-3)
    dt_env, gamma, horizon, bs_p, steps_p = 0.05, 0.98, 12, 256, 360
    t0 = time.perf_counter()
    for st in range(steps_p):
        th = torch.rand(bs_p) * (2.0 * math.pi) - math.pi
        thdot = torch.rand(bs_p) * 14.0 - 7.0
        opt_pi.zero_grad(set_to_none=True)
        obs_buf, rew_buf = [], []
        disc = 1.0
        obj = torch.zeros(bs_p)
        for _ in range(horizon):
            obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
            obs_buf.append(obs.detach())
            u = 2.0 * torch.tanh(m_pend(obs, use_ste=(st >= 270)).squeeze(-1))
            th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            r = -(th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u)
            rew_buf.append(r.detach())
            obj = obj + disc * r
            disc *= gamma
            thdot = (thdot + (15.0 * torch.sin(th) + 3.0 * u) * dt_env).clamp(-8.0, 8.0)
            th = th + thdot * dt_env
        last_obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
        if st >= 30:
            v_end = tc(last_obs).squeeze(-1)
            (-(obj + disc * v_end).mean() + 2e-4 * m_pend.sobolev_reg(1.0)).backward()
            torch.nn.utils.clip_grad_norm_(m_pend.parameters(), 2.0)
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
    wall_p = time.perf_counter() - t0
    gb_pend = m_pend.pack_genome()

    g_c = torch.Generator(device="cpu").manual_seed(42)
    th_p = torch.rand(256, generator=g_c) * (2.0 * math.pi) - math.pi
    td_p = torch.rand(256, generator=g_c) * 12.0 - 6.0
    obs_probe = torch.stack([torch.cos(th_p), torch.sin(th_p), td_p], dim=-1)

    pend_ws = w_harness.evaluate_width_transfer(
        unfold_fn=lambda w: d_sc2.reconstruct(gb_pend, device="cpu", override_width=w),
        eval_fn=lambda mod: ctrl.evaluate(mod, batch_size=512, seed=100),
        probe_x=obs_probe,
        primary_metric="id_return",
        higher_is_better=True,
        collapse_rel_tol=0.10,
    )
    ref_pend = d_sc2.reconstruct(gb_pend, device="cpu")
    rep_pend = account_p2_model(
        method_name="H_Morph_1_SCMIO_Pendulum",
        task_name="control_pendulum",
        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
        decoder_source=dec_src,
        genome_bytes=gb_pend,
        reference_model=ref_pend,
        probe_inputs=obs_probe[:32],
        compute_ledger=ComputeLedger(
            train_steps=steps_p,
            train_flops_est=float(steps_p * horizon * bs_p * 6 * (3 * 32 + 32 * 32 + 32)),
            search_candidates_evaluated=1,
            train_wall_sec=round(wall_p, 3),
        ),
        marginal_breakdown=MarginalBitBreakdown(
            precision_bits=8,
            architecture_bits=88,
            constants_bits=max(0, len(gb_pend) * 8 - 96),
        ),
        verify_subprocess=True,
    )
    assert rep_pend.passed and rep_pend.cross_process_deterministic, rep_pend.errors
    assert rep_pend.max_weight_abs_err == 0.0 and rep_pend.max_forward_abs_err == 0.0
    assert pend_ws["no_collapse"], f"Pendulum width scaling collapsed: {pend_ws}"
    p_h32 = pend_ws["metrics_by_width"]["H32"]["id_return"]
    p_h512 = pend_ws["metrics_by_width"]["H512"]["id_return"]
    p_ood = pend_ws["metrics_by_width"]["H512"]["ood_mean_return"]
    assert p_h32 > -280.0 and p_h512 > -280.0 and p_ood > -290.0 and abs(p_h32 - p_h512) < 5.0, (
        f"A4 Pendulum SC-MIO score assertion failed: H32={p_h32}, H512={p_h512}, OOD={p_ood}"
    )
    print(
        f"    Pendulum: marginal={rep_pend.marginal_genome_total_bits}b, "
        f"H32={pend_ws['metrics_by_width']['H32']['id_return']:.1f} -> "
        f"H512={pend_ws['metrics_by_width']['H512']['id_return']:.1f} "
        f"(OOD={pend_ws['metrics_by_width']['H512']['ood_mean_return']:.1f}), "
        f"alpha_hat={pend_ws['empirical_quadrature_rate_alpha']}, GMDL02_pass={rep_pend.passed}"
    )
    out["A4_pendulum_scmio"] = {
        "width_scaling": pend_ws,
        "p2_accounting": rep_pend.to_dict(),
    }
    return out


# =============================================================================
# PART B: H-MORPH-2 ZERO-LEAKAGE HELD-OUT ADAPTATION SUITE + GMDL02 AUDIT
# Three pure single-principle <= 4 KiB decoders (zero task concatenation, zero ODE physics!)
# =============================================================================

def pack_pc2_genome(mode: int, hid: int, steps: int, relax: int, e1: float, e2: float, lam: float, alpha: float, sc2: float) -> bytes:
    return b"PC20" + struct.pack(">BHHB5e", mode, hid, steps, relax, e1, e2, lam, alpha, sc2)

def pack_fw2_genome(mode: int, steps: int, e_seq: float, e_ep: float, inh: float) -> bytes:
    return b"FW20" + struct.pack(">BH3e", mode, steps, e_seq, e_ep, inh)

def pack_wm2_genome(mode: int, steps: int, horizon: int, eta: float, lam: float, gamma: float, gain: float) -> bytes:
    return b"WM20" + struct.pack(">BHB4e", mode, steps, horizon, eta, lam, gamma, gain)


def run_hmorph2_p2_infra() -> dict[str, Any]:
    print("\n=== PART B: H-MORPH-2 OFFICIAL ZERO-LEAKAGE HELD-OUT ADAPTATION SUITE + GMDL02 ===")
    dec_pc_src = (OUT_DIR / "decoder_pc_learner.py").read_text(encoding="utf-8")
    dec_fw_src = (OUT_DIR / "decoder_fw_delta.py").read_text(encoding="utf-8")
    dec_wm_src = (OUT_DIR / "decoder_wm_delta.py").read_text(encoding="utf-8")
    out: dict[str, Any] = {}

    # 1. Meta-train hyperparameter selection STRICTLY on split="meta_train" (NEVER touching held_out_test!)
    print("  [B0] Selecting plasticity step sizes strictly on split='meta_train' (K=4, zero leakage)...")
    mt_vis = HeldOutAdaptationSuite("vision_permuted_rotated", split="meta_train", n_episodes=8, vision_dataset="mnist", device=DEVICE)
    best_v_cfg, best_v_sc = None, -1e9
    v_cands = [
        (128, 80, 6, 0.008, 0.025, 0.002, 0.20, 0.20),
        (128, 100, 8, 0.012, 0.040, 0.002, 0.20, 0.20),
        (192, 100, 8, 0.010, 0.030, 0.002, 0.20, 0.18),
        (256, 120, 8, 0.008, 0.020, 0.002, 0.20, 0.15),
    ]
    for cfg in v_cands:
        sc = mt_vis.evaluate_adaptation(d_pc2.reconstruct(pack_pc2_genome(0, *cfg)))["mean"]
        if sc > best_v_sc:
            best_v_sc, best_v_cfg = sc, cfg
    print(f"    meta_train vision best (K=4): cfg={best_v_cfg}, meta_train_acc={best_v_sc*100:.2f}%")

    mt_reg = HeldOutAdaptationSuite("nonlinear_regression", split="meta_train", n_episodes=12, device=DEVICE)
    best_r_cfg, best_r_sc = None, -1e9
    r_cands = [
        (64, 50, 8, 0.02, 0.08, 0.002, 0.20, 0.25),
        (64, 80, 8, 0.03, 0.10, 0.002, 0.20, 0.25),
        (96, 80, 8, 0.02, 0.06, 0.003, 0.18, 0.20),
        (96, 120, 10, 0.02, 0.05, 0.002, 0.18, 0.20),
    ]
    for cfg in r_cands:
        sc = mt_reg.evaluate_adaptation(d_pc2.reconstruct(pack_pc2_genome(0, *cfg)))["mean"]
        if sc > best_r_sc:
            best_r_sc, best_r_cfg = sc, cfg
    print(f"    meta_train regression best (K=4): cfg={best_r_cfg}, meta_train_r2={best_r_sc:.4f}")

    # Select physics-free world-model planning horizon strictly on split="meta_train" (K=4, zero leakage!)
    mt_ctrl = HeldOutAdaptationSuite("control_inverted_perturbed", split="meta_train", n_episodes=8, k_support=32, device="cpu")
    best_c_cfg, best_c_sc = None, -1e9
    c_cands = [
        (120, 10, 0.25, 0.001, 0.95, 3.0),
        (140, 12, 0.25, 0.001, 0.95, 3.0),
        (150, 14, 0.25, 0.001, 0.96, 3.0),
        (160, 16, 0.25, 0.001, 0.96, 3.0),
    ]
    for cfg in c_cands:
        sc = mt_ctrl.evaluate_adaptation(d_wm2.reconstruct(pack_wm2_genome(0, *cfg)))["mean"]
        if sc > best_c_sc:
            best_c_sc, best_c_cfg = sc, cfg
    print(f"    meta_train control WM best (K=4): cfg={best_c_cfg}, meta_train_ret={best_c_sc:.1f}")

    # ------------------------------------------------------------------
    # B1: Vision Permuted & Unseen Rotations [45..315 deg] (MNIST & FMNIST, held_out_test)
    # ------------------------------------------------------------------
    print("  [B1] HeldOutAdaptationSuite('vision_permuted_rotated', split='held_out_test')...")
    vis_adapt_res: dict[str, Any] = {}
    for vds in ("mnist", "fmnist"):
        suite = HeldOutAdaptationSuite("vision_permuted_rotated", split="held_out_test", n_episodes=16, k_support=32, k_query=64, vision_dataset=vds, device=DEVICE)
        h, st, rl, e1, e2, lm, bt, ax = best_v_cfg
        variants = {
            "P3_PC_Morph_2Layer": pack_pc2_genome(0, h, st, rl, e1, e2, lm, bt, ax),
            "Ablat_ReadoutOnly_eta1_0": pack_pc2_genome(0, h, st, rl, 0.0, e2, lm, bt, ax),
            "Ablat_SmoothSeed": pack_pc2_genome(1, h, st, rl, e1, e2, lm, bt, ax),
            "Ablat_NoPlasticity": pack_pc2_genome(4, h, st, rl, 0.0, 0.0, 0.0, 0.0, ax),
            "Ablat_SignFlipped": pack_pc2_genome(0, h, st, rl, -e1, -e2, lm, bt, ax),
        }
        v_scores = {}
        for name, gb in variants.items():
            res = suite.evaluate_adaptation(d_pc2.reconstruct(gb))
            v_scores[name] = {"genome_bits": len(gb) * 8, "mean": res["mean"], "std": res["std_ddof1"], "min": res["min"], "max": res["max"]}
        gb_win = variants["P3_PC_Morph_2Layer"]
        ep0_vis = suite.strip_secret_episode_keys(suite.get_episodes()[0])
        ref_fn = d_pc2.reconstruct(gb_win, device="cpu")
        adapt_flops = float(st * 30 * (4 * 784 * h + (4 * rl + 4) * 5 * h))
        rep_v = account_p2_learning_rule(
            method_name=f"H_Morph_2_PC_Morph_{vds}",
            task_name=f"heldout_vision_{vds}",
            capability=CapabilityTag.AUTONOMOUS_ADAPTATION,
            decoder_source=dec_pc_src,
            genome_bytes=gb_win,
            reference_adapt_predict_fn=ref_fn,
            probe_episode=ep0_vis,
            compute_ledger=ComputeLedger(
                train_steps=0,
                search_candidates_evaluated=4,
                adapt_steps=st,
                adapt_examples=int(ep0_vis["support_x"].shape[0]),
                adapt_flops_est=adapt_flops,
                meta_train_steps=4,
                meta_train_flops_est=4.0 * 8.0 * adapt_flops,
            ),
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=80, constants_bits=80),
            n_search_trials=4,
            verify_subprocess=True,
        )
        assert rep_v.passed and rep_v.cross_process_deterministic and rep_v.max_forward_abs_err == 0.0, rep_v.errors
        p3_m = v_scores["P3_PC_Morph_2Layer"]["mean"]
        sm_m = v_scores["Ablat_SmoothSeed"]["mean"]
        np_m = v_scores["Ablat_NoPlasticity"]["mean"]
        sf_m = v_scores["Ablat_SignFlipped"]["mean"]
        min_v_acc = 0.80 if vds == "mnist" else 0.74
        assert p3_m >= min_v_acc, f"B1 {vds} P3_PC_Morph_2Layer below {min_v_acc}: {p3_m}"
        assert p3_m - sm_m >= 0.35, f"B1 {vds} orthogonal vs smooth seed gap too small: {p3_m} vs {sm_m}"
        assert p3_m - np_m >= 0.50 and p3_m - sf_m >= 0.50, f"B1 {vds} plasticity causality failed: {v_scores}"
        vis_adapt_res[vds] = {"variants": v_scores, "p2_accounting": rep_v.to_dict()}
        print(
            f"    {vds} held_out_test (16 eps, [45..315 deg]): "
            f"P3_2Layer={v_scores['P3_PC_Morph_2Layer']['mean']*100:.2f}% "
            f"ReadoutOnly={v_scores['Ablat_ReadoutOnly_eta1_0']['mean']*100:.2f}% "
            f"SmoothSeed={v_scores['Ablat_SmoothSeed']['mean']*100:.2f}% "
            f"NoPlast={v_scores['Ablat_NoPlasticity']['mean']*100:.2f}% "
            f"SignFlip={v_scores['Ablat_SignFlipped']['mean']*100:.2f}% "
            f"(marginal={rep_v.marginal_genome_total_bits}b, GMDL02={rep_v.passed})"
        )
    out["B1_vision_permuted_rotated"] = vis_adapt_res

    # ------------------------------------------------------------------
    # B2: Nonlinear Regression (4D unseen high-frequency functions, held_out_test)
    # ------------------------------------------------------------------
    print("  [B2] HeldOutAdaptationSuite('nonlinear_regression', split='held_out_test')...")
    suite_reg = HeldOutAdaptationSuite("nonlinear_regression", split="held_out_test", n_episodes=16, k_support=32, k_query=64, device=DEVICE)
    h, st, rl, e1, e2, lm, bt, ax = best_r_cfg
    reg_vars = {
        "P3_PC_Morph_2Layer": pack_pc2_genome(0, h, st, rl, e1, e2, lm, bt, ax),
        "Ablat_ReadoutOnly_eta1_0": pack_pc2_genome(0, h, st, rl, 0.0, e2, lm, bt, ax),
        "Ablat_SmoothSeed": pack_pc2_genome(1, h, st, rl, e1, e2, lm, bt, ax),
        "Ablat_NoPlasticity": pack_pc2_genome(4, h, st, rl, 0.0, 0.0, 0.0, 0.0, ax),
        "Ablat_SignFlipped": pack_pc2_genome(0, h, st, rl, -e1, -e2, lm, bt, ax),
    }
    reg_scores = {}
    for name, gb in reg_vars.items():
        res = suite_reg.evaluate_adaptation(d_pc2.reconstruct(gb))
        reg_scores[name] = {"genome_bits": len(gb) * 8, "mean": res["mean"], "std": res["std_ddof1"], "min": res["min"], "max": res["max"]}
    gb_rwin = reg_vars["P3_PC_Morph_2Layer"]
    ep0_r = suite_reg.strip_secret_episode_keys(suite_reg.get_episodes()[0])
    adapt_flops_r = float(st * 32 * (4 * 4 * h + (4 * rl + 4) * h))
    rep_r = account_p2_learning_rule(
        method_name="H_Morph_2_PC_Morph_Regression",
        task_name="heldout_nonlinear_regression",
        capability=CapabilityTag.AUTONOMOUS_ADAPTATION,
        decoder_source=dec_pc_src,
        genome_bytes=gb_rwin,
        reference_adapt_predict_fn=d_pc2.reconstruct(gb_rwin, device="cpu"),
        probe_episode=ep0_r,
        compute_ledger=ComputeLedger(
            train_steps=0,
            search_candidates_evaluated=4,
            adapt_steps=st,
            adapt_examples=32,
            adapt_flops_est=adapt_flops_r,
            meta_train_steps=4,
            meta_train_flops_est=4.0 * 12.0 * adapt_flops_r,
        ),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=80, constants_bits=80),
        n_search_trials=4,
        verify_subprocess=True,
    )
    assert rep_r.passed and rep_r.cross_process_deterministic and rep_r.max_forward_abs_err == 0.0, rep_r.errors
    r_p3 = reg_scores["P3_PC_Morph_2Layer"]["mean"]
    r_sm = reg_scores["Ablat_SmoothSeed"]["mean"]
    r_np = reg_scores["Ablat_NoPlasticity"]["mean"]
    r_sf = reg_scores["Ablat_SignFlipped"]["mean"]
    assert math.isfinite(r_p3) and r_p3 > 0.25, f"B2 regression P3 R^2 too low: {r_p3}"
    assert r_p3 > r_sm and r_p3 - r_np >= 0.25, f"B2 regression causal margins failed: P3={r_p3}, Sm={r_sm}, NoPlast={r_np}"
    assert (not math.isfinite(r_sf)) or r_sf < 0.0, f"B2 regression SignFlipped unexpectedly positive: {r_sf}"
    print(
        f"    regression held_out_test (16 eps, R^2): "
        f"P3_2Layer={reg_scores['P3_PC_Morph_2Layer']['mean']:.4f} "
        f"ReadoutOnly={reg_scores['Ablat_ReadoutOnly_eta1_0']['mean']:.4f} "
        f"SmoothSeed={reg_scores['Ablat_SmoothSeed']['mean']:.4f} "
        f"NoPlast={reg_scores['Ablat_NoPlasticity']['mean']:.4f} "
        f"SignFlip={reg_scores['Ablat_SignFlipped']['mean']:.4f} "
        f"(marginal={rep_r.marginal_genome_total_bits}b, GMDL02={rep_r.passed})"
    )
    out["B2_nonlinear_regression"] = {"variants": reg_scores, "p2_accounting": rep_r.to_dict()}

    # ------------------------------------------------------------------
    # B3: Seq Remapped Recall (held_out_test at official k_support=32 AND k_support=256)
    # ------------------------------------------------------------------
    print("  [B3] HeldOutAdaptationSuite('seq_remapped_recall', split='held_out_test')...")
    seq_res: dict[str, Any] = {}
    gb_seq = pack_fw2_genome(0, 2, 1.0, 1.0, 5.0)
    gb_seq_nop = pack_fw2_genome(4, 2, 1.0, 0.0, 5.0)
    gb_seq_flip = pack_fw2_genome(0, 2, 1.0, -1.0, 5.0)
    for ks in (32, 256):
        suite_s = HeldOutAdaptationSuite("seq_remapped_recall", split="held_out_test", n_episodes=16, k_support=ks, k_query=64, device=DEVICE)
        eps = suite_s.get_episodes()
        obs_cov = []
        for ep in eps:
            s_vals = set(ep["support_y"][ep["support_mask"]].cpu().tolist())
            q_vals = ep["query_y"][ep["query_mask"]].cpu().tolist()
            obs_cov.append(sum(1 for v in q_vals if v in s_vals) / float(len(q_vals)))
        theo_seen = 1.0 - (61.0 / 62.0) ** ks
        s_scores = {
            "P2_FastWeight_2Stage_Delta": suite_s.evaluate_adaptation(d_fw2.reconstruct(gb_seq)),
            "Ablat_NoPlasticity": suite_s.evaluate_adaptation(d_fw2.reconstruct(gb_seq_nop)),
            "Ablat_SignFlipped": suite_s.evaluate_adaptation(d_fw2.reconstruct(gb_seq_flip)),
            "empirical_seen_symbol_fraction": round(float(np.mean(obs_cov)), 5),
            "theoretical_seen_ceiling": round(theo_seen, 5),
        }
        seq_res[f"k_support_{ks}"] = s_scores
        s_main = s_scores["P2_FastWeight_2Stage_Delta"]["mean"]
        s_seen = s_scores["empirical_seen_symbol_fraction"]
        s_nop = s_scores["Ablat_NoPlasticity"]["mean"]
        s_flp = s_scores["Ablat_SignFlipped"]["mean"]
        assert abs(s_main - s_seen) < 1e-4, f"B3 k={ks} did not saturate seen-symbol ceiling: {s_main} vs {s_seen}"
        if ks == 256:
            assert s_main > 0.98, f"B3 k=256 accuracy below 98%: {s_main}"
        margin_s = 0.35 if ks == 32 else 0.95
        assert s_main - s_nop >= margin_s and s_main - s_flp >= margin_s, f"B3 k={ks} causal ablation failed: {s_main} vs {s_nop}/{s_flp}"
        print(
            f"    seq_remapped_recall (k_support={ks}): "
            f"P2_Delta={s_scores['P2_FastWeight_2Stage_Delta']['mean']*100:.2f}% "
            f"(seen_ceiling={s_scores['empirical_seen_symbol_fraction']*100:.2f}%, theo={theo_seen*100:.2f}%) "
            f"NoPlast={s_scores['Ablat_NoPlasticity']['mean']*100:.2f}% "
            f"SignFlip={s_scores['Ablat_SignFlipped']['mean']*100:.2f}%"
        )
    suite_s32 = HeldOutAdaptationSuite("seq_remapped_recall", split="held_out_test", n_episodes=16, k_support=32, k_query=64, device=DEVICE)
    ep0_s = suite_s32.strip_secret_episode_keys(suite_s32.get_episodes()[0])
    rep_s = account_p2_learning_rule(
        method_name="H_Morph_2_FastWeight_2Stage_Delta",
        task_name="heldout_seq_remapped_recall",
        capability=CapabilityTag.AUTONOMOUS_ADAPTATION,
        decoder_source=dec_fw_src,
        genome_bytes=gb_seq,
        reference_adapt_predict_fn=d_fw2.reconstruct(gb_seq, device="cpu"),
        probe_episode=ep0_s,
        compute_ledger=ComputeLedger(
            train_steps=0,
            search_candidates_evaluated=1,
            adapt_steps=2,
            adapt_examples=32,
            adapt_flops_est=float(2 * 32 * 64 * 64 * 2),
        ),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=56, constants_bits=48),
        verify_subprocess=True,
    )
    assert rep_s.passed and rep_s.cross_process_deterministic and rep_s.max_forward_abs_err == 0.0, rep_s.errors
    seq_res["p2_accounting"] = rep_s.to_dict()
    out["B3_seq_remapped_recall"] = seq_res

    # ------------------------------------------------------------------
    # B4: Control Inverted Polarity & Perturbed Physics (Physics-Free, dt-Agnostic Local-Delta WM!)
    # ------------------------------------------------------------------
    print("  [B4] HeldOutAdaptationSuite('control_inverted_perturbed', split='held_out_test') [Physics-Free WM]...")
    suite_c = HeldOutAdaptationSuite("control_inverted_perturbed", split="held_out_test", n_episodes=16, k_support=32, device="cpu")
    st_c, hor_c, eta_c, lam_c, gam_c, gain_c = best_c_cfg
    gb_ctrl = pack_wm2_genome(0, st_c, hor_c, eta_c, lam_c, gam_c, gain_c)
    gb_ctrl_nop = pack_wm2_genome(4, st_c, hor_c, 0.0, lam_c, gam_c, gain_c)
    gb_ctrl_flip = pack_wm2_genome(0, st_c, hor_c, -eta_c, lam_c, gam_c, gain_c)
    c_scores = {
        "LocalDelta_GenericWorldModel": suite_c.evaluate_adaptation(d_wm2.reconstruct(gb_ctrl)),
        "Ablat_NoPlasticity": suite_c.evaluate_adaptation(d_wm2.reconstruct(gb_ctrl_nop)),
        "Ablat_SignFlipped": suite_c.evaluate_adaptation(d_wm2.reconstruct(gb_ctrl_flip)),
    }
    # Verify dt-agnostic robustness across dt in {0.025, 0.05, 0.10} (directly answering S3-1 counterexample!)
    dt_check = {}
    for dt_v in (0.025, 0.05, 0.10):
        g_dt = torch.Generator(device="cpu").manual_seed(777)
        th = torch.rand(32, generator=g_dt) * 2.0 * math.pi - math.pi
        td = torch.rand(32, generator=g_dt) * 12.0 - 6.0
        u = torch.rand(32, generator=g_dt) * 4.0 - 2.0
        ntd = (td + (15.0 * torch.sin(th) - 3.0 * u) * dt_v).clamp(-8.0, 8.0)
        nth = th + ntd * dt_v
        obs = torch.stack([torch.cos(th), torch.sin(th), td], -1)
        nobs = torch.stack([torch.cos(nth), torch.sin(nth), ntd], -1)
        thn = ((th + math.pi) % (2.0 * math.pi)) - math.pi
        rew = -(thn * thn + 0.1 * td * td + 0.001 * u * u)
        pol_dt = d_wm2.reconstruct(gb_ctrl)({"support_obs": obs, "support_act": u.unsqueeze(-1), "support_next_obs": nobs, "support_rew": rew.unsqueeze(-1)})
        th = torch.rand(256, generator=g_dt) * 2.0 * math.pi - math.pi
        td = torch.rand(256, generator=g_dt) * 2.0 - 1.0
        tot = torch.zeros(256)
        for _ in range(200):
            o_t = torch.stack([torch.cos(th), torch.sin(th), td], -1)
            act = 2.0 * torch.tanh(pol_dt(o_t).squeeze(-1))
            thn = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            tot = tot - (thn * thn + 0.1 * td * td + 0.001 * act * act)
            td = (td + (15.0 * torch.sin(th) - 3.0 * act) * dt_v).clamp(-8.0, 8.0)
            th = th + td * dt_v
        dt_check[f"dt_{dt_v}"] = round(float(tot.mean().item()), 2)

    # Verify non-Pendulum 4D unstable inverted-actuator linear-quadratic control with the SAME 130 b genome
    g_4d = torch.Generator(device="cpu").manual_seed(2026)
    A_lq = torch.tensor([
        [1.0,  0.10, 0.0,  0.0],
        [0.12, 1.00, 0.04, 0.0],
        [0.0,  0.0,  1.0,  0.10],
        [0.04, 0.0,  0.10, 1.00],
    ])
    B_lq = torch.tensor([[0.0], [-0.25], [0.0], [-0.22]])  # inverted actuator polarity
    s_sup = torch.rand(64, 4, generator=g_4d) * 2.0 - 1.0
    u_sup = torch.rand(64, 1, generator=g_4d) * 4.0 - 2.0
    ns_sup = s_sup @ A_lq.t() + u_sup @ B_lq.t()
    r_sup = -(s_sup.pow(2).sum(-1, keepdim=True) + 0.01 * u_sup.pow(2))
    ep_4d = {"support_obs": s_sup, "support_act": u_sup, "support_next_obs": ns_sup, "support_rew": r_sup}

    def _eval_4d_lq(pol_fn: Any) -> float:
        g_e = torch.Generator(device="cpu").manual_seed(99)
        st = torch.rand(128, 4, generator=g_e) * 0.8 - 0.4
        tot_r = torch.zeros(128)
        for _ in range(80):
            act = 2.0 * torch.tanh(pol_fn(st)) if pol_fn is not None else torch.zeros(128, 1)
            tot_r = tot_r - (st.pow(2).sum(-1) + 0.01 * act.squeeze(-1).pow(2))
            st = (st @ A_lq.t() + act @ B_lq.t()).clamp(-5.0, 5.0)
        return round(float(tot_r.mean().item()), 2)

    lq4d_check = {
        "LocalDelta_GenericWorldModel": _eval_4d_lq(d_wm2.reconstruct(gb_ctrl)(ep_4d)),
        "ZeroAction": _eval_4d_lq(None),
        "Ablat_NoPlasticity": _eval_4d_lq(d_wm2.reconstruct(gb_ctrl_nop)(ep_4d)),
        "Ablat_SignFlipped": _eval_4d_lq(d_wm2.reconstruct(gb_ctrl_flip)(ep_4d)),
    }

    ep0_c = suite_c.strip_secret_episode_keys(suite_c.get_episodes()[0])
    ep0_c_probe = dict(ep0_c)
    ep0_c_probe["probe_obs"] = ep0_c["support_obs"].clone()
    wm_flops = float(st_c * 32 * (4 * 3 * 14 + 4 * 10))
    rep_c = account_p2_learning_rule(
        method_name="H_Morph_2_LocalDelta_GenericWorldModel",
        task_name="heldout_control_inverted_perturbed",
        capability=CapabilityTag.AUTONOMOUS_ADAPTATION,
        decoder_source=dec_wm_src,
        genome_bytes=gb_ctrl,
        reference_adapt_predict_fn=d_wm2.reconstruct(gb_ctrl, device="cpu"),
        probe_episode=ep0_c_probe,
        compute_ledger=ComputeLedger(
            train_steps=0,
            search_candidates_evaluated=4,
            adapt_steps=st_c,
            adapt_examples=32,
            adapt_flops_est=wm_flops,
            meta_train_steps=4,
            meta_train_flops_est=4.0 * 8.0 * wm_flops,
        ),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=64, constants_bits=64),
        n_search_trials=4,
        verify_subprocess=True,
    )
    assert rep_c.passed and rep_c.cross_process_deterministic and rep_c.max_forward_abs_err == 0.0, rep_c.errors
    c_wm = c_scores["LocalDelta_GenericWorldModel"]["mean"]
    c_np = c_scores["Ablat_NoPlasticity"]["mean"]
    c_sf = c_scores["Ablat_SignFlipped"]["mean"]
    assert c_wm > -450.0, f"B4 Pendulum inverted recovery below -450: {c_wm}"
    assert c_wm - c_np >= 1200.0 and c_wm - c_sf >= 800.0, f"B4 causal control margins failed: {c_wm} vs {c_np}/{c_sf}"
    assert dt_check["dt_0.05"] > -300.0 and dt_check["dt_0.1"] > -750.0 and dt_check["dt_0.025"] > -1100.0, (
        f"B4 dt-agnostic stress check failed: {dt_check}"
    )
    assert lq4d_check["LocalDelta_GenericWorldModel"] > lq4d_check["Ablat_NoPlasticity"] + 500.0, f"B4 4D LQ vs NoPlast failed: {lq4d_check}"
    assert lq4d_check["LocalDelta_GenericWorldModel"] > lq4d_check["ZeroAction"] + 2000.0, f"B4 4D LQ vs Zero failed: {lq4d_check}"
    assert lq4d_check["LocalDelta_GenericWorldModel"] > lq4d_check["Ablat_SignFlipped"] + 4000.0, f"B4 4D LQ vs SignFlip failed: {lq4d_check}"
    print(
        f"    control_inverted_perturbed (16 eps, action_sign=-1, ZERO ODE physics): "
        f"LocalDelta_WM={c_wm:.1f} vs NoPlast={c_np:.1f} vs SignFlip={c_sf:.1f} | "
        f"dt_stress={dt_check} | 4D_LQ={lq4d_check} (marginal={rep_c.marginal_genome_total_bits}b, GMDL02={rep_c.passed})"
    )
    out["B4_control_inverted_perturbed"] = {
        "variants": c_scores,
        "dt_stress_check": dt_check,
        "lq4d_non_pendulum_check": lq4d_check,
        "p2_accounting": rep_c.to_dict(),
    }
    return out


# =============================================================================
# PART C: H-MORPH-3 HAMILTONIAN SELF-ASSEMBLY GMDL02 AUDIT (EXACT TABLE 3.1/3.2 GENOMES!)
# =============================================================================

def run_hmorph3_p2_infra() -> dict[str, Any]:
    print("\n=== PART C: H-MORPH-3 HAMILTONIAN SELF-ASSEMBLY GMDL02 AUDIT ===")
    dec_src = (OUT_DIR / "decoder_hamiltonian_module.py").read_text(encoding="utf-8")

    # H3A: EXACT Table 3.1 Swift-Hohenberg-Stiefel 32x1x7x7 Conv2d genome (220 steps, a_sh=0.45, k0=1.35, a_iso=1.20, a_dw=0.05, lr=0.015)
    gb_sh = b"HM20" + struct.pack(">BBBH5e", 0, 32, 7, 220, 0.45, 1.35, 1.20, 0.05, 0.015)
    ref_sh = d_hm2.reconstruct(gb_sh, device="cpu")
    # Assert bit-for-bit weight parity with exp_hmorph3_hamiltonian.py Table 3.1 genome!
    gb_sh_t31 = b"HAM1\x00" + struct.pack(">H5e", 220, 0.45, 1.35, 1.20, 0.05, 0.015)
    w_t31, _ = d_hm1.self_assemble_sh_stiefel(gb_sh_t31, 32, 7, device="cpu")
    assert float((ref_sh.weight.detach() - w_t31).abs().max().item()) == 0.0, "H3A Table 3.1 weight mismatch!"

    x_img = torch.randn(4, 1, 28, 28, generator=torch.Generator().manual_seed(0))
    rep_sh = account_p2_model(
        method_name="H_Morph_3_SwiftHohenberg_Stiefel_Conv2d",
        task_name="zero_data_2d_filter_self_assembly",
        capability=CapabilityTag.GENERATES_ARCHITECTURE,
        decoder_source=dec_src,
        genome_bytes=gb_sh,
        reference_model=ref_sh,
        probe_inputs=x_img,
        compute_ledger=ComputeLedger(train_steps=0, search_candidates_evaluated=1),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=72, constants_bits=80),
        verify_subprocess=True,
    )
    assert rep_sh.passed and rep_sh.cross_process_deterministic and rep_sh.max_weight_abs_err == 0.0 and rep_sh.max_forward_abs_err == 0.0, rep_sh.errors
    er_sh = effective_rank(ref_sh.weight.detach().flatten(1))
    assert er_sh > 20.0, f"H3A SH-Stiefel effective rank collapsed: {er_sh}"

    # H3B: EXACT Table 3.2 Benedetto-Fickus Frame Potential 64x32 Linear genome (450 steps, p=4 [L^8], a_iso=0.5, a_coh=4.0, lr=0.05)
    gb_fr = b"HM20" + struct.pack(">BBBHB3e", 1, 64, 32, 450, 4, 0.5, 4.0, 0.05)
    ref_fr = d_hm2.reconstruct(gb_fr, device="cpu")
    gb_fr_t32 = b"HAM1\x01" + struct.pack(">HB3e", 450, 4, 0.5, 4.0, 0.05)
    w_t32, _ = d_hm1.self_assemble_frame(gb_fr_t32, 64, 32, device="cpu")
    assert float((ref_fr.weight.detach() - w_t32).abs().max().item()) == 0.0, "H3B Table 3.2 weight mismatch!"

    x_vec = torch.randn(8, 32, generator=torch.Generator().manual_seed(1))
    rep_fr = account_p2_model(
        method_name="H_Morph_3_BenedettoFickus_Frame_Linear",
        task_name="zero_data_incoherent_frame_self_assembly",
        capability=CapabilityTag.GENERATES_ARCHITECTURE,
        decoder_source=dec_src,
        genome_bytes=gb_fr,
        reference_model=ref_fr,
        probe_inputs=x_vec,
        compute_ledger=ComputeLedger(train_steps=0, search_candidates_evaluated=1),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=80, constants_bits=48),
        verify_subprocess=True,
    )
    assert rep_fr.passed and rep_fr.cross_process_deterministic and rep_fr.max_weight_abs_err == 0.0 and rep_fr.max_forward_abs_err == 0.0, rep_fr.errors
    w_fr_d = ref_fr.weight.detach().double()
    norm_err_fr = float((w_fr_d.norm(dim=1) - 1.0).abs().max().item())
    G_fr = w_fr_d @ w_fr_d.t()
    G_fr.fill_diagonal_(0.0)
    mu_fr = float(G_fr.abs().max().item())
    ev_fr = torch.linalg.eigvalsh(w_fr_d.t() @ w_fr_d)
    kappa_fr = float((ev_fr[-1] / ev_fr[0]).item())
    assert norm_err_fr < 1e-4, f"H3B frame unit-norm violated: {norm_err_fr}"
    assert kappa_fr < 1.05, f"H3B tight-frame isotropy violated: kappa={kappa_fr}"
    assert mu_fr < 0.45, f"H3B coherence too high: mu={mu_fr}"

    print(
        f"  H3A SH-Stiefel Conv2d (EXACT Table 3.1 genome): marginal={rep_sh.marginal_genome_total_bits}b, "
        f"params={rep_sh.reconstructed_param_count}, det={rep_sh.cross_process_deterministic}, "
        f"max_w_err={rep_sh.max_weight_abs_err}, GMDL02={rep_sh.passed}"
    )
    print(
        f"  H3B Frame-Potential Linear (EXACT Table 3.2 L^8 genome): marginal={rep_fr.marginal_genome_total_bits}b, "
        f"params={rep_fr.reconstructed_param_count}, det={rep_fr.cross_process_deterministic}, "
        f"max_w_err={rep_fr.max_weight_abs_err}, GMDL02={rep_fr.passed}"
    )
    return {
        "H3A_sh_stiefel_p2_accounting": rep_sh.to_dict(),
        "H3A_effective_rank": er_sh,
        "H3B_frame_potential_p2_accounting": rep_fr.to_dict(),
        "H3B_geometry": {"norm_err": norm_err_fr, "mu": round(mu_fr, 4), "kappa_WtW": round(kappa_fr, 4)},
    }


def main() -> None:
    t_start = time.perf_counter()
    env = check_reference_env()
    print(f"Device: {DEVICE} | RefEnv match: {env['matches_reference_env']} | MPS fallback disabled: {env['mps_fallback_disabled']}")
    audited_decoders = audit_stream3_standalone_decoders()
    payload = {
        "reference_env": env,
        "audited_standalone_decoders": audited_decoders,
        "part_A_hmorph1": run_hmorph1_p2_infra(),
        "part_B_hmorph2": run_hmorph2_p2_infra(),
        "part_C_hmorph3": run_hmorph3_p2_infra(),
        "total_wall_sec": round(time.perf_counter() - t_start, 2),
        "mps_peak_mb": round(torch.mps.driver_allocated_memory() / 1e6, 2) if DEVICE.type == "mps" else 0.0,
    }
    def _clean(x: Any) -> Any:
        if isinstance(x, float) and not math.isfinite(x):
            return "diverged_nonfinite"
        if isinstance(x, dict):
            return {k: _clean(v) for k, v in x.items()}
        if isinstance(x, list):
            return [_clean(v) for v in x]
        return x

    out_path = RES_DIR / "stream3_p2_infra_verified.json"
    out_path.write_text(json.dumps(_clean(payload), indent=2, allow_nan=False), encoding="utf-8")
    print(f"\nALL PHASE 2 INFRA VERIFICATIONS PASSED! Saved -> {out_path} ({payload['total_wall_sec']}s, peak {payload['mps_peak_mb']} MB MPS)")


if __name__ == "__main__":
    main()
