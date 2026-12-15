#!/usr/bin/env python3
"""Phase 2 Round 2 Cross-Pollination Hybrid C:
  1. 5-Seed Promotion + Parametric Laplace-rANS Fusion (SC-MIO x Stream 2) on Pendulum & Vision
  2. Multi-Scale Radial-Disk & Dyadic 2-Scale Doubly-Continuum SC-MIO (< 5 kb Frontier, SC-MIO x Stream 4)
  3. 5-Episode Statistical Promotion of H-Morph-2 (160 b Zero-Backprop Local PC vs. Tuned Same-Seed Backprop)

Strictly inside `phase2/stream3_morpho_plasticity/round2_cross_pollination/` (zero Round 1 or Phase 1 edits).
All statistics use `ddof = 1`, exact two-sided 95% Student-t CIs, paired t, Welch t, and Mann-Whitney U tests.
"""
from __future__ import annotations

import copy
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

ROOT = Path(__file__).resolve().parents[3]  # campaign root
R2_DIR = ROOT / "phase2" / "stream3_morpho_plasticity" / "round2_cross_pollination"
S3_DIR = ROOT / "phase2" / "stream3_morpho_plasticity"
RES_DIR = R2_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(S3_DIR))
sys.path.insert(0, str(R2_DIR))

os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

from harness.tasks import BatchedControlEnv, load_vision_task
from phase2.infra import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    WidthScalingHarness,
    account_p2_model,
    check_reference_env,
)
import decoder_scmio_r2 as d_r2
import exp_hmorph2_plasticity as h2_mod

DEVICE = torch.device("mps" if torch.backends.mps.is_available() else "cpu")


def sync_dev() -> None:
    if DEVICE.type == "mps":
        torch.mps.synchronize()


# =============================================================================
# Exact Statistical Helpers (ddof=1, 95% Student-t CI, Welch t, Paired t, MWU)
# =============================================================================
_T_CRIT_95 = {2: 4.3027, 3: 3.1824, 4: 2.7764, 5: 2.5706, 6: 2.4469, 9: 2.2622, 15: 2.1314}


def _t_cdf_approx(t_abs: float, df: float) -> float:
    """Exact regularized incomplete beta / scipy fallback for two-sided Student-t p-value."""
    try:
        from scipy import stats as _st
        return float(2.0 * _st.t.sf(t_abs, df))
    except Exception:
        # High-accuracy numerical integration of Student-t PDF on [0, t_abs]
        if not math.isfinite(t_abs) or df <= 0:
            return 1.0
        n = 4000
        h = t_abs / n
        c = math.lgamma(0.5 * (df + 1.0)) - math.lgamma(0.5 * df) - 0.5 * math.log(df * math.pi)
        tot = 0.0
        for i in range(n + 1):
            x = i * h
            w = 1.0 if (i == 0 or i == n) else (4.0 if i % 2 == 1 else 2.0)
            tot += w * math.exp(c - 0.5 * (df + 1.0) * math.log1p((x * x) / df))
        area = tot * h / 3.0
        return max(0.0, min(1.0, 1.0 - 2.0 * area))


def summary_stats(vals: list[float], digits: int = 5) -> dict[str, float]:
    arr = np.asarray(vals, dtype=np.float64)
    n = len(arr)
    mean = float(arr.mean())
    std = float(arr.std(ddof=1)) if n > 1 else 0.0
    t_c = _T_CRIT_95.get(n - 1, 2.7764)
    ci95 = t_c * std / math.sqrt(max(1, n))
    return {
        "n": n,
        "mean": round(mean, digits),
        "std": round(std, digits),
        "ci95": round(ci95, digits),
        "min": round(float(arr.min()), digits),
        "max": round(float(arr.max()), digits),
    }


def compare_two(a: list[float], b: list[float]) -> dict[str, float]:
    xa, xb = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
    diff = xa - xb
    n1, n2 = len(xa), len(xb)
    v1, v2 = float(xa.var(ddof=1)), float(xb.var(ddof=1))
    # Welch t
    se_w = math.sqrt(v1 / n1 + v2 / n2 + 1e-18)
    t_w = float((xa.mean() - xb.mean()) / se_w)
    num = (v1 / n1 + v2 / n2) ** 2
    den = ((v1 / n1) ** 2) / max(1, n1 - 1) + ((v2 / n2) ** 2) / max(1, n2 - 1) + 1e-18
    df_w = max(1.0, num / den)
    p_w = _t_cdf_approx(abs(t_w), df_w)
    # Paired t (if same length)
    p_paired = float("nan")
    t_paired = float("nan")
    if n1 == n2 and n1 > 1:
        se_p = float(diff.std(ddof=1)) / math.sqrt(n1) + 1e-18
        t_paired = float(diff.mean() / se_p)
        p_paired = _t_cdf_approx(abs(t_paired), float(n1 - 1))
    # Exact Mann-Whitney U (two-sided via permutation / scipy)
    try:
        from scipy import stats as _st
        p_u = float(_st.mannwhitneyu(xa, xb, alternative="two-sided").pvalue)
    except Exception:
        # Exact rank-sum permutation for small n1=n2=5 (252 combinations!)
        from itertools import combinations
        comb = np.concatenate([xa, xb])
        ranks = np.argsort(np.argsort(comb)).astype(np.float64) + 1.0
        # Handle ties
        for val in np.unique(comb):
            mask = comb == val
            ranks[mask] = ranks[mask].mean()
        obs = ranks[:n1].sum()
        mean_r = n1 * (n1 + n2 + 1) / 2.0
        dist = abs(obs - mean_r)
        cnt, tot = 0, 0
        for idx in combinations(range(n1 + n2), n1):
            tot += 1
            if abs(sum(ranks[i] for i in idx) - mean_r) >= dist - 1e-12:
                cnt += 1
        p_u = cnt / float(tot)
    return {
        "delta_mean": round(float(xa.mean() - xb.mean()), 5),
        "t_welch": round(t_w, 4),
        "p_welch": round(p_w, 6),
        "t_paired": round(t_paired, 4) if math.isfinite(t_paired) else None,
        "p_paired": round(p_paired, 6) if math.isfinite(p_paired) else None,
        "p_mwu": round(p_u, 6),
    }


# =============================================================================
# Exact Bit-Accurate 1-Byte Parametric Laplace-rANS Encoder (matching decoder_scmio_r2)
# =============================================================================
def _laplace_cdf(bw: int, lq: int) -> tuple[list[int], list[int]]:
    k = 1 << bw
    z0 = k // 2 - 1
    w = np.exp(-(float(lq) / 32.0) * np.abs(np.arange(k) - z0))
    s = w / w.sum() * float(256 - k)
    fa = 1 + s.astype(int)
    rem = 256 - int(fa.sum())
    if rem > 0:
        fa[(fa - 1 - s).argsort(0, "stable")[:rem]] += 1
    fr = fa.tolist()
    cd = np.r_[0, fa].cumsum().tolist()
    return fr, cd


def rans_encode_laplace(syms: list[int], bw: int) -> tuple[int, bytes]:
    """Select optimal 1-byte Laplace rate `lq in 1..255` minimizing exact rANS byte length."""
    best_lq, best_buf = 16, None
    # Screen coarse then refine around best lq (purely lossless coding optimization, 0 model change!)
    k = 1 << bw
    z0 = k // 2 - 1
    arr = np.asarray(syms, dtype=np.int64)
    # Approximate MLE Laplace rate from mean |sym - z0|
    mad = float(np.mean(np.abs(arr - z0))) + 1e-6
    lq_est = max(1, min(255, int(round(32.0 / mad))))
    cand_lqs = sorted(set(
        [max(1, min(255, lq_est + d)) for d in (-24, -12, -6, -3, -1, 0, 1, 3, 6, 12, 24)]
        + [4, 8, 16, 24, 32, 48, 64, 96, 128]
    ))
    for lq in cand_lqs:
        fr, cd = _laplace_cdf(bw, lq)
        x = 1 << 16
        out_rev = bytearray()
        for sym in reversed(syms):
            f = fr[sym]
            c = cd[sym]
            # Renormalize before encoding: ensure (x // f) * 256 + (x % f) + c < 2^24 -> x < f * 2^16
            lim = f << 16
            while x >= lim:
                out_rev.append(x & 0xFF)
                x >>= 8
            x = ((x // f) << 8) + (x % f) + c
        buf = struct.pack("<I", x) + bytes(reversed(out_rev))
        if best_buf is None or len(buf) < len(best_buf):
            best_lq, best_buf = lq, buf
    assert best_buf is not None
    # Sanity verify bit-exact round-trip
    dec = d_r2._rans(best_buf, 0, len(syms), bw, best_lq, len(best_buf))
    expected = torch.tensor([float(s - z0) for s in syms], dtype=torch.float32)
    assert float((dec - expected).abs().max().item()) == 0.0, "rANS round-trip mismatch!"
    return best_lq, best_buf


def _ste_quant_sym(t: torch.Tensor, bw: int) -> torch.Tensor:
    if bw <= 0:
        return t
    qmax = (1 << (bw - 1)) - 1
    sc = t.detach().abs().max().clamp(min=1e-6)
    step = sc / float(qmax)
    tq = torch.round(t / step).clamp(-qmax, qmax) * step
    return t + (tq - t).detach()


class TrainableSCMIO_R2(nn.Module):
    """Differentiable SC-MIO supporting:
      kind=0: 1D-Neuron continuum MLP (Pendulum)
      kind=1: Isotropic Radial-Disk 2D-Spatial-Fourier x 1D-Neuron-Fourier
      kind=2: Dyadic 2-Scale (Global Disk + 2x2 Quadrant Disk) x 1D-Neuron-Fourier
    Packed via 1-byte Parametric Laplace-rANS into `decoder_scmio_r2.py` (`SR20`).
    """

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
        Bq: int = 0,
        bw: int = 4,
    ) -> None:
        super().__init__()
        self.din, self.dout, self.H_train = int(din), int(dout), int(H_train)
        self.B, self.n_hid, self.aid = int(B), int(n_hid), int(aid)
        self.kind, self.Bi, self.Bq, self.bw = int(kind), int(Bi), int(Bq), int(bw)
        self.M = 2 * self.B + 1
        self.ri, self.ci = d_r2._didx(self.Bi) if self.kind >= 1 else ([], [])
        self.rq, self.cq = d_r2._didx(self.Bq) if self.kind == 2 else ([], [])
        if self.kind == 0:
            self.eff_in = self.din
        elif self.kind == 1:
            self.eff_in = len(self.ri) * self.din
        else:
            self.eff_in = (len(self.ri) + 4 * len(self.rq)) * self.din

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

        U, wq = d_r2._phi(self.H_train, self.B)
        self.register_buffer("U", U)
        self.register_buffer("UW", U * wq.unsqueeze(1))

    def _act(self, x: torch.Tensor) -> torch.Tensor:
        if self.aid == 0:
            return torch.relu(x)
        if self.aid == 1:
            return torch.tanh(x)
        return F.gelu(x)

    def sobolev_reg(self, s: float = 1.0) -> torch.Tensor:
        w = (1.0 + self.mode_k.pow(2)).pow(s)
        reg = (w.unsqueeze(1) * self.A1.pow(2)).mean() + (w.unsqueeze(0) * self.Ao.pow(2)).mean()
        for K in self.Ks:
            reg = reg + ((w.unsqueeze(1) + w.unsqueeze(0)) * K.pow(2)).mean()
        return reg

    def l1_sparsity(self) -> torch.Tensor:
        s = self.A1.abs().mean() + self.Ao.abs().mean()
        for K in self.Ks:
            s = s + K.abs().mean()
        return s

    def forward(self, x: torch.Tensor, use_ste: bool = True) -> torch.Tensor:
        qb = self.bw if use_ste else 0
        if self.kind >= 1:
            if x.ndim == 2:
                s = math.isqrt(x.shape[1])
                x = x.view(x.shape[0], 1, s, s)
            elif x.ndim == 3:
                x = x.unsqueeze(1)
            fs = [d_r2._dproj(x, self.Bi, self.ri, self.ci)]
            if self.kind == 2:
                h2, w2 = x.shape[-2] // 2, x.shape[-1] // 2
                for rs, re in ((0, h2), (h2, x.shape[-2])):
                    for cs, ce in ((0, w2), (w2, x.shape[-1])):
                        fs.append(d_r2._dproj(x[..., rs:re, cs:ce], self.Bq, self.rq, self.cq))
            x = torch.cat(fs, dim=1)
        elif x.ndim > 2:
            x = x.flatten(1)

        A1 = _ste_quant_sym(self.A1, qb)
        b1 = _ste_quant_sym(self.b1, qb)
        h = self._act(F.linear(x, self.U @ A1, self.U @ b1))
        for K, b in zip(self.Ks, self.bs):
            Kq = _ste_quant_sym(K, qb)
            bq = _ste_quant_sym(b, qb)
            h = self._act(F.linear(h, self.U @ (Kq @ self.UW.t()), self.U @ bq))
        Ao = _ste_quant_sym(self.Ao, qb)
        bo = _ste_quant_sym(self.bo, qb)
        return F.linear(h, Ao @ self.UW.t(), bo)

    def pack_genome_rans(self) -> tuple[bytes, dict[str, int]]:
        """Pack quantized spectral tensors with 1-byte Parametric Laplace-rANS AND compare vs fixed-width raw/LZMA."""
        tensors = [self.A1, self.b1]
        for K, b in zip(self.Ks, self.bs):
            tensors.extend([K, b])
        tensors.extend([self.Ao, self.bo])

        k = 1 << self.bw
        z0 = k // 2 - 1
        qmax = (1 << (self.bw - 1)) - 1
        scs_f16: list[float] = []
        syms: list[int] = []
        for t in tensors:
            flat = t.detach().cpu().float().reshape(-1)
            sc = float(flat.abs().max().item())
            sc_f16 = float(np.float16(max(sc, 1e-6)))
            scs_f16.append(sc_f16)
            step = sc_f16 / float(max(1, qmax))
            q = torch.round(flat / step).clamp(-qmax, qmax).to(torch.int64)
            syms.extend((q + z0).tolist())

        lq, rans_buf = rans_encode_laplace(syms, self.bw)
        hdr = struct.pack(
            "<4s8B4H",
            b"SR20",
            self.kind,
            self.aid,
            self.B,
            self.Bi,
            self.Bq,
            self.bw,
            lq,
            self.n_hid,
            self.din,
            self.dout,
            self.H_train,
            len(rans_buf),
        )
        sc_bytes = struct.pack(f"<{len(scs_f16)}e", *scs_f16)
        gb = hdr + sc_bytes + rans_buf

        # Compute exact fixed-width bit-packed + LZMA baseline on the EXACT SAME quantized symbols for fair comparison
        acc, nb_acc, packed = 0, 0, bytearray()
        mask = (1 << self.bw) - 1
        for s_v in syms:
            acc = (acc << self.bw) | (s_v & mask)
            nb_acc += self.bw
            while nb_acc >= 8:
                nb_acc -= 8
                packed.append((acc >> nb_acc) & 0xFF)
        if nb_acc > 0:
            packed.append((acc << (8 - nb_acc)) & 0xFF)
        raw_fixed = hdr + sc_bytes + bytes(packed)
        lzma_fixed = hdr[:5] + lzma.compress(raw_fixed[5:], preset=9)
        zlib_fixed = hdr[:5] + zlib.compress(raw_fixed[5:], level=9)
        fixed_min_bits = min(len(raw_fixed), len(lzma_fixed), len(zlib_fixed)) * 8

        return gb, {
            "n_coeffs": len(syms),
            "lq_laplace": lq,
            "rans_bits": len(gb) * 8,
            "fixed_raw_bits": len(raw_fixed) * 8,
            "fixed_min_bits": fixed_min_bits,
            "rans_savings_bits": fixed_min_bits - len(gb) * 8,
        }


# =============================================================================
# EXPERIMENT R2-C1: 5-Seed Pendulum SC-MIO x Parametric Laplace-rANS
# =============================================================================
def run_r2_c1_pendulum(dec_src: str) -> dict[str, Any]:
    print("\n=== [R2-C1] 5-Seed Pendulum SC-MIO x Parametric Laplace-rANS (H=32 -> 16..512) ===")
    ctrl = BatchedControlEnv("pendulum", device="cpu")
    w_harness = WidthScalingHarness(widths=(16, 17, 31, 32, 47, 64, 127, 256, 512), train_width=32)
    g_p = torch.Generator(device="cpu").manual_seed(42)
    th_p = torch.rand(256, generator=g_p) * (2.0 * math.pi) - math.pi
    td_p = torch.rand(256, generator=g_p) * 12.0 - 6.0
    obs_probe = torch.stack([torch.cos(th_p), torch.sin(th_p), td_p], dim=-1)

    cfgs = [
        ("SCMIO_R2_B3_4b_LaplaceRANS", 3, 4, 0.25),
        ("SCMIO_R2_B4_3b_LaplaceRANS", 4, 3, 0.15),
        ("SCMIO_R2_B4_4b_LaplaceRANS", 4, 4, 0.25),
        ("SCMIO_R2_B5_4b_LaplaceRANS", 5, 4, 0.30),
    ]
    out: dict[str, Any] = {"seeds": [0, 1, 2, 3, 4], "configs": {}}

    for name, B, bw, l1w in cfgs:
        seed_rows = []
        rep_s0 = None
        ws_s0 = None
        for sd in (0, 1, 2, 3, 4):
            torch.manual_seed(6100 + sd * 31 + B * 7 + bw)
            m = TrainableSCMIO_R2(din=3, dout=1, H_train=32, B=B, n_hid=2, aid=1, kind=0, bw=bw)
            critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1))
            tc = copy.deepcopy(critic)
            opt_pi = torch.optim.Adam(m.parameters(), lr=1.5e-2)
            sched_pi = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pi, T_max=400, eta_min=1e-3)
            opt_v = torch.optim.Adam(critic.parameters(), lr=3e-3)
            dt_env, gamma, horizon, bs_p, steps_p = 0.05, 0.98, 12, 256, 400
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
                    u = 2.0 * torch.tanh(m(obs, use_ste=(st >= 280)).squeeze(-1))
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
                    # Mild L1 + Sobolev encourages Laplace-concentrated spectral modes for rANS!
                    loss_pi = -(obj + disc * v_end).mean() + 3e-4 * m.sobolev_reg(1.0) + l1w * m.l1_sparsity()
                    loss_pi.backward()
                    torch.nn.utils.clip_grad_norm_(m.parameters(), 2.0)
                    opt_pi.step()
                    sched_pi.step()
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
            gb, binfo = m.pack_genome_rans()
            ws = w_harness.evaluate_width_transfer(
                unfold_fn=lambda w: d_r2.reconstruct(gb, device="cpu", override_width=w),
                eval_fn=lambda mod: ctrl.evaluate(mod, batch_size=512, seed=100),
                probe_x=obs_probe,
                primary_metric="id_return",
                higher_is_better=True,
                collapse_rel_tol=0.10,
            )
            assert ws["no_collapse"], f"Pendulum R2 collapsed: {name} seed {sd}"
            seed_rows.append({
                "seed": sd,
                "rans_bits": binfo["rans_bits"],
                "fixed_min_bits": binfo["fixed_min_bits"],
                "rans_savings_bits": binfo["rans_savings_bits"],
                "lq_laplace": binfo["lq_laplace"],
                "H31_id": ws["metrics_by_width"]["H31"]["id_return"],
                "H32_id": ws["metrics_by_width"]["H32"]["id_return"],
                "H127_id": ws["metrics_by_width"]["H127"]["id_return"],
                "H512_id": ws["metrics_by_width"]["H512"]["id_return"],
                "H512_ood": ws["metrics_by_width"]["H512"]["ood_mean_return"],
                "alpha_hat": ws["empirical_quadrature_rate_alpha"],
            })
            if sd == 0:
                ws_s0 = ws
                ref_m = d_r2.reconstruct(gb, device="cpu")
                rep_s0 = account_p2_model(
                    method_name=name,
                    task_name="control_pendulum_r2",
                    capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                    decoder_source=dec_src,
                    genome_bytes=gb,
                    reference_model=ref_m,
                    probe_inputs=obs_probe[:32],
                    compute_ledger=ComputeLedger(
                        train_steps=steps_p,
                        train_flops_est=float(steps_p * horizon * bs_p * 6 * (3 * 32 + 32 * 32 + 32)),
                        search_candidates_evaluated=1,
                        train_wall_sec=round(wall_p, 3),
                    ),
                    marginal_breakdown=MarginalBitBreakdown(
                        precision_bits=16,
                        architecture_bits=144,
                        constants_bits=max(0, len(gb) * 8 - 160),
                    ),
                    verify_subprocess=True,
                )
                assert rep_s0.passed and rep_s0.cross_process_deterministic and rep_s0.max_weight_abs_err == 0.0, rep_s0.errors

        agg = {
            "B": B,
            "bw": bw,
            "rans_bits": summary_stats([r["rans_bits"] for r in seed_rows], 1),
            "fixed_min_bits": summary_stats([r["fixed_min_bits"] for r in seed_rows], 1),
            "rans_savings_bits": summary_stats([r["rans_savings_bits"] for r in seed_rows], 1),
            "H31_id": summary_stats([r["H31_id"] for r in seed_rows], 2),
            "H32_id": summary_stats([r["H32_id"] for r in seed_rows], 2),
            "H127_id": summary_stats([r["H127_id"] for r in seed_rows], 2),
            "H512_id": summary_stats([r["H512_id"] for r in seed_rows], 2),
            "H512_ood": summary_stats([r["H512_ood"] for r in seed_rows], 2),
            "alpha_hat": summary_stats([r["alpha_hat"] for r in seed_rows], 3),
            "seeds": seed_rows,
            "seed0_width_scaling": ws_s0,
            "seed0_p2_accounting": rep_s0.to_dict() if rep_s0 else None,
        }
        out["configs"][name] = agg
        print(
            f"  {name:28s} | rANS={agg['rans_bits']['mean']:.1f}±{agg['rans_bits']['std']:.1f}b "
            f"(saves {agg['rans_savings_bits']['mean']:+.1f}b vs fixed) | "
            f"H32={agg['H32_id']['mean']:.2f}±{agg['H32_id']['std']:.2f} -> "
            f"H512={agg['H512_id']['mean']:.2f}±{agg['H512_id']['std']:.2f} "
            f"(CI±{agg['H512_id']['ci95']:.2f}, OOD={agg['H512_ood']['mean']:.2f}) | GMDL02={rep_s0.passed}"
        )
    return out


# =============================================================================
# EXPERIMENT R2-C2: 5-Seed Multi-Scale Radial-Disk & Dyadic 2-Scale Vision SC-MIO
# =============================================================================
def run_r2_c2_vision(dec_src: str) -> dict[str, Any]:
    print("\n=== [R2-C2] 5-Seed Multi-Scale Radial-Disk & Dyadic 2-Scale Vision SC-MIO (< 5 kb Frontier) ===")
    w_harness = WidthScalingHarness(widths=(31, 32, 47, 64, 127, 256, 512), train_width=32)

    # 6 configs tracing the exact < 5 kb bit-vs-bandwidth frontier & testing Global Disk vs Dyadic 2-Scale!
    # (name, kind, B_hid, Bi, Bq, bw, l1_w)
    cfgs = [
        ("Disk_Bi3_B5_4b",           1, 5, 3, 0, 4, 2e-3),   # 29 spatial modes
        ("Disk_Bi4_B5_4b",           1, 5, 4, 0, 4, 2e-3),   # 49 spatial modes
        ("Disk_Bi5_B6_4b",           1, 6, 5, 0, 4, 3e-3),   # 81 spatial modes
        ("Disk_Bi6_B6_3b",           1, 6, 6, 0, 3, 3e-3),   # 113 spatial modes, 3b Laplace-rANS
        ("Dyadic2S_Bi3_Bq2_B6_3b",   2, 6, 3, 2, 3, 3e-3),   # 29 global + 4*13 quad = 81 multi-scale modes, 3b
        ("Dyadic2S_Bi3_Bq2_B6_4b",   2, 6, 3, 2, 4, 3e-3),   # 81 multi-scale modes, 4b (exact mode match vs Disk_Bi5!)
    ]
    out: dict[str, Any] = {"seeds": [0, 1, 2, 3, 4], "datasets": {}}

    for ds in ("mnist", "fmnist"):
        vtask = load_vision_task(ds, device=DEVICE, seed=42)
        x56_te = F.interpolate(vtask.test_x[:2000], size=(56, 56), mode="bilinear", align_corners=False)
        y56_te = vtask.test_y[:2000]
        ds_out: dict[str, Any] = {}

        for name, kind, B, Bi, Bq, bw, l1_w in cfgs:
            seed_rows = []
            rep_s0 = None
            for sd in (0, 1, 2, 3, 4):
                torch.manual_seed(700 + sd * 17 + B * 5 + Bi * 3 + kind)
                net = TrainableSCMIO_R2(din=1, dout=10, H_train=32, B=B, n_hid=2, aid=2, kind=kind, Bi=Bi, Bq=Bq, bw=bw).to(DEVICE)
                opt = torch.optim.AdamW(net.parameters(), lr=6e-3, weight_decay=1e-4)
                n_steps = 1200
                bs = 256
                sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=n_steps)
                N_tr = vtask.train_x.shape[0]
                t0 = time.perf_counter()
                for st in range(n_steps):
                    idx = torch.randint(0, N_tr, (bs,), device=DEVICE)
                    xb, yb = vtask.train_x[idx], vtask.train_y[idx]
                    opt.zero_grad(set_to_none=True)
                    logits = net(xb, use_ste=(st >= 300))
                    loss = F.cross_entropy(logits, yb) + 2e-4 * net.sobolev_reg(1.0) + l1_w * net.l1_sparsity()
                    loss.backward()
                    opt.step()
                    sched.step()
                sync_dev()
                wall = time.perf_counter() - t0
                gb, binfo = net.pack_genome_rans()

                def _eval_v(mod: nn.Module) -> dict[str, float]:
                    ev = vtask.evaluate(mod)
                    with torch.no_grad():
                        acc56 = float((mod(x56_te).argmax(-1) == y56_te).float().mean().item())
                    return {"id_acc": round(ev["id_acc"], 5), "ood_acc": round(ev["ood_mean_acc"], 5), "res56_acc": round(acc56, 5)}

                ws = w_harness.evaluate_width_transfer(
                    unfold_fn=lambda w: d_r2.reconstruct(gb, device=str(DEVICE), override_width=w),
                    eval_fn=_eval_v,
                    probe_x=vtask.test_x[:256],
                    primary_metric="id_acc",
                    higher_is_better=True,
                    collapse_rel_tol=0.05,
                )
                assert ws["no_collapse"], f"Vision R2 collapsed: {ds} {name} seed {sd}"
                net32 = d_r2.reconstruct(gb, device="cpu", override_width=32)
                s_w2 = torch.linalg.svdvals(net32.ls[1].weight.detach().double())
                s_w2 = s_w2[s_w2 > 1e-12]
                p_s = s_w2 / s_w2.sum()
                er32 = round(math.exp(float(-(p_s * torch.log(p_s)).sum().item())), 3)
                seed_rows.append({
                    "seed": sd,
                    "rans_bits": binfo["rans_bits"],
                    "fixed_min_bits": binfo["fixed_min_bits"],
                    "rans_savings_bits": binfo["rans_savings_bits"],
                    "H31_id": ws["metrics_by_width"]["H31"]["id_acc"],
                    "H32_id": ws["metrics_by_width"]["H32"]["id_acc"],
                    "H127_id": ws["metrics_by_width"]["H127"]["id_acc"],
                    "H512_id": ws["metrics_by_width"]["H512"]["id_acc"],
                    "H512_ood": ws["metrics_by_width"]["H512"]["ood_acc"],
                    "H512_res56": ws["metrics_by_width"]["H512"]["res56_acc"],
                    "erank_H32": er32,
                    "alpha_hat": ws["empirical_quadrature_rate_alpha"],
                })
                if sd == 0:
                    eff_in = net.eff_in
                    rep_s0 = account_p2_model(
                        method_name=f"SCMIO_R2_{name}",
                        task_name=f"vision_{ds}_r2",
                        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                        decoder_source=dec_src,
                        genome_bytes=gb,
                        reference_model=net32,
                        probe_inputs=vtask.test_x[:16].cpu(),
                        compute_ledger=ComputeLedger(
                            train_steps=n_steps,
                            train_flops_est=float(n_steps * bs * 6 * (eff_in * 32 + 32 * 32 + 32 * 10)),
                            search_candidates_evaluated=1,
                            train_wall_sec=round(wall, 3),
                        ),
                        marginal_breakdown=MarginalBitBreakdown(
                            precision_bits=16,
                            architecture_bits=144,
                            constants_bits=max(0, len(gb) * 8 - 160),
                        ),
                        verify_subprocess=True,
                    )
                    assert rep_s0.passed and rep_s0.cross_process_deterministic and rep_s0.max_weight_abs_err == 0.0, rep_s0.errors

            agg = {
                "kind": kind,
                "B": B,
                "Bi": Bi,
                "Bq": Bq,
                "bw": bw,
                "eff_in_modes": net.eff_in,
                "rans_bits": summary_stats([r["rans_bits"] for r in seed_rows], 1),
                "fixed_min_bits": summary_stats([r["fixed_min_bits"] for r in seed_rows], 1),
                "rans_savings_bits": summary_stats([r["rans_savings_bits"] for r in seed_rows], 1),
                "H31_id": summary_stats([r["H31_id"] for r in seed_rows], 5),
                "H32_id": summary_stats([r["H32_id"] for r in seed_rows], 5),
                "H127_id": summary_stats([r["H127_id"] for r in seed_rows], 5),
                "H512_id": summary_stats([r["H512_id"] for r in seed_rows], 5),
                "H512_ood": summary_stats([r["H512_ood"] for r in seed_rows], 5),
                "H512_res56": summary_stats([r["H512_res56"] for r in seed_rows], 5),
                "erank_H32_mean": round(float(np.mean([r["erank_H32"] for r in seed_rows])), 3),
                "alpha_hat_mean": round(float(np.mean([r["alpha_hat"] for r in seed_rows])), 3),
                "seeds": seed_rows,
                "seed0_p2_accounting": rep_s0.to_dict() if rep_s0 else None,
            }
            ds_out[name] = agg
            print(
                f"  [{ds:6s}] {name:24s} ({net.eff_in:3d}m) | rANS={agg['rans_bits']['mean']:6.1f}b "
                f"(saves {agg['rans_savings_bits']['mean']:+6.1f}b) | "
                f"H32={agg['H32_id']['mean']*100:5.2f}% -> H512={agg['H512_id']['mean']*100:5.2f}±{agg['H512_id']['std']*100:.2f}% "
                f"(OOD={agg['H512_ood']['mean']*100:5.2f}%, res56={agg['H512_res56']['mean']*100:5.2f}%) | "
                f"er={agg['erank_H32_mean']:.2f}"
            )

        # Pairwise comparison: Dyadic2S_Bi3_Bq2_B6_4b vs Disk_Bi5_B6_4b (exact matched 81 spatial modes!)
        ds_out["stat_dyadic_vs_disk_bi5_81m"] = {
            "H512_id": compare_two(
                [r["H512_id"] for r in ds_out["Dyadic2S_Bi3_Bq2_B6_4b"]["seeds"]],
                [r["H512_id"] for r in ds_out["Disk_Bi5_B6_4b"]["seeds"]],
            ),
            "H512_ood": compare_two(
                [r["H512_ood"] for r in ds_out["Dyadic2S_Bi3_Bq2_B6_4b"]["seeds"]],
                [r["H512_ood"] for r in ds_out["Disk_Bi5_B6_4b"]["seeds"]],
            ),
            "H512_res56": compare_two(
                [r["H512_res56"] for r in ds_out["Dyadic2S_Bi3_Bq2_B6_4b"]["seeds"]],
                [r["H512_res56"] for r in ds_out["Disk_Bi5_B6_4b"]["seeds"]],
            ),
        }
        out["datasets"][ds] = ds_out
    return out


# =============================================================================
# EXPERIMENT R2-C3: 5-Episode Statistical Promotion of H-Morph-2 Local PC vs Backprop
# =============================================================================
def run_r2_c3_plasticity_5ep() -> dict[str, Any]:
    print("\n=== [R2-C3] 5-Episode Promotion: 160 b Zero-Backprop Local PC vs. Tuned Same-Seed Backprop ===")
    gb_zero = h2_mod.pack_plasticity_genome(0, 0, 0, [2.2])
    gb_fw = h2_mod.pack_plasticity_genome(3, 0, 0, [2.2, 0.35, 1e-4])
    gb_pc = h2_mod.pack_plasticity_genome(4, 0, 7, [2.2, 0.22, 1.8, 0.80, 0.60, 1e-4])

    # 5 completely unseen (label-permuted + rotated) episodes spanning -45 to +60 deg
    episodes = [(0, -45.0), (1, -30.0), (2, +30.0), (3, +45.0), (4, +60.0)]
    hid, adapt_steps, bs = 128, 300, 128
    out: dict[str, Any] = {"hid": hid, "adapt_steps": adapt_steps, "batch_size": bs, "episodes": [d for _, d in episodes], "datasets": {}}

    for ds in ("mnist", "fashion_mnist"):
        task = load_vision_task(ds, device=DEVICE, seed=42)
        ep_data = []
        for ep_idx, deg in episodes:
            rng = np.random.default_rng(8500 + ep_idx * 97 + (0 if ds == "mnist" else 500))
            perm = torch.tensor(rng.permutation(10), dtype=torch.long, device=DEVICE)
            xtr_r = h2_mod._rotate_batch_28(task.train_x[:20000], deg).flatten(1)
            ytr_r = perm[task.train_y[:20000]]
            xte_r = h2_mod._rotate_batch_28(task.test_x, deg).flatten(1)
            yte_r = perm[task.test_y]
            ep_data.append((ep_idx, deg, xtr_r, ytr_r, xte_r, yte_r))

        ds_res: dict[str, Any] = {}
        local_specs = [
            ("P_NoPlasticity_Control",    gb_zero, "morpho_orth"),
            ("P2_FastWeight_Delta_Morph", gb_fw,   "morpho_orth"),
            ("P3_PC_Morph_OrthGabor",     gb_pc,   "morpho_orth"),
            ("P3_PC_Ablat_RandomSeed",    gb_pc,   "random_gaussian"),
            ("P3_PC_Ablat_SmoothSeed",    gb_pc,   "smooth_regime1"),
        ]
        for mname, gb, stype in local_specs:
            rows = [
                h2_mod.adapt_and_eval_local_classifier(mname, gb, xtr, ytr, xte, yte, hid, 10, adapt_steps, bs, stype, True, DEVICE, ep)
                for ep, _, xtr, ytr, xte, yte in ep_data
            ]
            accs = [r["test_acc"] for r in rows]
            st = summary_stats(accs, 5)
            ds_res[mname] = {
                "rule_bits": rows[0]["genome_raw_bits"],
                "adapt_flops_est": rows[0]["adapt_flops_est"],
                "stats": st,
                "episode_accs": accs,
            }
            print(f"  [{ds:13s}] {mname:32s} | {rows[0]['genome_raw_bits']:3d}b | fl={rows[0]['adapt_flops_est']:.3e} | acc={st['mean']*100:5.2f}±{st['std']*100:.2f}% (CI±{st['ci95']*100:.2f}%)")

        bp_specs = [
            ("Ref_BP_Kaiming_SGD_lr025",         dict(init_mode="kaiming",     opt_kind="sgd",  lr=0.25, momentum=0.0)),
            ("Ref_BP_Kaiming_Adam_lr3e3",        dict(init_mode="kaiming",     opt_kind="adam", lr=3e-3, momentum=0.0)),
            ("Ref_BP_OrthGabor_SGD_lr060",       dict(init_mode="morpho_orth", opt_kind="sgd",  lr=0.60, momentum=0.0)),
            ("Ref_BP_OrthGabor_SGD_mom09_lr015", dict(init_mode="morpho_orth", opt_kind="sgd",  lr=0.15, momentum=0.9)),
        ]
        for bp_name, kw in bp_specs:
            rows = [
                h2_mod.adapt_and_eval_sgd_ref(xtr, ytr, xte, yte, hid, 10, adapt_steps, bs, DEVICE, ep, **kw)
                for ep, _, xtr, ytr, xte, yte in ep_data
            ]
            accs = [r["test_acc"] for r in rows]
            st = summary_stats(accs, 5)
            ds_res[bp_name] = {
                "adapt_flops_est": rows[0]["adapt_flops_est"],
                "stats": st,
                "episode_accs": accs,
            }
            print(f"  [{ds:13s}] {bp_name:32s} |  ref | fl={rows[0]['adapt_flops_est']:.3e} | acc={st['mean']*100:5.2f}±{st['std']*100:.2f}% (CI±{st['ci95']*100:.2f}%)")

        p3_accs = ds_res["P3_PC_Morph_OrthGabor"]["episode_accs"]
        ds_res["pairwise_tests"] = {
            "P3_vs_P2_ReadoutOnly":      compare_two(p3_accs, ds_res["P2_FastWeight_Delta_Morph"]["episode_accs"]),
            "P3_vs_SmoothSeed":          compare_two(p3_accs, ds_res["P3_PC_Ablat_SmoothSeed"]["episode_accs"]),
            "P3_vs_RandomSeed":          compare_two(p3_accs, ds_res["P3_PC_Ablat_RandomSeed"]["episode_accs"]),
            "P3_vs_BP_Kaiming_SGD":      compare_two(p3_accs, ds_res["Ref_BP_Kaiming_SGD_lr025"]["episode_accs"]),
            "P3_vs_BP_Kaiming_Adam":     compare_two(p3_accs, ds_res["Ref_BP_Kaiming_Adam_lr3e3"]["episode_accs"]),
            "P3_vs_BP_OrthGabor_SGD":    compare_two(p3_accs, ds_res["Ref_BP_OrthGabor_SGD_lr060"]["episode_accs"]),
            "P3_vs_BP_OrthGabor_Mom09":  compare_two(p3_accs, ds_res["Ref_BP_OrthGabor_SGD_mom09_lr015"]["episode_accs"]),
        }
        out["datasets"][ds] = ds_res
    return out


def main() -> None:
    t0 = time.perf_counter()
    env = check_reference_env()
    dec_src = (R2_DIR / "decoder_scmio_r2.py").read_text(encoding="utf-8")
    print(f"Device: {DEVICE} | RefEnv: {env['matches_reference_env']} | MPS fallback disabled: {env['mps_fallback_disabled']}")

    # Self-test bit-exact rANS round-trip across kind=0, 1, 2 before running full 5-seed suite!
    for k_test, (din, Bi, Bq) in [(0, (3, 0, 0)), (1, (1, 3, 0)), (2, (1, 3, 2))]:
        tm = TrainableSCMIO_R2(din=din, dout=4, H_train=32, B=4, n_hid=2, aid=2, kind=k_test, Bi=Bi, Bq=Bq, bw=4)
        gb, _ = tm.pack_genome_rans()
        rec = d_r2.reconstruct(gb, device="cpu", override_width=32)
        x_t = torch.randn(4, din) if k_test == 0 else torch.randn(4, 1, 28, 28)
        with torch.no_grad():
            err = float((tm(x_t, use_ste=True) - rec(x_t)).abs().max().item())
        assert err < 1e-4, f"Self-test failed for kind={k_test}: max_err={err}"
    print("Self-test PASSED: kind=0, 1, 2 Laplace-rANS encode/decode parity verified!")

    payload = {
        "reference_env": env,
        "decoder_r2_raw_bytes": len(dec_src.encode("utf-8")),
        "r2_c1_pendulum_5seed": run_r2_c1_pendulum(dec_src),
        "r2_c2_vision_5seed": run_r2_c2_vision(dec_src),
        "r2_c3_plasticity_5ep": run_r2_c3_plasticity_5ep(),
        "total_wall_sec": round(time.perf_counter() - t0, 2),
        "mps_peak_mb": round(torch.mps.driver_allocated_memory() / 1e6, 2) if DEVICE.type == "mps" else 0.0,
    }
    out_path = RES_DIR / "r2_hybrid_c_results.json"
    out_path.write_text(json.dumps(payload, indent=2, allow_nan=False), encoding="utf-8")
    print(f"\nALL ROUND 2 HYBRID C EXPERIMENTS PASSED! Saved -> {out_path} ({payload['total_wall_sec']}s, peak {payload['mps_peak_mb']} MB MPS)")


if __name__ == "__main__":
    main()
