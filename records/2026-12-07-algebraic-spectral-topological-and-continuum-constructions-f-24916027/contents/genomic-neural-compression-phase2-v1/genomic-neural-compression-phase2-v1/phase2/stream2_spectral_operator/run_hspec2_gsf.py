#!/usr/bin/env python3
"""Phase 2 Stream 2 — H-Spec-2 Unified Alternating Commutant-Semigroup Flow (GSF-v2).

Evaluates a SINGLE 4,078 B universal zero-PRNG decoder (`decoder_gsf_v2.py`) across ALL 4 domains:
  1. Continuous Control (Pendulum-Swingup, 5 seeds): K=1 (3b, 4b) vs K=2 (3b) -> targeting < 950 b
     beating Phase 1 B1_mlp_tiny8_4bit (1,040 b) AND Phase 1 Track-C (1,256 b)!
  2. Physics PDE Operator (1D Burgers 32 -> 64 -> 128 -> 256 + hf, 5 seeds): K=1 vs K=2 -> targeting
     ~1,150-1,300 b (>11x smaller than B2_FNO_6bit 14,026 b) with zero-shot scaling to N=256!
  3. Vision (MNIST CNN-S, 5 seeds): controlled K=1 vs K=2 alternating Cauchy-Trace flow ablation!
  4. Sequence Transformer (LongRangeAssociativeRecall V=64, L=16..256, 3 seeds): controlled StdRoPE (ca=1)
     vs NyquistPiRoPE (ca=3, omega=pi) inside the exact same 4,078 B universal decoder!

Every single model passes `phase2.infra.p2_accounting.account_p2_model` with:
  - capability = CapabilityTag.GENERATES_TRAINED_PARAMS
  - full ComputeLedger + MarginalBitBreakdown + dual-AST audit + clean-room subprocess determinism!
"""
from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import math
import os
import struct
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

STREAM_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = STREAM_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import stats
import torch
import torch.nn as nn
import torch.nn.functional as F
from torch.func import functional_call

from experiments.spectral.spectral_engines import (
    encode_arch_spec,
    init_lsq_scale,
    mse_optimal_scale,
    rans_encode,
    ste_quantize_lsq,
)
from harness.bit_accounting import audit_decoder_source
from harness.tasks import BatchedControlEnv, get_device, load_vision_task, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import LongRangeAssociativeRecallBenchmark, PDEOperatorBenchmarkP2
from verify.test_bit_accounting_tamper import audit_decoder_ast


def _load_dec():
    p = STREAM_DIR / "decoder_gsf_v2.py"
    src = p.read_text(encoding="utf-8")
    spec = importlib.util.spec_from_file_location("decoder_gsf_v2", str(p))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, src


DEC_MOD, DEC_SRC = _load_dec()


# ---------------------------------------------------------------------------
# Parametric Analytical Laplace-rANS Encoder (bit-exact match to decoder_gsf_v2.py)
# ---------------------------------------------------------------------------

def laplace_freqs(bw: int, lq: int) -> np.ndarray:
    k = 1 << bw
    w = np.exp(-lq / 32.0 * np.abs(np.arange(k) - k // 2 + 1))
    s = w / w.sum() * (256 - k)
    fa = 1 + s.astype(int)
    fa[(fa - 1 - s).argsort(0, "stable")[: 256 - int(fa.sum())]] += 1
    assert int(fa.sum()) == 256 and int(fa.min()) >= 1 and int(fa.max()) <= 255
    return fa


def laplace_rans_encode(u: np.ndarray, bw: int) -> tuple[int, bytes]:
    arr = np.asarray(u, dtype=np.uint32).ravel()
    k = 1 << bw
    counts = np.bincount(arr, minlength=k).astype(np.float64)
    c = k // 2 - 1
    lqs = np.arange(256, dtype=np.float64)
    d_abs = np.abs(np.arange(k) - c)[None, :]
    w_all = np.exp(-(lqs[:, None] / 32.0) * d_abs)
    p_all = w_all / w_all.sum(axis=1, keepdims=True)
    ce = -(counts[None, :] * np.log2(p_all + 1e-12)).sum(axis=1)
    top_lqs = np.argsort(ce)[:12].tolist()
    best_lq, best_stream = 0, None
    for lq in top_lqs:
        fa = laplace_freqs(bw, int(lq))
        cdf = np.r_[0, fa[:-1]].cumsum()
        x = 1 << 16
        out = bytearray()
        for sv in arr[::-1]:
            si = int(sv)
            fs = int(fa[si])
            while x >= (fs << 16):
                out.append(x & 255)
                x >>= 8
            x = ((x // fs) << 8) + (x % fs) + int(cdf[si])
        stream = struct.pack("<I", x) + bytes(out[::-1])
        if best_stream is None or len(stream) < len(best_stream):
            best_lq, best_stream = int(lq), stream
    assert best_stream is not None
    return best_lq, best_stream


def pack_gsfv2_genome(
    aid: int,
    flg: int,
    arch_args: list[int],
    gen_args: list[int],
    groups: list[tuple[torch.Tensor, int, float | None]],
) -> tuple[bytes, dict[str, int]]:
    buf = bytearray()
    buf += struct.pack("<6B", 2, aid, flg, len(arch_args), len(gen_args), len(groups))
    buf += struct.pack(f"<{len(arch_args)}H", *arch_args)
    buf += struct.pack(f"<{len(gen_args)}H", *gen_args)
    header_bits = len(buf) * 8
    payload_bits = 0
    scale_meta_bits = 0
    emp_equiv_bytes = len(buf) + 2  # +2 for Phase 1 dummy gen_arg slot
    for tensor, bw, forced_sc in groups:
        arr = tensor.detach().cpu().to(torch.float32).numpy().ravel()
        n = int(arr.size)
        qmax = (1 << (bw - 1)) - 1
        sc = float(forced_sc) if (forced_sc is not None and forced_sc > 0.0) else mse_optimal_scale(arr, bw)
        sc_f16 = np.float16(max(sc, 1e-4))
        sc_val = float(sc_f16)
        q = np.clip(np.rint(arr / sc_val), -qmax, qmax).astype(np.int32)
        u = (q + qmax).astype(np.uint32)
        lq, stream = laplace_rans_encode(u, bw)
        buf += struct.pack("<2BHeH", int(bw), int(lq), n, sc_f16, len(stream))
        buf += stream
        scale_meta_bits += 64  # 8-byte per-group header (includes 1B lq!)
        payload_bits += len(stream) * 8
        # Compute exact Phase 1 empirical rANS size on identical quantized symbols u
        emp_fr, emp_st = rans_encode(u, bw)
        emp_equiv_bytes += 7 + len(emp_fr) + len(emp_st)
    raw_bytes = bytes(buf)
    return raw_bytes, {
        "header_bits": header_bits,
        "scale_meta_bits": scale_meta_bits,
        "payload_bits": payload_bits,
        "laplace_raw_bits": len(raw_bytes) * 8,
        "empirical_equiv_raw_bits": emp_equiv_bytes * 8,
        "laplace_saved_raw_bits": (emp_equiv_bytes - len(raw_bytes)) * 8,
    }


# ---------------------------------------------------------------------------
# Differentiable GSF-v2 Training Module (exact 1-to-1 with decoder_gsf_v2.py)
# ---------------------------------------------------------------------------

def _lsq_quant(x: torch.Tensor, scale: torch.Tensor, bw: int) -> torch.Tensor:
    qmax = float((1 << (bw - 1)) - 1)
    sc = scale.abs().clamp(min=1e-4)
    sc_q = sc + (sc.to(torch.float16).to(torch.float32) - sc).detach()
    y = x / sc_q
    yq = torch.clamp(torch.round(y), -qmax, qmax)
    return (y + (yq - y).detach()) * sc_q


class GSFv2Net(nn.Module):
    """Differentiable GSF-v2: K=1 or K=2 Alternating Cauchy-Trace Commutant Flow."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        *,
        subspace_dim: int = 128,
        cauchy_n: int = 64,
        k_stages: int = 1,
        init_on: bool = True,
        layer_gains_on: bool = True,
        gain_bw: int = 4,
        dm_bw: int = 3,
        nyquist_pi: bool = False,
        device: torch.device | str = "cpu",
    ) -> None:
        super().__init__()
        self.arch_spec = dict(arch_spec)
        aid, aa = encode_arch_spec(arch_spec)
        if aid == 2 and nyquist_pi:
            aa = list(aa)
            aa[5] = int(aa[5]) | 2
        self.aid = aid
        self.arch_args = list(aa)
        self.d = int(subspace_dim)
        self.k_stages = int(k_stages)
        self.init_on = bool(init_on)
        self.layer_gains_on = bool(layer_gains_on)
        self.gain_bw = int(gain_bw)
        self.dm_bw = int(dm_bw)
        self.nyquist_pi = bool(nyquist_pi)

        # Build template directly from decoder_gsf_v2._N so sorted(state_dict()) matches 100%!
        self.template = DEC_MOD._N(aid, aa)
        for p in self.template.parameters():
            p.requires_grad_(False)
        self._meta = [(k, tuple(v.shape), int(v.numel()), v.ndim > 1, len(v)) for k, v in sorted(self.template.state_dict().items())]
        self.total_params = sum(m[2] for m in self._meta)

        # GF(2^cm) Cauchy-Trace W_{2,cm} and matching GF(2^gm) Gold/Kasami sequence tables
        if cauchy_n == 16:
            cm, cp, gm, gp = 2, 7, 4, 19
        elif cauchy_n == 64:
            cm, cp, gm, gp = 3, 11, 6, 67
        elif cauchy_n == 256:
            cm, cp, gm, gp = 4, 19, 8, 285
        else:
            raise ValueError(f"Unsupported cauchy_n={cauchy_n}")
        self.gen_args = [self.d, gm, gp, cm, cp]

        qc = 1 << cm
        Mc, tc = DEC_MOD._gf(cm, cp)
        tt = tc[Mc]
        xc, yc = np.divmod(np.arange(qc * qc), qc)
        q0 = tt[xc, yc]
        m2, m3 = Mc[(Mc[2] == 1).argmax()], Mc[(Mc[3] == 1).argmax()]
        f = lambda u, v: tt[u[:, None], v]
        wc = DEC_MOD.S(q0[:, None] ^ q0 ^ f(m2[xc], xc) ^ f(m3[xc], yc) ^ f(m3[yc], xc) ^ f(m2[yc], yc)) / qc
        self.ms = int(len(wc))
        self.nc = -(-self.d // self.ms)
        self.nb = -(-self.total_params // self.ms)
        self.sr = float((self.ms / min(self.d, self.ms)) ** 0.5)

        M, t = DEC_MOD._gf(gm, gp)
        q = 1 << gm
        e = np.arange(q)
        x2 = M[e, e]
        x3 = M[x2, e]
        x5 = M[x2, x3]

        def _gs(ro: int) -> torch.Tensor:
            bs = np.zeros((self.nb, q), dtype=np.uint8)
            rs = np.arange(self.nb) + ro
            r1, r2 = rs % (q - 1) + 1, rs // (q - 1)
            for j in range(gm):
                bs ^= ((r1[:, None] >> j) & 1).astype(np.uint8) * t[M[1 << j, x3]] ^ ((r2[:, None] >> j) & 1).astype(np.uint8) * t[M[1 << j, x5]]
            return DEC_MOD.S(bs)

        self.register_buffer("wc", wc)
        self.register_buffer("gs0", _gs(0))
        self.register_buffer("gs1", _gs(self.nb))
        self.register_buffer("row_idx", torch.arange(self.nb, dtype=torch.long) % self.nc)
        if self.init_on:
            t0 = (_gs(2 * self.nb) @ wc).flatten()[: self.total_params]
            self.register_buffer("t0", t0)
        else:
            self.register_buffer("t0", torch.zeros(1))

        # Trainable latent genome parameters
        self.z = nn.Parameter(torch.zeros(self.d) if self.init_on else (torch.randn(self.d) * 0.5))
        self.z_scale = nn.Parameter(torch.tensor(0.5))
        if self.layer_gains_on:
            self.gains = nn.Parameter(torch.zeros(len(self._meta)))
            self.g_scale = nn.Parameter(torch.tensor(0.25))
        else:
            self.gains = None
            self.g_scale = None
        if self.k_stages == 2:
            self.dm = nn.Parameter(torch.zeros(self.ms))
            self.dm_scale = nn.Parameter(torch.tensor(0.2))
        else:
            self.dm = None
            self.dm_scale = None

        self.qat_bw: int | None = None
        self.to(device)

    def enable_qat(self, bw: int) -> None:
        self.qat_bw = int(bw)
        with torch.no_grad():
            self.z_scale.fill_(init_lsq_scale(self.z, bw))
            if self.gains is not None and self.g_scale is not None:
                self.g_scale.fill_(init_lsq_scale(self.gains, self.gain_bw))
            if self.dm is not None and self.dm_scale is not None:
                self.dm_scale.fill_(init_lsq_scale(self.dm, self.dm_bw))

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        if self.qat_bw is not None:
            zv = ste_quantize_lsq(self.z, self.qat_bw, self.z_scale)
            gv = ste_quantize_lsq(self.gains, self.gain_bw, self.g_scale) if (self.gains is not None and self.g_scale is not None) else self.gains
            dmv = ste_quantize_lsq(self.dm, self.dm_bw, self.dm_scale) if (self.dm is not None and self.dm_scale is not None) else self.dm
        else:
            zv, gv, dmv = self.z, self.gains, self.dm

        u = F.pad(zv, (0, self.nc * self.ms - self.d)).view(self.nc, self.ms)
        h1 = (u[self.row_idx] * self.gs0) @ self.wc
        if self.k_stages == 2:
            assert dmv is not None
            th = ((h1 * (1.0 + dmv) * self.gs1) @ self.wc.T).flatten()[: self.total_params]
        else:
            th = h1.flatten()[: self.total_params]

        sd: dict[str, torch.Tensor] = {}
        o = 0
        for i, (k, sh, nm, d2, l0) in enumerate(self._meta):
            k2 = ((2.0 * l0) / nm) ** 0.5 if d2 else 0.1
            gi = (1.0 + gv[i]) if gv is not None else 1.0
            j = o + nm
            val = th[o:j] * (k2 * gi * self.sr)
            if self.init_on and d2:
                val = val + self.t0[o:j] * k2
            if self.aid == 2 and (not d2) and ("w" in k):
                val = val + 1.0
            sd[k] = val.view(sh)
            o = j
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return functional_call(self.template, self.materialize_state_dict(), (x,))

    def make_optimizer(self, lr: float, gain_lr: float = 1.5e-2, dm_lr: float = 1e-2, *, adamw: bool = True) -> torch.optim.Optimizer:
        pgs: list[dict[str, Any]] = [
            {"params": [self.z], "lr": lr, "weight_decay": 0.0},
            {"params": [self.z_scale], "lr": 5e-3, "weight_decay": 0.0},
        ]
        if self.gains is not None and self.g_scale is not None:
            pgs.append({"params": [self.gains], "lr": gain_lr, "weight_decay": 1e-4 if adamw else 0.0})
            pgs.append({"params": [self.g_scale], "lr": 3e-3, "weight_decay": 0.0})
        if self.dm is not None and self.dm_scale is not None:
            pgs.append({"params": [self.dm], "lr": dm_lr, "weight_decay": 1e-4 if adamw else 0.0})
            pgs.append({"params": [self.dm_scale], "lr": 3e-3, "weight_decay": 0.0})
        return torch.optim.AdamW(pgs) if adamw else torch.optim.Adam(pgs)

    @torch.no_grad()
    def export_compressed(self, bit_width: int) -> tuple[nn.Module, bytes, dict[str, int]]:
        fl = (2 if self.init_on else 0) | (4 if self.layer_gains_on else 0) | (8 if self.k_stages == 2 else 0)
        z_sc = float(self.z_scale.detach().abs().clamp(min=1e-4).item()) if self.qat_bw is not None else None
        groups: list[tuple[torch.Tensor, int, float | None]] = [(self.z, int(bit_width), z_sc)]
        if self.gains is not None:
            g_sc = float(self.g_scale.detach().abs().clamp(min=1e-4).item()) if (self.qat_bw is not None and self.g_scale is not None) else None
            groups.append((self.gains, self.gain_bw, g_sc))
        if self.dm is not None:
            d_sc = float(self.dm_scale.detach().abs().clamp(min=1e-4).item()) if (self.qat_bw is not None and self.dm_scale is not None) else None
            groups.append((self.dm, self.dm_bw, d_sc))
        gb, bd = pack_gsfv2_genome(self.aid, fl, self.arch_args, self.gen_args, groups)
        ref_cpu = DEC_MOD.reconstruct(gb, device="cpu")
        return ref_cpu, gb, bd


# ---------------------------------------------------------------------------
# GPU-First Trainers (Zero Inner-Loop CPU Syncs!)
# ---------------------------------------------------------------------------

def _warmup_cos(opt: torch.optim.Optimizer, total_steps: int, warmup_frac: float = 0.05):
    w = max(1, int(round(total_steps * warmup_frac)))
    def _fn(step: int) -> float:
        if step < w:
            return float(step + 1) / float(w)
        p = float(step - w) / float(max(1, total_steps - w))
        return 0.03 + 0.97 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))
    return torch.optim.lr_scheduler.LambdaLR(opt, _fn)


def train_pendulum_gsf(model: GSFv2Net, dev: torch.device, *, steps: int = 480, batch_size: int = 512, horizon: int = 12, lr: float = 5e-2, bw: int = 3, ent_reg: float = 0.0) -> int:
    """EMA-Target SHAC on Pendulum-Swingup (exact physics, zero teacher cheating)."""
    model.to(dev).train()
    model.qat_bw = None
    critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1)).to(dev)
    target_critic = copy.deepcopy(critic)
    opt_pi = model.make_optimizer(lr=lr, gain_lr=1.5e-2, dm_lr=1.5e-2, adamw=False)
    opt_v = torch.optim.Adam(critic.parameters(), lr=5e-3)
    sch_pi = torch.optim.lr_scheduler.CosineAnnealingLR(opt_pi, T_max=steps, eta_min=lr * 0.08)
    qstep = int(round(steps * 0.68))
    warmup_v = min(30, steps // 6)
    gamma, dt = 0.98, 0.05
    for step in range(steps):
        if step == qstep:
            model.enable_qat(bw)
        th = torch.rand(batch_size, device=dev) * (2.0 * math.pi) - math.pi
        thd = torch.rand(batch_size, device=dev) * 14.0 - 7.0
        obs_buf, rew_buf = [], []
        opt_pi.zero_grad(set_to_none=True)
        sd = model.materialize_state_dict()
        pi_obj = torch.zeros(batch_size, device=dev)
        disc = 1.0
        for _ in range(horizon):
            obs = torch.stack([torch.cos(th), torch.sin(th), thd], dim=-1)
            obs_buf.append(obs.detach())
            raw_u = functional_call(model.template, sd, (obs,))
            u = 2.0 * torch.tanh(raw_u.squeeze(-1))
            ang = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            rew = -(ang * ang + 0.1 * thd * thd + 0.001 * u * u)
            rew_buf.append(rew.detach())
            pi_obj = pi_obj + disc * rew
            disc *= gamma
            thd = (thd + (15.0 * torch.sin(th) + 3.0 * u) * dt).clamp(-8.0, 8.0)
            th = th + thd * dt
        last_obs = torch.stack([torch.cos(th), torch.sin(th), thd], dim=-1)
        if step >= warmup_v:
            val_tail = target_critic(last_obs).squeeze(-1)
            loss_pi = -(pi_obj + disc * val_tail).mean()
            if ent_reg > 0.0 and step >= qstep:
                loss_pi = loss_pi + ent_reg * (model.z.abs() / model.z_scale.detach().abs().clamp(min=1e-4)).mean()
            loss_pi.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
            opt_pi.step()
            sch_pi.step()
        with torch.no_grad():
            ret = target_critic(last_obs.detach()).squeeze(-1)
            tgts = []
            for r_t in reversed(rew_buf):
                ret = r_t + gamma * ret
                tgts.append(ret)
            tgts.reverse()
            all_obs = torch.cat(obs_buf, dim=0)
            all_tgt = torch.cat(tgts, dim=0)
        for _ in range(3):
            opt_v.zero_grad(set_to_none=True)
            F.mse_loss(critic(all_obs).squeeze(-1), all_tgt).backward()
            torch.nn.utils.clip_grad_norm_(critic.parameters(), 5.0)
            opt_v.step()
        with torch.no_grad():
            for p, tp in zip(critic.parameters(), target_critic.parameters()):
                tp.mul_(0.95).add_(p, alpha=0.05)
    return int(6 * model.total_params * batch_size * horizon * steps)


def train_pde_gsf(model: GSFv2Net, task: PDEOperatorBenchmarkP2, *, steps: int = 2400, batch_size: int = 256, lr: float = 2.5e-2, bw: int = 4, ent_reg: float = 0.0005) -> int:
    model.train()
    model.qat_bw = None
    opt = model.make_optimizer(lr=lr, gain_lr=1.5e-2, dm_lr=1e-2)
    sch = _warmup_cos(opt, steps)
    qstep = int(round(steps * 0.55))
    n = task.train_x.shape[0]
    bs = min(batch_size, n)
    for step in range(steps):
        if step == qstep:
            model.enable_qat(bw)
        idx = torch.randint(0, n, (bs,), device=task.device)
        xb, yb = task.train_x[idx], task.train_y[idx]
        opt.zero_grad(set_to_none=True)
        loss = F.mse_loss(model(xb), yb)
        if ent_reg > 0.0 and step >= qstep:
            loss = loss + ent_reg * (model.z.abs() / model.z_scale.detach().abs().clamp(min=1e-4)).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        sch.step()
    return int(6 * model.total_params * bs * 32 * steps)


def train_vision_gsf(model: GSFv2Net, task, *, steps: int = 1800, batch_size: int = 512, lr: float = 8e-2, bw: int = 3, ent_reg: float = 0.22) -> int:
    model.train()
    model.qat_bw = None
    opt = model.make_optimizer(lr=lr, gain_lr=1e-2, dm_lr=1e-2)
    sch = _warmup_cos(opt, steps)
    qstep = int(round(steps * 0.45))
    for step in range(steps):
        if step == qstep:
            model.enable_qat(bw)
        xb, yb = task.sample_batch(batch_size, split="train")
        opt.zero_grad(set_to_none=True)
        loss = F.cross_entropy(model(xb), yb)
        if ent_reg > 0.0 and step >= qstep:
            loss = loss + ent_reg * (model.z.abs() / model.z_scale.detach().abs().clamp(min=1e-4)).mean()
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()
        sch.step()
    return int(6 * model.total_params * batch_size * 196 * steps)


def train_tf_qadmm_gsf(model: GSFv2Net, task: LongRangeAssociativeRecallBenchmark, *, bw: int = 3, s1: int = 1200, s2a: int = 1000, s2b: int = 600, s3: int = 800, batch_size: int = 256, ent_reg: float = 0.015) -> int:
    dev = task.device
    model.train()
    model.qat_bw = None
    dense = DEC_MOD._N(model.aid, model.arch_args).to(dev)
    opt_w = torch.optim.AdamW(dense.parameters(), lr=5e-3, weight_decay=1e-2)
    opt_z = model.make_optimizer(lr=2e-2, gain_lr=1e-2, dm_lr=1e-2)
    for _ in range(s1):
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_w.zero_grad(set_to_none=True)
        F.cross_entropy(dense(inp)[msk], tgt[msk]).backward()
        opt_w.step()
    for s in range(s2a):
        rho = 0.05 * ((40.0 / 0.05) ** (float(s) / max(1.0, float(s2a - 1))))
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_w.zero_grad(set_to_none=True)
        opt_z.zero_grad(set_to_none=True)
        sd_m = model.materialize_state_dict()
        prox = sum(((p - sd_m[k]) ** 2).sum() for k, p in dense.named_parameters())
        (F.cross_entropy(dense(inp)[msk], tgt[msk]) + rho * prox).backward()
        torch.nn.utils.clip_grad_norm_(dense.parameters(), 2.0)
        torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
        opt_w.step()
        opt_z.step()
    model.enable_qat(bw)
    opt_q = model.make_optimizer(lr=8e-3, gain_lr=4e-3, dm_lr=4e-3)
    opt_w2 = torch.optim.AdamW(dense.parameters(), lr=2e-3, weight_decay=0.0)
    for s in range(s2b):
        rho = 2.0 * ((30.0 / 2.0) ** (float(s) / max(1.0, float(s2b - 1))))
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_w2.zero_grad(set_to_none=True)
        opt_q.zero_grad(set_to_none=True)
        sd_m = model.materialize_state_dict()
        prox = sum(((p - sd_m[k]) ** 2).sum() for k, p in dense.named_parameters())
        reg = ent_reg * (model.z.abs() / model.z_scale.detach().abs().clamp(min=1e-4)).mean()
        (0.5 * F.cross_entropy(dense(inp)[msk], tgt[msk]) + 0.5 * F.cross_entropy(model(inp)[msk], tgt[msk]) + rho * prox + reg).backward()
        torch.nn.utils.clip_grad_norm_(dense.parameters(), 2.0)
        torch.nn.utils.clip_grad_norm_(model.parameters(), 2.0)
        opt_w2.step()
        opt_q.step()
    del dense, opt_w, opt_w2
    opt_p = model.make_optimizer(lr=2.5e-3, gain_lr=1.5e-3, dm_lr=1.5e-3)
    sch_p = torch.optim.lr_scheduler.CosineAnnealingLR(opt_p, T_max=max(1, s3), eta_min=1e-4)
    for _ in range(s3):
        inp, tgt, msk = task.sample_batch(batch_size)
        opt_p.zero_grad(set_to_none=True)
        reg = ent_reg * (model.z.abs() / model.z_scale.detach().abs().clamp(min=1e-4)).mean()
        (F.cross_entropy(model(inp)[msk], tgt[msk]) + reg).backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt_p.step()
        sch_p.step()
    tot_steps = s1 + s2a + s2b + s3
    return int(6 * model.total_params * batch_size * 18 * tot_steps)


def _stats(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    n = len(a)
    mean = float(a.mean())
    std = float(a.std(ddof=1)) if n > 1 else 0.0
    ci = float(stats.t.ppf(0.975, df=n - 1)) * std / math.sqrt(n) if n > 1 else 0.0
    return {"n": n, "mean": round(mean, 5), "std": round(std, 5), "ci95_half": round(ci, 5)}


def main() -> None:
    t_all = time.perf_counter()
    dev = get_device("auto")
    raw_dec = (STREAM_DIR / "decoder_gsf_v2.py").read_bytes()
    assert len(raw_dec) <= 4096, f"decoder_gsf_v2.py exceeds 4096 B: {len(raw_dec)}"
    a1, a2 = audit_decoder_source(DEC_SRC), audit_decoder_ast(DEC_SRC)
    assert a1["passed"] and a2.passed
    print(f"=== H-Spec-2 Universal GSF-v2 Decoder PASS: {len(raw_dec)} B raw | {a1['decoder_code_bits']} b coded | dev={dev} ===", flush=True)

    records: list[dict[str, Any]] = []
    seeds5 = (0, 1, 2, 3, 4)
    seeds3 = (0, 1, 2)

    def _record(method: str, task_name: str, seed: int, ref_cpu: nn.Module, gb: bytes, bd: dict[str, int], probe_x: torch.Tensor, metrics: dict[str, float], train_steps: int, train_flops: int, train_sec: float, k_stages: int) -> dict[str, Any]:
        ledger = ComputeLedger(
            train_steps=train_steps, train_flops_est=train_flops,
            search_candidates_evaluated=1, train_wall_sec=round(train_sec, 3),
        )
        rep = account_p2_model(
            method_name=method, task_name=task_name,
            capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
            decoder_source=DEC_SRC, genome_bytes=gb, reference_model=ref_cpu,
            probe_inputs=probe_x, compute_ledger=ledger,
            marginal_breakdown=MarginalBitBreakdown(
                architecture_bits=bd["header_bits"],
                constants_bits=bd["scale_meta_bits"],
                precision_bits=bd["payload_bits"],
                lookup_table_bits=0,
            ),
            verify_subprocess=True,
        )
        assert rep.passed, f"P2 accounting failed for {method} s={seed}: {rep.errors}"
        rec = {
            "method": method, "task": task_name, "seed": seed, "k_stages": k_stages,
            "n_params": int(sum(p.numel() for p in ref_cpu.parameters())),
            "metrics": metrics, "breakdown": bd, "accounting": rep.to_dict(),
        }
        records.append(rec)
        return rec

    # =========================================================================
    # 1. CONTINUOUS CONTROL: Pendulum-Swingup (5 seeds: K=1 3b/4b vs K=2 3b)
    # =========================================================================
    print("\n--- [1/4] Control: Pendulum-Swingup (5 seeds) ---", flush=True)
    env_p = BatchedControlEnv("pendulum", device=dev)
    arch_p = {"kind": "mlp", "dims": [3, 32, 32, 1], "act": "tanh", "flatten": False}
    probe_p = torch.randn(16, env_p.obs_dim)
    for method, k_st, bw, ent in [
        ("GSFv2_K1_pendulum_d128_3b", 1, 3, 0.0),
        ("GSFv2_K1_pendulum_d128_4b", 1, 4, 0.0),
        ("GSFv2_K2_pendulum_d128_4b", 2, 4, 0.0),
    ]:
        for seed in seeds5:
            torch.manual_seed(91000 + k_st * 1000 + bw * 100 + seed)
            t0 = time.perf_counter()
            m = GSFv2Net(arch_p, subspace_dim=128, cauchy_n=64, k_stages=k_st, init_on=True, layer_gains_on=True, gain_bw=4, dm_bw=3, device="cpu")
            fl_est = train_pendulum_gsf(m, torch.device("cpu"), steps=480, lr=5e-2, bw=bw, ent_reg=ent)
            dt = time.perf_counter() - t0
            ref_cpu, gb, bd = m.export_compressed(bw)
            metrics = env_p.evaluate(ref_cpu.to(dev), batch_size=512, seed=100)
            sync_device(dev)
            rec = _record(method, "ctrl_pendulum", seed, ref_cpu.cpu(), gb, bd, probe_p, metrics, 480, fl_est, dt, k_st)
            acc = rec["accounting"]
            print(f"  [{method:28s}|s={seed}] raw={bd['laplace_raw_bits']:4d}b coded={acc['marginal_genome_total_bits']:4d}b (saved={bd['laplace_saved_raw_bits']:+4d}b) | ID={metrics['id_return']:7.2f} OOD={metrics['ood_mean_return']:7.2f} | {dt:.1f}s", flush=True)

    # =========================================================================
    # 2. PDE OPERATOR: 1D Burgers 32 -> 64 -> 128 -> 256 + hf (5 seeds: K=1 vs K=2)
    # =========================================================================
    print("\n--- [2/4] PDE Operator: 1D Burgers 32->64->128->256 + hf (5 seeds) ---", flush=True)
    pde1 = PDEOperatorBenchmarkP2("burgers_1d", train_res=32, eval_resolutions=(32, 64, 128, 256), n_train=2048, n_val=128, n_test=256, device=dev)
    probe_pde = pde1.val_x[:8].detach().cpu()
    arch_pde = {"kind": "pde_spec1d", "channels": [1, 8, 8, 1], "n_poles": 4}
    for method, k_st in [
        ("GSFv2_K1_burgers_d160_4b", 1),
        ("GSFv2_K2_burgers_d160_4b", 2),
    ]:
        for seed in seeds5:
            torch.manual_seed(92000 + k_st * 100 + seed)
            t0 = time.perf_counter()
            m = GSFv2Net(arch_pde, subspace_dim=160, cauchy_n=64, k_stages=k_st, init_on=False, layer_gains_on=True, gain_bw=4, dm_bw=3, device=dev)
            fl_est = train_pde_gsf(m, pde1, steps=2400, lr=2.5e-2, bw=4, ent_reg=0.0005)
            sync_device(dev)
            dt = time.perf_counter() - t0
            ref_cpu, gb, bd = m.export_compressed(4)
            metrics = pde1.evaluate(ref_cpu.to(dev))
            sync_device(dev)
            rec = _record(method, "pde_burgers_1d", seed, ref_cpu.cpu(), gb, bd, probe_pde, metrics, 2400, fl_est, dt, k_st)
            acc = rec["accounting"]
            print(f"  [{method:28s}|s={seed}] raw={bd['laplace_raw_bits']:4d}b coded={acc['marginal_genome_total_bits']:4d}b (saved={bd['laplace_saved_raw_bits']:+4d}b) | r32={metrics['id_rel_l2']:.4f} r128={metrics['ood_res128_rel_l2']:.4f} r256={metrics['ood_res256_rel_l2']:.4f} hf={metrics['ood_highfreq_rel_l2']:.4f} | {dt:.1f}s", flush=True)

    # =========================================================================
    # 3. VISION: MNIST CNN-S (5 seeds: controlled K=1 vs K=2 ablation)
    # =========================================================================
    print("\n--- [3/4] Vision: MNIST CNN-S (5 seeds: K=1 vs K=2 ablation) ---", flush=True)
    vtask = load_vision_task("mnist", device=dev)
    probe_v = vtask.val_x[:16].detach().cpu()
    arch_v = {"kind": "cnn2d", "in_ch": 1, "channels": [8, 16], "k": 3, "num_classes": 10, "pool_hw": 2}
    for method, k_st in [
        ("GSFv2_K1_mnist_cnns_d512_3b", 1),
        ("GSFv2_K2_mnist_cnns_d512_3b", 2),
    ]:
        for seed in seeds5:
            torch.manual_seed(93000 + k_st * 100 + seed)
            t0 = time.perf_counter()
            m = GSFv2Net(arch_v, subspace_dim=512, cauchy_n=256, k_stages=k_st, init_on=True, layer_gains_on=True, gain_bw=4, dm_bw=3, device=dev)
            fl_est = train_vision_gsf(m, vtask, steps=1800, batch_size=512, lr=8e-2, bw=3, ent_reg=0.22)
            sync_device(dev)
            dt = time.perf_counter() - t0
            ref_cpu, gb, bd = m.export_compressed(3)
            metrics = vtask.evaluate(ref_cpu.to(dev))
            sync_device(dev)
            rec = _record(method, "mnist", seed, ref_cpu.cpu(), gb, bd, probe_v, metrics, 1800, fl_est, dt, k_st)
            acc = rec["accounting"]
            print(f"  [{method:28s}|s={seed}] raw={bd['laplace_raw_bits']:4d}b coded={acc['marginal_genome_total_bits']:4d}b (saved={bd['laplace_saved_raw_bits']:+4d}b) | ID={metrics['id_acc']*100:5.2f}% OOD={metrics['ood_mean_acc']*100:5.2f}% | {dt:.1f}s", flush=True)

    # =========================================================================
    # 4. ALGORITHMIC TRANSFORMER: LongRangeAR V=64 (3 seeds: StdRoPE vs NyquistPi)
    # =========================================================================
    print("\n--- [4/4] Sequence Transformer: LongRangeAR V=64 (3 seeds: StdRoPE ca=1 vs NyquistPi ca=3) ---", flush=True)
    stask = LongRangeAssociativeRecallBenchmark(vocab_size=64, train_len=16, eval_lengths=(16, 32, 64, 128, 256), device=dev)
    probe_s, _, _ = stask.sample_batch(8, seq_len=16, seed=0)
    probe_s = probe_s.detach().cpu()
    arch_tf = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}
    for method, nyq in [
        ("GSFv2_K1_tf64_d4096_3b_StdRoPE", False),
        ("GSFv2_K1_tf64_d4096_3b_NyquistPi", True),
    ]:
        for seed in seeds3:
            torch.manual_seed(94000 + (100 if nyq else 0) + seed)
            t0 = time.perf_counter()
            m = GSFv2Net(arch_tf, subspace_dim=4096, cauchy_n=256, k_stages=1, init_on=False, layer_gains_on=True, gain_bw=4, nyquist_pi=nyq, device=dev)
            fl_est = train_tf_qadmm_gsf(m, stask, bw=3, s1=1200, s2a=1000, s2b=600, s3=800, batch_size=256, ent_reg=0.015)
            sync_device(dev)
            dt = time.perf_counter() - t0
            ref_cpu, gb, bd = m.export_compressed(3)
            metrics = stask.evaluate(ref_cpu.to(dev), batch_size=256)
            sync_device(dev)
            rec = _record(method, "seq_long_range_ar_V64", seed, ref_cpu.cpu(), gb, bd, probe_s, metrics, 3600, fl_est, dt, 1)
            acc = rec["accounting"]
            print(f"  [{method:34s}|s={seed}] coded={acc['marginal_genome_total_bits']:5d}b | L16={metrics['id_tok_acc']*100:5.1f}% L32={metrics['ood_L32_tok_acc']*100:5.1f}% L64={metrics['ood_L64_tok_acc']*100:5.1f}% L128={metrics['ood_L128_tok_acc']*100:5.1f}% | {dt:.1f}s", flush=True)

    # =========================================================================
    # Aggregate Summary + Pairwise Welch / MWU Stats vs Phase 1 Baselines & K=1 vs K=2
    # =========================================================================
    grouped: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for r in records:
        grouped[(r["task"], r["method"])].append(r)

    summary: dict[str, Any] = {}
    for (task_name, method), rows in grouped.items():
        m_keys = list(rows[0]["metrics"].keys())
        summary[f"{task_name}::{method}"] = {
            "n_seeds": len(rows),
            "n_params": rows[0]["n_params"],
            "marginal_coded_bits": _stats([r["accounting"]["marginal_genome_total_bits"] for r in rows]),
            "laplace_raw_bits": _stats([r["breakdown"]["laplace_raw_bits"] for r in rows]),
            "laplace_saved_raw_bits": _stats([r["breakdown"]["laplace_saved_raw_bits"] for r in rows]),
            "total_executable_bits": _stats([r["accounting"]["total_executable_bits"] for r in rows]),
            "metrics": {k: _stats([float(r["metrics"][k]) for r in rows]) for k in m_keys},
        }

    # Head-to-head K=1 vs K=2 AND vs locked Phase 1 baselines
    comparisons: list[dict[str, Any]] = []
    def _cmp(label: str, a_rows: list[dict[str, Any]], b_rows: list[dict[str, Any]], mk: str, b_bits: list[float] | None = None):
        av = [float(r["metrics"][mk]) for r in a_rows]
        bv = [float(r["metrics"][mk]) for r in b_rows]
        t_st, p_w = stats.ttest_ind(av, bv, equal_var=False)
        u_st, p_u = stats.mannwhitneyu(av, bv, alternative="two-sided")
        ab = float(np.mean([r["accounting"]["marginal_genome_total_bits"] for r in a_rows]))
        bb = float(np.mean(b_bits if b_bits is not None else [r["accounting"]["marginal_genome_total_bits"] for r in b_rows]))
        comparisons.append({
            "comparison": label, "metric": mk,
            "a_coded_bits_mean": round(ab, 1), "b_coded_bits_mean": round(bb, 1),
            "a_stats": _stats(av), "b_stats": _stats(bv),
            "welch_t": round(float(t_st), 4) if math.isfinite(float(t_st)) else None,
            "welch_p": round(float(p_w), 6) if math.isfinite(float(p_w)) else None,
            "mwu_p": round(float(p_u), 6),
        })

    _cmp("Pendulum K2_4b vs K1_4b", grouped[("ctrl_pendulum", "GSFv2_K2_pendulum_d128_4b")], grouped[("ctrl_pendulum", "GSFv2_K1_pendulum_d128_4b")], "id_return")
    _cmp("Burgers K2_4b vs K1_4b (r128)", grouped[("pde_burgers_1d", "GSFv2_K2_burgers_d160_4b")], grouped[("pde_burgers_1d", "GSFv2_K1_burgers_d160_4b")], "ood_res128_rel_l2")
    _cmp("Burgers K2_4b vs K1_4b (r256)", grouped[("pde_burgers_1d", "GSFv2_K2_burgers_d160_4b")], grouped[("pde_burgers_1d", "GSFv2_K1_burgers_d160_4b")], "ood_res256_rel_l2")
    _cmp("MNIST K2_3b vs K1_3b (ID)", grouped[("mnist", "GSFv2_K2_mnist_cnns_d512_3b")], grouped[("mnist", "GSFv2_K1_mnist_cnns_d512_3b")], "id_acc")
    _cmp("MNIST K2_3b vs K1_3b (OOD)", grouped[("mnist", "GSFv2_K2_mnist_cnns_d512_3b")], grouped[("mnist", "GSFv2_K1_mnist_cnns_d512_3b")], "ood_mean_acc")
    _cmp("TF64 NyquistPi vs StdRoPE (L16)", grouped[("seq_long_range_ar_V64", "GSFv2_K1_tf64_d4096_3b_NyquistPi")], grouped[("seq_long_range_ar_V64", "GSFv2_K1_tf64_d4096_3b_StdRoPE")], "id_tok_acc")
    _cmp("TF64 NyquistPi vs StdRoPE (L32)", grouped[("seq_long_range_ar_V64", "GSFv2_K1_tf64_d4096_3b_NyquistPi")], grouped[("seq_long_range_ar_V64", "GSFv2_K1_tf64_d4096_3b_StdRoPE")], "ood_L32_tok_acc")
    _cmp("TF64 NyquistPi vs StdRoPE (L64)", grouped[("seq_long_range_ar_V64", "GSFv2_K1_tf64_d4096_3b_NyquistPi")], grouped[("seq_long_range_ar_V64", "GSFv2_K1_tf64_d4096_3b_StdRoPE")], "ood_L64_tok_acc")

    # Compare vs Phase 1 locked baselines if present
    bp = CAMPAIGN_DIR / "harness/baseline_5seed_and_fno.json"
    if bp.exists():
        bdata = json.loads(bp.read_text())
        brecs = bdata.get("all_5seed_records", bdata.get("records", []))
        b_idx: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
        for r in brecs:
            b_idx[(r["task"], r["method"])].append(r)
        for lbl, a_key, b_key, mk in [
            ("Pendulum GSFv2_K1_3b vs B1_mlp_tiny8_4bit", ("ctrl_pendulum", "GSFv2_K1_pendulum_d128_3b"), ("ctrl_pendulum", "B1_mlp_tiny8_4bit"), "id_return"),
            ("Pendulum GSFv2_K1_4b vs B1_mlp_tiny8_4bit", ("ctrl_pendulum", "GSFv2_K1_pendulum_d128_4b"), ("ctrl_pendulum", "B1_mlp_tiny8_4bit"), "id_return"),
            ("Burgers GSFv2_K1_4b vs B2_fno1d_w8_m6_L2_4bit (r128)", ("pde_burgers_1d", "GSFv2_K1_burgers_d160_4b"), ("pde_burgers_1d", "B2_fno1d_w8_m6_L2_4bit"), "ood_res128_rel_l2"),
            ("Burgers GSFv2_K1_4b vs B2_fno1d_w8_m6_L2_4bit (hf)", ("pde_burgers_1d", "GSFv2_K1_burgers_d160_4b"), ("pde_burgers_1d", "B2_fno1d_w8_m6_L2_4bit"), "ood_highfreq_rel_l2"),
            ("MNIST GSFv2_K1_3b vs B5_sublora_d768_4bit (ID)", ("mnist", "GSFv2_K1_mnist_cnns_d512_3b"), ("mnist", "B5_sublora_d768_4bit"), "id_acc"),
        ]:
            if grouped.get(a_key) and b_idx.get(b_key):
                bbits = [r.get("four_numbers", r["accounting"])["genome_coded_bits"] for r in b_idx[b_key]]
                _cmp(lbl, grouped[a_key], b_idx[b_key], mk, b_bits=bbits)

    out = {
        "suite": "phase2_stream2_hspec2_gsfv2",
        "capability_tag": CapabilityTag.GENERATES_TRAINED_PARAMS.value,
        "decoder": {
            "path": "phase2/stream2_spectral_operator/decoder_gsf_v2.py",
            "raw_bytes": len(raw_dec),
            "decoder_code_bits": a1["decoder_code_bits"],
            "sha256": hashlib.sha256(raw_dec).hexdigest(),
        },
        "n_records": len(records),
        "all_clean_room_passed": all(r["accounting"]["passed"] for r in records),
        "wall_sec": round(time.perf_counter() - t_all, 2),
        "summary": summary,
        "comparisons": comparisons,
        "records": records,
    }
    out_p = STREAM_DIR / "h_spec2_results.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\n=== ALL {len(records)}/{len(records)} H-Spec-2 GSF-v2 RECORDS VERIFIED -> {out_p} ({out['wall_sec']}s) ===", flush=True)
    for c in comparisons:
        print(f"  CMP {c['comparison']:52s} | A={c['a_stats']['mean']:.4f} ({c['a_coded_bits_mean']}b) vs B={c['b_stats']['mean']:.4f} ({c['b_coded_bits_mean']}b) | p_W={c['welch_p']} p_U={c['mwu_p']}", flush=True)


if __name__ == "__main__":
    main()
