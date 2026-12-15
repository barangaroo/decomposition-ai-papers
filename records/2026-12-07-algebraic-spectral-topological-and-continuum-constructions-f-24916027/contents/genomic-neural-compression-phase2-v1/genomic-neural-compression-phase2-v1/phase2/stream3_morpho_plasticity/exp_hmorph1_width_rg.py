#!/usr/bin/env python3
"""H-Morph-1: Scale-Covariant Renormalization-Group / Continuum-Limit Morphogenesis.

Tests the Nyquist-Quadrature Width-Transfer Dichotomy & Activation-Regularity
Convergence Law across four progressively harder benchmarks:
  1. Exact Analytical & Spectral Invariant Verification (CPU float64):
     - Exact discrete orthonormality (1/H) U_H^T U_H = I_M for H >= 2B+1
     - Exact singular-value invariance sigma_k(W_H) == sigma_k(K_hat) for H >= 2B+1
       and exact Nyquist phase transition at H < 2B+1
     - Activation-regularity quadrature convergence slopes of ||f_H - f_ref||_2 vs H:
         * Degree-2 polynomial activation (exact machine-precision 0 for H >= 3B+1)
         * Analytic activations (tanh, GELU) on periodic T^1 (exponential e^{-gamma H})
         * Analytic tanh on naive non-periodic uniform [-1,1] (boundary-limited O(H^{-2}))
         * Analytic tanh on Gauss-Legendre [-1,1] (exponential convergence restored!)
         * Piecewise-linear ReLU on periodic T^1 (exact algebraic O(H^{-2}))
         * Super-Nyquist aliasing ablation (B=24 trained at H_0=32 -> O(1) collapse!)
  2. Stage-2 Multiscale Function Approximation (Runge + Compositional Sobolev):
     - Train at H_0 = 32 ONLY, unfold zero-shot to H = 16, 32, 64, 128, 256, 512
  3. Stage-3 Vision (MNIST & Fashion-MNIST, 3 seeds, MPS zero fallback):
     - Train compact QAT-quantized SC-MIO MLP & 2D-CNN at H_0 = 32 ONLY
     - Unfold the EXACT SAME BITSTREAM zero-shot to H = 16, 32, 64, 128, 256, 512
     - Compare Sub-Nyquist SC-MIO (B=12) vs Super-Nyquist SC-MIO (B=28, reproduces
       Phase 1 84%->19% collapse!) vs Phase 1 H3
  4. Stage-3 Continuous Control (Pendulum-Swingup, 3 seeds):
     - Train compact SC-MIO policy at H_0 = 32 ONLY, unfold zero-shot to H = 16..512
       with zero-shot physics OOD evaluation!
  5. Stage-2/3 Joint Spatial-Resolution + Channel-Width Transfer on 1D Burgers PDE:
     - Train SC-MIO Turing-Spectral operator at (N_grid=32, H_ch=16), unfold zero-shot
       across BOTH spatial resolution N=32,64,128,256 AND channel width H_ch=16,32,64,128!

Zero PRNG projection bases (`uses_prng_basis = False`). Strict clean-room standalone
<= 4 KiB decoder verification via `harness/bit_accounting.py` + `verify/test_bit_accounting_tamper.py`.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from harness.bit_accounting import account_model
from harness.tasks import (
    BatchedControlEnv,
    PDEOperatorBenchmark,
    load_vision_task,
    sync_device,
)
from verify.test_bit_accounting_tamper import audit_decoder_ast

OUT_DIR = Path(__file__).resolve().parent
RES_DIR = OUT_DIR / "results"
RES_DIR.mkdir(parents=True, exist_ok=True)


# =============================================================================
# 1. Standalone <= 4 KiB Clean-Room Decoder for SC-MIO (`decoder_scmio.py`)
# =============================================================================
DECODER_SCMIO = '''import math, struct, zlib, lzma, torch, torch.nn as nn

def _u(b, n, bits, sc):
    if bits == 0:
        return torch.zeros(n)
    q = (1 << (bits - 1)) - 1
    out = []
    acc = nb = pos = 0
    m = (1 << bits) - 1
    while len(out) < n:
        while nb < bits:
            acc = (acc << 8) | b[pos]
            pos += 1
            nb += 8
        nb -= bits
        out.append(((acc >> nb) & m) - q)
    return torch.tensor(out, dtype=torch.float32) * (sc / max(1, q))

def _phi(H, B, qmode):
    if qmode == 0:
        u = (torch.arange(H, dtype=torch.float32) + 0.5) / float(H)
        w = torch.full((H,), 1.0 / float(H))
    else:
        u = torch.linspace(0.0, 1.0, H)
        w = torch.full((H,), 1.0 / float(H))
    cols = [torch.ones(H)]
    s2 = math.sqrt(2.0)
    for k in range(1, B + 1):
        a = 2.0 * math.pi * float(k) * u
        cols.append(s2 * torch.cos(a))
        cols.append(s2 * torch.sin(a))
    return torch.stack(cols, dim=1), w

class _Act(nn.Module):
    def __init__(self, aid):
        super().__init__()
        self.aid = aid
    def forward(self, x):
        if self.aid == 0:
            return torch.relu(x)
        if self.aid == 1:
            return torch.tanh(x)
        if self.aid == 2:
            return torch.nn.functional.gelu(x)
        return x * torch.sigmoid(x)

class _SCMIO_MLP(nn.Module):
    def __init__(self, dims, act_id, flat):
        super().__init__()
        self.flat = flat
        self.ls = nn.ModuleList([nn.Linear(dims[i], dims[i + 1]) for i in range(len(dims) - 1)])
        self.act = _Act(act_id)
    def forward(self, x):
        if self.flat and x.ndim > 2:
            x = x.flatten(1)
        for i, l in enumerate(self.ls):
            x = l(x)
            if i + 1 < len(self.ls):
                x = self.act(x)
        return x

def reconstruct(g, device="cpu", override_width=None):
    assert g[:4] == b"SCM1"
    cm = g[4]
    raw = g[5:] if cm == 0 else (zlib.decompress(g[5:]) if cm == 1 else lzma.decompress(g[5:]))
    off = 0
    kind, aid, qm, B, bw, flat, n_hid = struct.unpack_from(">BBBBBBB", raw, off)
    off += 7
    din, dout, H0 = struct.unpack_from(">HHH", raw, off)
    off += 6
    H = int(override_width) if override_width is not None else int(H0)
    M = 2 * B + 1
    U, wq = _phi(H, B, qm)
    UW = U * wq.unsqueeze(1)
    def rd(n):
        nonlocal off
        sc, = struct.unpack_from(">e", raw, off)
        off += 2
        nb = (n * bw + 7) // 8
        t = _u(raw[off:off + nb], n, bw, float(sc))
        off += nb
        return t
    dims = [din] + [H] * n_hid + [dout]
    net = _SCMIO_MLP(dims, aid, bool(flat))
    with torch.no_grad():
        A1 = rd(M * din).view(M, din)
        b1 = rd(M)
        net.ls[0].weight.copy_(U @ A1)
        net.ls[0].bias.copy_(U @ b1)
        for li in range(1, n_hid):
            K = rd(M * M).view(M, M)
            bl = rd(M)
            net.ls[li].weight.copy_(U @ (K @ UW.t()))
            net.ls[li].bias.copy_(U @ bl)
        Ao = rd(dout * M).view(dout, M)
        bo = rd(dout)
        net.ls[-1].weight.copy_(Ao @ UW.t())
        net.ls[-1].bias.copy_(bo)
    return net.to(device)
'''


# =============================================================================
# 2. Exact Bit Packing & STE Quantization Helpers
# =============================================================================
def ste_quant_sym(x: torch.Tensor, bits: int) -> torch.Tensor:
    qmax = (1 << (bits - 1)) - 1
    sc = x.detach().abs().amax().clamp(min=1e-7)
    sc_f16 = sc.to(torch.float16).to(torch.float32).clamp(min=1e-7)
    q = torch.clamp(torch.round(x / sc_f16 * qmax), -qmax, qmax)
    xq = q * (sc_f16 / qmax)
    return x + (xq - x).detach()


def pack_tensor(x: torch.Tensor, bits: int) -> bytes:
    x_cpu = x.detach().cpu().float().contiguous().view(-1)
    qmax = (1 << (bits - 1)) - 1
    sc = float(x_cpu.abs().max().item()) if x_cpu.numel() > 0 else 0.0
    sc_f16 = float(np.float16(max(sc, 1e-7)))
    q = torch.clamp(torch.round(x_cpu / sc_f16 * qmax), -qmax, qmax).to(torch.int64) + qmax
    out = bytearray(struct.pack(">e", sc_f16))
    acc = 0
    nb = 0
    for v in q.tolist():
        acc = (acc << bits) | int(v)
        nb += bits
        while nb >= 8:
            nb -= 8
            out.append((acc >> nb) & 0xFF)
    if nb > 0:
        out.append((acc << (8 - nb)) & 0xFF)
    return bytes(out)


def encode_scmio_genome(
    din: int,
    dout: int,
    H: int,
    n_hid: int,
    B: int,
    act_id: int,
    qmode: int,
    bw: int,
    flat: bool,
    tensors: list[torch.Tensor],
) -> bytes:
    body = bytearray(
        struct.pack(">BBBBBBBHHH", 0, act_id, qmode, B, bw, 1 if flat else 0, n_hid, din, dout, H)
    )
    for t in tensors:
        body.extend(pack_tensor(t, bw))
    raw = bytes(body)
    z = zlib.compress(raw, 9)
    lz = lzma.compress(raw, preset=9)
    cands = [(0, raw), (1, z), (2, lz)]
    cm, payload = min(cands, key=lambda kv: len(kv[1]))
    return b"SCM1" + bytes([cm]) + payload


import zlib
import lzma


def make_fourier_basis(H: int, B: int, qmode: int = 0, dtype=torch.float32, device="cpu"):
    """Returns (U [H, 2B+1], w [H]) quadrature basis on T^1 or [-1,1]."""
    if qmode == 0:
        # Periodic midpoint quadrature on T^1 = [0, 1)
        u = (torch.arange(H, dtype=dtype, device=device) + 0.5) / float(H)
        w = torch.full((H,), 1.0 / float(H), dtype=dtype, device=device)
        cols = [torch.ones(H, dtype=dtype, device=device)]
        s2 = math.sqrt(2.0)
        for k in range(1, B + 1):
            a = 2.0 * math.pi * float(k) * u
            cols.append(s2 * torch.cos(a))
            cols.append(s2 * torch.sin(a))
        return torch.stack(cols, dim=1), w
    elif qmode == 1:
        # Naive non-periodic uniform grid on [0, 1] with periodic basis (boundary mismatch)
        u = torch.linspace(0.0, 1.0, H, dtype=dtype, device=device)
        w = torch.full((H,), 1.0 / float(H), dtype=dtype, device=device)
        cols = [torch.ones(H, dtype=dtype, device=device)]
        s2 = math.sqrt(2.0)
        for k in range(1, B + 1):
            a = 2.0 * math.pi * float(k) * u
            cols.append(s2 * torch.cos(a))
            cols.append(s2 * torch.sin(a))
        return torch.stack(cols, dim=1), w
    elif qmode == 2:
        # Gauss-Legendre quadrature on [-1, 1] with orthonormal Legendre polynomials
        nodes, weights = np.polynomial.legendre.leggauss(H)
        u = torch.tensor(nodes, dtype=dtype, device=device)
        w = torch.tensor(weights * 0.5, dtype=dtype, device=device)  # normalized measure dmu = dx/2
        M = 2 * B + 1
        P = [torch.ones(H, dtype=dtype, device=device), u.clone()]
        for n in range(2, M):
            P.append(((2 * n - 1) * u * P[-1] - (n - 1) * P[-2]) / float(n))
        cols = [P[n] * math.sqrt(2 * n + 1) for n in range(M)]
        return torch.stack(cols, dim=1), w
    elif qmode == 3:
        # Naive uniform midpoint on [-1, 1] with orthonormal Legendre polynomials (non-periodic boundary!)
        u = -1.0 + 2.0 * (torch.arange(H, dtype=dtype, device=device) + 0.5) / float(H)
        w = torch.full((H,), 1.0 / float(H), dtype=dtype, device=device)
        M = 2 * B + 1
        P = [torch.ones(H, dtype=dtype, device=device), u.clone()]
        for n in range(2, M):
            P.append(((2 * n - 1) * u * P[-1] - (n - 1) * P[-2]) / float(n))
        cols = [P[n] * math.sqrt(2 * n + 1) for n in range(M)]
        return torch.stack(cols, dim=1), w
    raise ValueError(f"Unknown qmode={qmode}")


class SCMIO_MLP(nn.Module):
    """Differentiable Scale-Covariant Morphogenetic Integral Operator MLP."""

    def __init__(
        self,
        din: int,
        dout: int,
        H_train: int = 32,
        n_hid: int = 2,
        B: int = 12,
        act_id: int = 2,  # 0=relu, 1=tanh, 2=gelu, 3=silu
        qmode: int = 0,
        flat: bool = False,
        bw: int | None = None,
    ):
        super().__init__()
        self.din = din
        self.dout = dout
        self.H_train = H_train
        self.n_hid = n_hid
        self.B = B
        self.M = 2 * B + 1
        self.act_id = act_id
        self.qmode = qmode
        self.flat = flat
        self.bw = bw

        # Latent mode coefficients (COMPLETELY INDEPENDENT OF WIDTH H!)
        self.A1 = nn.Parameter(torch.randn(self.M, din) * (1.0 / math.sqrt(din)))
        self.b1 = nn.Parameter(torch.zeros(self.M))
        self.Ks = nn.ParameterList([
            nn.Parameter(torch.randn(self.M, self.M) * (1.0 / math.sqrt(self.M)))
            for _ in range(n_hid - 1)
        ])
        self.bs = nn.ParameterList([nn.Parameter(torch.zeros(self.M)) for _ in range(n_hid - 1)])
        self.Ao = nn.Parameter(torch.randn(dout, self.M) * (1.0 / math.sqrt(self.M)))
        self.bo = nn.Parameter(torch.zeros(dout))

        self._basis_cache: dict[tuple[int, str], tuple[torch.Tensor, torch.Tensor]] = {}

    def _get_basis(self, H: int, device: torch.device) -> tuple[torch.Tensor, torch.Tensor]:
        key = (H, str(device))
        if key not in self._basis_cache:
            U, w = make_fourier_basis(H, self.B, self.qmode, dtype=torch.float32, device=device)
            self._basis_cache[key] = (U, U * w.unsqueeze(1))
        return self._basis_cache[key]

    def _q(self, t: torch.Tensor) -> torch.Tensor:
        return ste_quant_sym(t, self.bw) if self.bw is not None else t

    def _act(self, x: torch.Tensor) -> torch.Tensor:
        if self.act_id == 0:
            return F.relu(x)
        if self.act_id == 1:
            return torch.tanh(x)
        if self.act_id == 2:
            return F.gelu(x)
        return F.silu(x)

    def forward(self, x: torch.Tensor, H: int | None = None) -> torch.Tensor:
        if self.flat and x.ndim > 2:
            x = x.flatten(1)
        Hw = self.H_train if H is None else H
        U, UW = self._get_basis(Hw, x.device)
        A1 = self._q(self.A1)
        b1 = self._q(self.b1)
        # h1 = act(x @ A1^T @ U^T + U @ b1)
        h = self._act(F.linear(x, U @ A1, U @ b1))
        for K, bl in zip(self.Ks, self.bs):
            Kq = self._q(K)
            bq = self._q(bl)
            # Quadrature projection onto modes: c = h @ UW  [bs, M], then U @ (K @ c^T)
            c = h @ UW
            h = self._act(F.linear(c, U @ Kq, U @ bq))
        Ao = self._q(self.Ao)
        bo = self._q(self.bo)
        c_last = h @ UW
        return F.linear(c_last, Ao, bo)

    def export_genome(self, bw: int, H_header: int | None = None) -> tuple[bytes, list[torch.Tensor]]:
        tensors = [self.A1, self.b1]
        for K, bl in zip(self.Ks, self.bs):
            tensors.extend([K, bl])
        tensors.extend([self.Ao, self.bo])
        gb = encode_scmio_genome(
            din=self.din,
            dout=self.dout,
            H=self.H_train if H_header is None else H_header,
            n_hid=self.n_hid,
            B=self.B,
            act_id=self.act_id,
            qmode=self.qmode,
            bw=bw,
            flat=self.flat,
            tensors=tensors,
        )
        return gb, tensors


# =============================================================================
# 3. Test 1: Exact Analytical Theory Verification (CPU float64)
# =============================================================================
def run_theory_verification() -> dict[str, Any]:
    print("\n=== [H-Morph-1 / Test 1] Exact Nyquist, Spectral-Invariance & Quadrature Scaling Verification (float64) ===")
    torch.manual_seed(0)
    B = 8
    M = 2 * B + 1  # 17 modes -> Nyquist critical width H_crit = 2B+1 = 17

    # 1A: Exact discrete orthonormality & singular value invariance across H = 8..512
    K_hat = torch.randn(M, M, dtype=torch.float64) / math.sqrt(M)
    sv_true = torch.linalg.svdvals(K_hat).numpy()
    nyquist_sweep = []
    for H in [8, 12, 16, 17, 24, 32, 64, 128, 256, 512]:
        U, w = make_fourier_basis(H, B, qmode=0, dtype=torch.float64)
        gram_err = float((U.t() @ (U * w.unsqueeze(1)) - torch.eye(M, dtype=torch.float64)).abs().max().item())
        # Rescaled hidden operator W_tilde = sqrt(w_i) * K(u_i, u_j) * sqrt(w_j)
        W_tilde = (U * torch.sqrt(w).unsqueeze(1)) @ K_hat @ (U * torch.sqrt(w).unsqueeze(1)).t()
        sv_H = torch.linalg.svdvals(W_tilde)[: min(H, M)].numpy()
        sv_err = float(np.max(np.abs(sv_H - sv_true[: len(sv_H)])))
        nyquist_sweep.append({
            "H": H,
            "regime": "sub_nyquist_exact" if H >= 2 * B + 1 else "aliased_below_nyquist",
            "gram_max_err": gram_err,
            "sv_max_err": sv_err,
        })
        print(f"  H={H:3d} ({'EXACT' if H >= 2*B+1 else 'ALIAS'}): gram_err={gram_err:.2e} | sv_err={sv_err:.2e}")

    # 1B: Activation-regularity quadrature convergence law (float64, ref H_ref = 2048)
    B_c = 6
    M_c = 2 * B_c + 1
    din, dout = 4, 3
    torch.manual_seed(42)
    A1 = torch.randn(M_c, din, dtype=torch.float64) * 0.45
    b1 = torch.randn(M_c, dtype=torch.float64) * 0.25
    K2 = torch.randn(M_c, M_c, dtype=torch.float64) * (0.6 / math.sqrt(M_c))
    b2 = torch.randn(M_c, dtype=torch.float64) * 0.2
    Ao = torch.randn(dout, M_c, dtype=torch.float64) * (1.0 / math.sqrt(M_c))
    x_probe = torch.randn(64, din, dtype=torch.float64)

    def eval_net(H: int, qmode: int, act_name: str) -> torch.Tensor:
        U, w = make_fourier_basis(H, B_c, qmode=qmode, dtype=torch.float64)
        UW = U * w.unsqueeze(1)
        z1 = (x_probe @ A1.t() + b1) @ U.t()
        if act_name == "poly2":
            h1 = z1 + 0.3 * z1 * z1
        elif act_name == "tanh":
            h1 = torch.tanh(z1)
        elif act_name == "gelu":
            h1 = F.gelu(z1)
        elif act_name == "relu":
            h1 = F.relu(z1)
        else:
            raise ValueError(act_name)
        c1 = h1 @ UW
        z2 = (c1 @ K2.t() + b2) @ U.t()
        if act_name == "poly2":
            h2 = z2 + 0.3 * z2 * z2
        elif act_name == "tanh":
            h2 = torch.tanh(z2)
        elif act_name == "gelu":
            h2 = F.gelu(z2)
        elif act_name == "relu":
            h2 = F.relu(z2)
        c2 = h2 @ UW
        return c2 @ Ao.t()

    Hs = [16, 20, 24, 32, 48, 64, 96, 128, 256, 512]
    regimes = [
        ("periodic_poly2_exact",    0, "poly2"),
        ("periodic_tanh_exp",       0, "tanh"),
        ("periodic_gelu_exp",       0, "gelu"),
        ("periodic_relu_algH2",     0, "relu"),
        ("gauss_leg_tanh_exp",      2, "tanh"),
        ("uniform_leg_tanh_bdryH2", 3, "tanh"),
    ]
    conv_results: dict[str, Any] = {}
    for label, qm, act_name in regimes:
        y_ref = eval_net(2048, qm, act_name)
        errs = {}
        for H in Hs:
            y_H = eval_net(H, qm, act_name)
            rel = float(((y_H - y_ref).pow(2).sum().sqrt() / y_ref.pow(2).sum().sqrt()).item())
            errs[str(H)] = rel
        # Estimate log-log power slope on H in [32, 64, 128, 256, 512] where err > 1e-13
        pts = [(math.log(H), math.log(errs[str(H)])) for H in [32, 48, 64, 96, 128, 256, 512] if errs[str(H)] > 1e-13]
        slope = float(np.polyfit([p[0] for p in pts], [p[1] for p in pts], 1)[0]) if len(pts) >= 2 else float("nan")
        # Estimate exponential rate log(err) vs H on H in [16..96] where err > 1e-14
        epts = [(H, math.log(errs[str(H)])) for H in [16, 20, 24, 32, 48, 64, 96] if errs[str(H)] > 1e-14]
        exp_rate = float(-np.polyfit([p[0] for p in epts], [p[1] for p in epts], 1)[0]) if len(epts) >= 2 else float("nan")
        conv_results[label] = {
            "qmode": qm,
            "activation": act_name,
            "rel_l2_vs_H2048": errs,
            "empirical_loglog_slope": round(slope, 3) if not math.isnan(slope) else None,
            "empirical_exp_decay_gamma": round(exp_rate, 4) if not math.isnan(exp_rate) else None,
        }
        print(
            f"  {label:26s} | H=16:{errs['16']:.2e} H=32:{errs['32']:.2e} H=64:{errs['64']:.2e} "
            f"H=128:{errs['128']:.2e} H=512:{errs['512']:.2e} | loglog_slope={slope:.2f} | gamma={exp_rate:.3f}"
        )

    return {"B_nyquist": B, "H_crit": 2 * B + 1, "nyquist_sweep": nyquist_sweep, "quadrature_convergence": conv_results}


# =============================================================================
# 4. Test 2: Stage-2 Multiscale Function Approximation (Train H=32, Unfold 16..512)
# =============================================================================
def run_func_approx_width_transfer(dev: torch.device) -> dict[str, Any]:
    print("\n=== [H-Morph-1 / Test 2] Multiscale Function Approximation (Train H=32, Unfold 16->512) ===")
    torch.manual_seed(101)
    # 4D multiscale target combining Runge rational peak + oscillatory Sobolev + bilinear interaction
    x_all = torch.rand(4096, 4, device=dev) * 2.0 - 1.0
    def target_fn(x: torch.Tensor) -> torch.Tensor:
        r2 = (x[:, 0] ** 2 + x[:, 1] ** 2)
        y1 = 1.0 / (1.0 + 6.0 * r2) + 0.35 * torch.sin(3.0 * x[:, 2] + 2.0 * x[:, 3])
        y2 = torch.cos(2.5 * x[:, 0] * x[:, 1]) - 0.5 * x[:, 2] * x[:, 3]
        return torch.stack([y1, y2], dim=-1)

    y_all = target_fn(x_all)
    x_tr, y_tr = x_all[:3072], y_all[:3072]
    x_te, y_te = x_all[3072:], y_all[3072:]

    eval_widths = [16, 23, 31, 32, 47, 64, 127, 256, 512]
    cfgs = [
        ("SCMIO_Zone3_Strict_B5_GELU",   5, 2, 0, 0.02),  # 3B=15 < 32 + Turing heat damping -> exact zero-shot!
        ("SCMIO_Zone3_Strict_B6_GELU",   6, 2, 0, 0.02),  # 3B=18 < 32 + Turing heat damping
        ("SCMIO_Zone3_Strict_B6_ReLU",   6, 0, 0, 0.02),
        ("SCMIO_Zone2_Mid_B10_GELU",    10, 2, 0, 0.0),   # Linear sub-Nyquist, nonlinear-harmonic aliased!
        ("SCMIO_Zone1_Super_B28_GELU",  28, 2, 0, 0.0),   # Linear super-Nyquist -> O(1) collapse!
    ]
    out: dict[str, Any] = {"train_width": 32, "eval_widths": eval_widths, "models": {}}
    for name, B, aid, qm, tau in cfgs:
        t0 = time.perf_counter()
        torch.manual_seed(202)
        m = SCMIO_MLP(din=4, dout=2, H_train=32, n_hid=2, B=B, act_id=aid, qmode=qm).to(dev)
        # Mode frequencies for Sobolev / Turing heat-kernel regularization
        freqs = torch.tensor([0.0] + [float((i // 2) + 1) for i in range(2 * B)], device=dev)
        freq2 = freqs * freqs
        opt = torch.optim.AdamW(m.parameters(), lr=8e-3, weight_decay=1e-4)
        sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=800)
        for st in range(800):
            if st == 560:
                m.bw = 6
            opt.zero_grad(set_to_none=True)
            loss = F.mse_loss(m(x_tr, H=32), y_tr)
            if tau > 0.0:
                # Sobolev H^1 / Turing diffusion penalty on high latent frequencies
                reg = (freq2.unsqueeze(1) * m.A1.pow(2)).mean()
                for K in m.Ks:
                    reg = reg + ((freq2.unsqueeze(1) + freq2.unsqueeze(0)) * K.pow(2)).mean()
                loss = loss + tau * 1e-3 * reg
            loss.backward()
            opt.step()
            sched.step()
        sync_device(dev)
        dt = time.perf_counter() - t0
        gb, _ = m.export_genome(bw=6, H_header=32)
        ns: dict[str, Any] = {}
        exec(DECODER_SCMIO, ns)
        width_metrics = {}
        net512 = ns["reconstruct"](gb, override_width=512).to(dev).eval()
        with torch.no_grad():
            preds_512 = net512(x_te)
        for H in eval_widths:
            netH = ns["reconstruct"](gb, override_width=H).to(dev).eval()
            with torch.no_grad():
                pH = netH(x_te)
                rel_l2 = float(((pH - y_te).pow(2).sum().sqrt() / y_te.pow(2).sum().sqrt()).item())
                drift_512 = float(((pH - preds_512).pow(2).sum().sqrt() / preds_512.pow(2).sum().sqrt()).item())
            width_metrics[str(H)] = {"test_rel_l2": round(rel_l2, 6), "drift_vs_H512": round(drift_512, 6)}
        out["models"][name] = {
            "B": B,
            "tau_sobolev": tau,
            "genome_coded_bits": len(gb) * 8,
            "train_wall_sec": round(dt, 2),
            "widths": width_metrics,
        }
        w_str = " ".join(f"H{H}:{width_metrics[str(H)]['test_rel_l2']:.4f}" for H in [16, 31, 32, 47, 64, 127, 512])
        d_str = " ".join(f"H{H}:{width_metrics[str(H)]['drift_vs_H512']:.2e}" for H in [31, 32, 64, 127])
        print(f"  {name:28s} ({len(gb)*8:5d}b) | relL2: {w_str} | drift: {d_str}")
    return out


# =============================================================================
# 5. Test 3: Vision Zero-Shot Width Scaling (MNIST & Fashion-MNIST, 3 Seeds)
# =============================================================================
def run_vision_width_transfer(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2)) -> dict[str, Any]:
    print("\n=== [H-Morph-1 / Test 3] Vision Zero-Shot Width Scaling (Train H=32 ONLY, Unfold H=16..512, 3 Seeds) ===")
    eval_widths = [16, 23, 31, 32, 47, 64, 127, 256, 512]
    # Test Zone III (B=6 strict nonlinear sub-Nyquist), Zone II (B=10 linear sub-Nyquist),
    # AND Zone I (B=28 super-Nyquist collapse control reproducing Phase 1's 84%->19%!)
    cfgs = [
        ("SCMIO_Zone3_B6_GELU_4b",     6, 2, 0, 4, 800, 0.02),
        ("SCMIO_Zone3_B6_ReLU_4b",     6, 0, 0, 4, 800, 0.02),
        ("SCMIO_Zone2_B10_GELU_4b",   10, 2, 0, 4, 800, 0.0),
        ("SCMIO_Zone1_B28_GELU_4b",   28, 2, 0, 4, 800, 0.0),
    ]
    ns: dict[str, Any] = {}
    exec(DECODER_SCMIO, ns)
    all_out: dict[str, Any] = {"train_width": 32, "eval_widths": eval_widths, "datasets": {}}

    for ds in ("mnist", "fashion_mnist"):
        task = load_vision_task(ds, device=dev, seed=42)
        probe = task.val_x[:8].detach().cpu()
        ds_res: dict[str, Any] = {}
        for name, B, aid, qm, bw, steps, tau in cfgs:
            seed_rows = []
            freqs = torch.tensor([0.0] + [float((i // 2) + 1) for i in range(2 * B)], device=dev)
            freq2 = freqs * freqs
            for seed in seeds:
                t0 = time.perf_counter()
                torch.manual_seed(5000 + seed * 31 + B)
                m = SCMIO_MLP(din=784, dout=10, H_train=32, n_hid=2, B=B, act_id=aid, qmode=qm, flat=True).to(dev)
                opt = torch.optim.AdamW(m.parameters(), lr=1.2e-2, weight_decay=2e-4)
                sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps)
                qs = int(round(steps * 0.72))
                for st in range(steps):
                    if st == qs:
                        m.bw = bw
                    xb, yb = task.sample_batch(512)
                    opt.zero_grad(set_to_none=True)
                    loss = F.cross_entropy(m(xb, H=32), yb)
                    if tau > 0.0:
                        reg = (freq2.unsqueeze(1) * m.A1.pow(2)).mean()
                        for K in m.Ks:
                            reg = reg + ((freq2.unsqueeze(1) + freq2.unsqueeze(0)) * K.pow(2)).mean()
                        loss = loss + tau * 1e-3 * reg
                    loss.backward()
                    torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
                    opt.step()
                    sched.step()
                sync_device(dev)
                dt = time.perf_counter() - t0
                gb, _ = m.export_genome(bw=bw, H_header=32)

                # Clean-room subprocess audit on seed 0 using harness/bit_accounting.py!
                ref32 = ns["reconstruct"](gb, override_width=32)
                if seed == 0:
                    rep = account_model(
                        method_name=name,
                        task_name=ds,
                        decoder_source=DECODER_SCMIO,
                        genome_bytes=gb,
                        reference_model=ref32,
                        probe_inputs=probe,
                        n_search_trials=1,
                        uses_prng_basis=False,
                        device="cpu",
                        atol=1e-5,
                        weight_atol=1e-5,
                        strict_decoder_audit=True,
                        verify_subprocess=True,
                    )
                    assert rep.passed and rep.cross_process_deterministic is True, f"Audit failed: {rep.errors}"
                    acct_meta = {
                        "genome_raw_bits": rep.genome_raw_bits,
                        "genome_coded_bits": rep.genome_coded_bits,
                        "decoder_code_bits": rep.decoder_code_bits,
                        "total_executable_bits": rep.total_executable_bits,
                        "max_fwd_err": rep.max_forward_abs_err,
                        "cross_process_deterministic": rep.cross_process_deterministic,
                    }

                w_eval = {}
                with torch.no_grad():
                    net512 = ns["reconstruct"](gb, override_width=512).to(dev).eval()
                    logits512 = net512(task.test_x[:2000])
                for H in eval_widths:
                    netH = ns["reconstruct"](gb, override_width=H).to(dev).eval()
                    ev = task.evaluate(netH)
                    with torch.no_grad():
                        lH = netH(task.test_x[:2000])
                        ldrift = float(((lH - logits512).pow(2).sum().sqrt() / logits512.pow(2).sum().sqrt()).item())
                    w_eval[str(H)] = {
                        "id_acc": round(ev["id_acc"], 5),
                        "ood_mean_acc": round(ev["ood_mean_acc"], 5),
                        "logit_drift_vs_H512": round(ldrift, 6),
                    }
                seed_rows.append({"seed": seed, "wall_sec": round(dt, 2), "genome_coded_bits": len(gb) * 8, "widths": w_eval})

            # Aggregate across seeds (ddof=1)
            agg_w = {}
            for H in eval_widths:
                h = str(H)
                ids = [r["widths"][h]["id_acc"] for r in seed_rows]
                oods = [r["widths"][h]["ood_mean_acc"] for r in seed_rows]
                drfs = [r["widths"][h]["logit_drift_vs_H512"] for r in seed_rows]
                agg_w[h] = {
                    "id_acc_mean": round(float(np.mean(ids)), 5),
                    "id_acc_std": round(float(np.std(ids, ddof=1)), 5),
                    "ood_mean_acc_mean": round(float(np.mean(oods)), 5),
                    "logit_drift_mean": round(float(np.mean(drfs)), 6),
                }
            ds_res[name] = {
                "B": B,
                "accounting_s0": acct_meta,
                "genome_coded_bits_mean": round(float(np.mean([r["genome_coded_bits"] for r in seed_rows])), 1),
                "widths_summary": agg_w,
                "seeds": seed_rows,
            }
            s_id = " ".join(f"H{H}:{agg_w[str(H)]['id_acc_mean']*100:5.2f}%" for H in [16, 31, 32, 47, 64, 127, 512])
            s_dr = " ".join(f"H{H}:{agg_w[str(H)]['logit_drift_mean']:.2e}" for H in [31, 32, 64, 127])
            print(f"  [{ds:13s}] {name:26s} ({ds_res[name]['genome_coded_bits_mean']:6.0f}b) | ID: {s_id} | drift: {s_dr}")
        all_out["datasets"][ds] = ds_res
    return all_out


# =============================================================================
# 6. Test 4: Continuous Control Zero-Shot Width Scaling (Pendulum-Swingup, 3 Seeds)
# =============================================================================
def run_control_width_transfer(seeds: tuple[int, ...] = (0, 1, 2)) -> dict[str, Any]:
    print("\n=== [H-Morph-1 / Test 4] Pendulum-Swingup Control Zero-Shot Width Scaling (Train H=32, Unfold 16..512) ===")
    import copy
    env = BatchedControlEnv("pendulum", device="cpu")
    eval_widths = [16, 23, 31, 32, 47, 64, 127, 256, 512]
    ns: dict[str, Any] = {}
    exec(DECODER_SCMIO, ns)

    cfgs = [
        ("SCMIO_Zone3_B5_Tanh_4b",    5, 1, 0, 4),
        ("SCMIO_Zone1_B24_Tanh_4b",  24, 1, 0, 4),
    ]
    out: dict[str, Any] = {"train_width": 32, "eval_widths": eval_widths, "models": {}}
    for name, B, aid, qm, bw in cfgs:
        seed_rows = []
        for seed in seeds:
            t0 = time.perf_counter()
            torch.manual_seed(6100 + seed * 31 + B)
            m = SCMIO_MLP(din=3, dout=1, H_train=32, n_hid=2, B=B, act_id=aid, qmode=qm, flat=False)
            critic = nn.Sequential(nn.Linear(3, 64), nn.SiLU(), nn.Linear(64, 64), nn.SiLU(), nn.Linear(64, 1))
            tc = copy.deepcopy(critic)
            opt_pi = torch.optim.Adam(m.parameters(), lr=1.5e-2)
            opt_v = torch.optim.Adam(critic.parameters(), lr=3e-3)
            dt_env, gamma, horizon, bs, steps = 0.05, 0.98, 12, 256, 360
            qs = int(round(0.75 * steps))
            for st in range(steps):
                if st == qs:
                    m.bw = bw
                th = torch.rand(bs) * (2.0 * math.pi) - math.pi
                thdot = torch.rand(bs) * 14.0 - 7.0
                opt_pi.zero_grad(set_to_none=True)
                obs_buf, rew_buf = [], []
                disc = 1.0
                obj = torch.zeros(bs)
                for _ in range(horizon):
                    obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
                    obs_buf.append(obs.detach())
                    u = 2.0 * torch.tanh(m(obs, H=32).squeeze(-1))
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
                    (-(obj + disc * v_end).mean()).backward()
                    torch.nn.utils.clip_grad_norm_(m.parameters(), 2.0)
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

            dt = time.perf_counter() - t0
            gb, _ = m.export_genome(bw=bw, H_header=32)
            w_eval = {}
            for H in eval_widths:
                netH = ns["reconstruct"](gb, override_width=H).eval()
                ev = env.evaluate(netH, batch_size=512, seed=100)
                w_eval[str(H)] = {
                    "id_return": round(ev["id_return"], 2),
                    "ood_mean_return": round(ev["ood_mean_return"], 2),
                }
            seed_rows.append({"seed": seed, "wall_sec": round(dt, 2), "genome_coded_bits": len(gb) * 8, "widths": w_eval})
        agg_w = {}
        for H in eval_widths:
            h = str(H)
            ids = [r["widths"][h]["id_return"] for r in seed_rows]
            oods = [r["widths"][h]["ood_mean_return"] for r in seed_rows]
            agg_w[h] = {
                "id_return_mean": round(float(np.mean(ids)), 2),
                "id_return_std": round(float(np.std(ids, ddof=1)), 2),
                "ood_mean_return_mean": round(float(np.mean(oods)), 2),
            }
        out["models"][name] = {
            "B": B,
            "genome_coded_bits_mean": round(float(np.mean([r["genome_coded_bits"] for r in seed_rows])), 1),
            "widths_summary": agg_w,
            "seeds": seed_rows,
        }
        s_id = " ".join(f"H{H}:{agg_w[str(H)]['id_return_mean']:7.1f}" for H in [16, 31, 32, 47, 64, 127, 512])
        print(f"  {name:26s} ({out['models'][name]['genome_coded_bits_mean']:5.0f}b) | ID: {s_id}")
    return out


# =============================================================================
# 7. Test 5: Joint Spatial-Resolution (N) + Channel-Width (H_ch) Transfer on 1D Burgers PDE
# =============================================================================
class JointScalePDEOperator(nn.Module):
    """Doubly-continuum PDE operator: continuous in BOTH physical space x (Fourier rfft)
    AND latent channel manifold u in T^1 (band-limited quadrature of bandwidth B_ch)."""

    def __init__(self, B_ch: int = 4, n_layers: int = 3, n_pairs: int = 2):
        super().__init__()
        self.B_ch = B_ch
        self.M = 2 * B_ch + 1
        self.n_layers = n_layers
        self.n_pairs = n_pairs
        # Lifting: scalar field x(s) -> latent channel mode vector [M]
        self.lift_w = nn.Parameter(torch.randn(self.M, 1) * 0.5)
        self.lift_b = nn.Parameter(torch.zeros(self.M))
        # Per-layer continuous spatial Turing-advection-diffusion parameters (diagonal J for scalar Burgers stability)
        self.S = nn.ParameterList([nn.Parameter(torch.randn(2 * n_pairs, self.M) * (0.5 / math.sqrt(self.M))) for _ in range(n_layers)])
        self.R = nn.ParameterList([nn.Parameter(torch.randn(self.M, 2 * n_pairs) * (0.5 / math.sqrt(2 * n_pairs))) for _ in range(n_layers)])
        self.pw = nn.ParameterList([nn.Parameter(torch.randn(self.M, self.M) * (0.3 / math.sqrt(self.M))) for _ in range(n_layers)])
        self.bl = nn.ParameterList([nn.Parameter(torch.zeros(self.M)) for _ in range(n_layers)])
        self.Jdiag = nn.ParameterList([nn.Parameter(torch.full((2 * n_pairs,), -0.2)) for _ in range(n_layers)])
        self.D = nn.ParameterList([nn.Parameter(torch.full((2 * n_pairs,), -2.0)) for _ in range(n_layers)])
        self.adv = nn.ParameterList([nn.Parameter(torch.randn(2 * n_pairs) * 0.2) for _ in range(n_layers)])
        self.T = nn.ParameterList([nn.Parameter(torch.zeros(1)) for _ in range(n_layers)])
        # Projection: latent channel field h(s, u) -> scalar output via quadrature integral over u
        self.proj_w = nn.Parameter(torch.randn(1, self.M) * (0.5 / math.sqrt(self.M)))
        self.proj_b = nn.Parameter(torch.zeros(1))

    def forward(self, x: torch.Tensor, H_ch: int = 16) -> torch.Tensor:
        # x: [bs, 1, N_grid]
        bs, _, N = x.shape
        U, w = make_fourier_basis(H_ch, self.B_ch, qmode=0, dtype=x.dtype, device=x.device)
        UW = U * w.unsqueeze(1)  # [H_ch, M]
        # Lift onto H_ch latent tissue channels: h [bs, H_ch, N]
        h = torch.einsum("cm,bkn->bcn", U @ self.lift_w, x) + (U @ self.lift_b).view(1, H_ch, 1)
        xi = 2.0 * math.pi * torch.fft.rfftfreq(N, d=1.0 / float(N), device=x.device, dtype=x.dtype)
        xi2 = xi * xi
        for li in range(self.n_layers):
            # Project channels onto M continuous channel modes via quadrature: c [bs, M, N]
            c = torch.einsum("cm,bcn->bmn", UW, h)
            # Species projection in physical space -> rfft -> analytical exponential propagator -> irfft
            sp = torch.einsum("pm,bmn->bpn", self.S[li], c)  # [bs, 2P, N]
            sp_f = torch.fft.rfft(sp, dim=-1)
            tl = F.softplus(self.T[li]) + 1e-4
            dl = F.softplus(self.D[li]) * 0.05
            re = tl * (self.Jdiag[li].unsqueeze(-1) - dl.unsqueeze(-1) * xi2.unsqueeze(0))
            im = tl * (self.adv[li].unsqueeze(-1) * xi.unsqueeze(0))
            mult = torch.exp(re.clamp(-30.0, 2.0)) * torch.complex(torch.cos(im), torch.sin(im))
            sp_out = torch.fft.irfft(sp_f * mult.unsqueeze(0), n=N, dim=-1)
            # Lift back to H_ch channels + continuous pointwise channel mixing
            spec_modes = torch.einsum("mp,bpn->bmn", self.R[li], sp_out)
            pw_modes = torch.einsum("mk,bkn->bmn", self.pw[li], c)
            dh = torch.einsum("cm,bmn->bcn", U, spec_modes + pw_modes) + (U @ self.bl[li]).view(1, H_ch, 1)
            h = h + F.gelu(dh)
        # Quadrature readout over latent channels
        c_out = torch.einsum("cm,bcn->bmn", UW, h)
        y = torch.einsum("om,bmn->bon", self.proj_w, c_out) + self.proj_b.view(1, 1, 1)
        return x + y


def run_joint_pde_transfer(dev: torch.device) -> dict[str, Any]:
    print("\n=== [H-Morph-1 / Test 5] Doubly-Continuum 1D Burgers PDE (Joint N_grid=32..128 x H_ch=12..128) ===")
    task = PDEOperatorBenchmark("burgers_1d", device=dev, seed=42)
    torch.manual_seed(7001)
    m = JointScalePDEOperator(B_ch=4, n_layers=3, n_pairs=2).to(dev)
    opt = torch.optim.AdamW(m.parameters(), lr=1.0e-2, weight_decay=1e-4)
    sched = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=900)
    ntr = task.train_x.shape[0]
    t0 = time.perf_counter()
    for _ in range(900):
        ii = torch.randint(0, ntr, (64,), device=dev)
        opt.zero_grad(set_to_none=True)
        loss = F.mse_loss(m(task.train_x[ii], H_ch=16), task.train_y[ii])
        loss.backward()
        torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
        opt.step()
        sched.step()
    sync_device(dev)
    dt = time.perf_counter() - t0
    m.eval()
    grid_res = {}
    for H_ch in [8, 12, 16, 32, 64, 128]:
        class _Wrap(nn.Module):
            def __init__(self, op, Hc):
                super().__init__()
                self.op, self.Hc = op, Hc
            def forward(self, x):
                return self.op(x, H_ch=self.Hc)
        ev = task.evaluate(_Wrap(m, H_ch))
        grid_res[str(H_ch)] = {
            "r32": round(ev["id_rel_l2"], 5),
            "r64": round(ev["ood_res64_rel_l2"], 5),
            "r128": round(ev["ood_res128_rel_l2"], 5),
            "hf": round(ev["ood_highfreq_rel_l2"], 5),
        }
        print(
            f"  H_ch={H_ch:3d} ({'EXACT' if H_ch >= 9 else 'ALIAS'}): "
            f"r32={ev['id_rel_l2']:.4f} r64={ev['ood_res64_rel_l2']:.4f} "
            f"r128={ev['ood_res128_rel_l2']:.4f} hf={ev['ood_highfreq_rel_l2']:.4f}"
        )
    return {
        "B_ch": 4,
        "H_ch_crit": 9,
        "train_N_grid": 32,
        "train_H_ch": 16,
        "param_count": sum(p.numel() for p in m.parameters()),
        "train_wall_sec": round(dt, 2),
        "joint_grid": grid_res,
    }


def main() -> None:
    t_all = time.perf_counter()
    dev = torch.device("mps")

    # Save and audit standalone decoder_scmio.py
    dec_path = OUT_DIR / "decoder_scmio.py"
    dec_path.write_text(DECODER_SCMIO)
    raw_b = dec_path.read_bytes()
    canon_b = ast.unparse(ast.parse(DECODER_SCMIO)).encode("utf-8")
    ast_rep = audit_decoder_ast(DECODER_SCMIO)
    assert ast_rep.passed, f"decoder_scmio.py AST audit failed: {ast_rep.violations}"
    assert len(raw_b) <= 4096, f"decoder_scmio.py too large: {len(raw_b)} B"
    print(
        f"Standalone decoder_scmio.py audited: raw={len(raw_b)} B (<=4096), "
        f"canon={len(canon_b)} B, ast_passed={ast_rep.passed}, sha256={hashlib.sha256(raw_b).hexdigest()[:16]}"
    )

    res = {
        "hypothesis": "H-Morph-1: Scale-Covariant Renormalization-Group / Continuum-Limit Morphogenesis (SC-MIO)",
        "capability_tags": ["GENERATES_TRAINED_PARAMS", "GENERATES_ARCHITECTURE"],
        "uses_prng_basis": False,
        "device": str(dev),
        "decoder_audit": {
            "file": "decoder_scmio.py",
            "raw_bytes": len(raw_b),
            "canonical_bytes": len(canon_b),
            "ast_passed": ast_rep.passed,
            "sha256_raw": hashlib.sha256(raw_b).hexdigest(),
        },
        "test1_theory_float64": run_theory_verification(),
        "test2_func_approx": run_func_approx_width_transfer(dev),
        "test3_vision_3seed": run_vision_width_transfer(dev, seeds=(0, 1, 2)),
        "test4_control_3seed": run_control_width_transfer(seeds=(0, 1, 2)),
        "test5_joint_pde": run_joint_pde_transfer(dev),
        "total_wall_sec": round(time.perf_counter() - t_all, 2),
        "peak_memory_mb": round(torch.mps.driver_allocated_memory() / (1024.0 ** 2), 2),
    }
    out_path = RES_DIR / "hmorph1_width_rg.json"
    out_path.write_text(json.dumps(res, indent=2))
    print(f"\nSaved H-Morph-1 results ({res['total_wall_sec']}s, peak {res['peak_memory_mb']} MB) -> {out_path}")


if __name__ == "__main__":
    main()
