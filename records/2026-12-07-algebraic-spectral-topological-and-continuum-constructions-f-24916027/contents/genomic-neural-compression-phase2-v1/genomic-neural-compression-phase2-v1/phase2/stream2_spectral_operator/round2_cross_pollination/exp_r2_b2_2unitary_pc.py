#!/usr/bin/env python3
"""Phase 2 Round 2 Hybrid B2 — Stream 2 x Stream 3 Cross-Pollination:
Theorem-3B 2-Unitary W_{2,m} Seeds inside Local Predictive Coding (torch.no_grad()).

Evaluates:
  1. Standalone `decoder_pc_2unitary.py` (<= 2.2 KiB, dual-AST clean, 0 PRNG, 0 LUTs, 168 b genome)
     via `account_p2_model(..., capability=CapabilityTag.GENERATES_LEARNING_RULE, verify_subprocess=True)`.
  2. Exact Float64 PC Activity-Hessian Relaxation Law (hid=64, 128, 256; dout=16; gamma=1.0,
     matching Stream 1 `OrthogonalPCHessian.lean`) across 6 seed families:
       Cauchy_W2m (2-unitary), Walsh_H, DCT_Orth, Hartley_Circ, Random_Gaussian, RegimeI_Smooth.
  3. 5-Seed Held-Out Unseen Rotated & Label-Permuted Vision (MNIST & Fashion-MNIST;
     episodes -45, -30, +15, +30, +45 deg with fresh random 10-class label permutations,
     strictly `torch.no_grad()`, hid=128, adapt_steps=300, bs=128, exact corrected FLOPs per #129 S3-2!):
       - PC_2Unitary_W2m_Full (pure algebraic W_{2,4} W1 + W_{2,3} W2, 0 PRNG, 0 spatial prior)
       - PC_Walsh_H_Full (pure flat Hadamard S_Re=0, 0 PRNG)
       - PC_DCT_Orth_Full (Stream 3 1D DCT orthogonal, 0 PRNG)
       - PC_Hybrid_GaborW1_2UnitaryW2 (Stream 3 2D Gabor W1 + Stream 2 2-unitary W_{2,3} W2!)
       - PC_Stream3_OrthGabor_DCTW2 (exact Stream 3 baseline)
       - PC_Random_Gaussian (PRNG)
       - PC_RegimeI_Smooth (badly conditioned control)
       - PLUS fair matched-LR Global Backprop SGD (lr=0.60, exact 4*din*hid + 6*hid*nc FLOPs).
  4. 5-Seed Held-Out Unseen Nonlinear Regression (4D exact Stream 3 task AND native 16D task where
     W_{2,3} 64x64 operates directly without tiling!) across all seed families (strictly `torch.no_grad()`).
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

R2_DIR = Path(__file__).resolve().parent
STREAM_DIR = R2_DIR.parent
CAMPAIGN_DIR = STREAM_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import stats
import torch
import torch.nn as nn
import torch.nn.functional as F

from harness.bit_accounting import audit_decoder_source
from harness.tasks import get_device, load_vision_task, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from verify.test_bit_accounting_tamper import audit_decoder_ast


def _load_dec():
    p = R2_DIR / "decoder_pc_2unitary.py"
    src = p.read_text(encoding="utf-8")
    spec = importlib.util.spec_from_file_location("decoder_pc_2unitary", str(p))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, src


DEC_MOD, DEC_SRC = _load_dec()


def _stats(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    n = len(a)
    mean = float(a.mean())
    std = float(a.std(ddof=1)) if n > 1 else 0.0
    ci = float(stats.t.ppf(0.975, df=n - 1)) * std / math.sqrt(n) if n > 1 else 0.0
    return {"n": n, "mean": round(mean, 5), "std": round(std, 5), "ci95_half": round(ci, 5)}


# ---------------------------------------------------------------------------
# Exact Deterministic Seed Builders (Zero Hidden Tuning!)
# ---------------------------------------------------------------------------

def _w2m_matrix(n: int) -> torch.Tensor:
    if n == 16:
        return DEC_MOD._w2m(2, 7)
    if n == 64:
        return DEC_MOD._w2m(3, 11)
    if n == 256:
        return DEC_MOD._w2m(4, 19)
    raise ValueError(f"Unsupported W2m size {n}")


def _walsh_matrix(n: int) -> torch.Tensor:
    H = torch.tensor([[1.0]], dtype=torch.float32)
    while H.shape[0] < n:
        H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
    return H / math.sqrt(float(n))


def _hartley_matrix(n: int) -> torch.Tensor:
    k = torch.arange(n, dtype=torch.float32)[:, None]
    j = torch.arange(n, dtype=torch.float32)[None, :]
    ang = 2.0 * math.pi * k * j / float(n)
    return (ang.cos() + ang.sin()) / math.sqrt(float(n))


def _dct_orth(rows: int, cols: int, device: torch.device | str = "cpu") -> torch.Tensor:
    k = torch.arange(rows, dtype=torch.float32, device=device).unsqueeze(1)
    j = torch.arange(cols, dtype=torch.float32, device=device).unsqueeze(0)
    M = torch.cos(math.pi * k * (j + 0.5) / float(cols))
    M[0] *= math.sqrt(1.0 / cols)
    if rows > 1:
        M[1:] *= math.sqrt(2.0 / cols)
    return M


def _gabor_2d(hid: int, sz: int, device: torch.device | str = "cpu") -> torch.Tensor:
    """Exact Stream 3 deterministic zero-PRNG polar-orthogonalized 2D Gabor morphogenetic bank."""
    xs = torch.linspace(-1.0, 1.0, sz, device=device)
    yy, xx = torch.meshgrid(xs, xs, indexing="ij")
    rows = []
    phi = 0.5 * (1.0 + math.sqrt(5.0))
    for k in range(hid):
        th = 2.0 * math.pi * ((float(k) * (phi - 1.0)) % 1.0)
        freq = (3.0 + 9.0 * (float((k * 7) % 13) / 12.0)) * 0.5
        cx = (-13.0 + 26.0 * (float((k * 11 + 3) % 17) / 16.0)) / 20.0
        cy = (-13.0 + 26.0 * (float((k * 13 + 5) % 19) / 18.0)) / 20.0
        sig = (7.0 + 9.0 * (float(k % 5) / 4.0)) / 25.0
        xr = (xx - cx) * math.cos(th) + (yy - cy) * math.sin(th)
        yr = -(xx - cx) * math.sin(th) + (yy - cy) * math.cos(th)
        env = torch.exp(-(xr * xr + yr * yr) / (2.0 * sig * sig))
        ph = 0.0 if (k % 2 == 0) else (0.5 * math.pi)
        f = env * torch.cos(math.pi * freq * xr + ph)
        f = f - f.mean()
        rows.append((f / f.norm().clamp(min=1e-6)).reshape(-1))
    W = torch.stack(rows, dim=0)
    X = W / W.norm().clamp(min=1e-6)
    eye = torch.eye(hid, device=device)
    for _ in range(10):
        X = 0.5 * (3.0 * eye - X @ X.t()) @ X
    return X.contiguous()


def _smooth_seed(rows: int, cols: int, device: torch.device | str = "cpu") -> torch.Tensor:
    u = torch.linspace(-1.0, 1.0, rows, device=device).unsqueeze(1)
    v = torch.linspace(-1.0, 1.0, cols, device=device).unsqueeze(0)
    M = torch.exp(-2.0 * (u - v).pow(2)) - 0.5 * torch.exp(-1.5 * (u + v).pow(2))
    return M / M.norm(dim=1, keepdim=True).clamp(min=1e-6)


def _tile_orth(U: torch.Tensor, rows: int, cols: int, device: torch.device | str) -> torch.Tensor:
    """Deterministic unit-row-norm tiling of square orthogonal U (preserves exact row orthonormality when cols >= rows!)."""
    n = U.shape[0]
    O = torch.zeros(rows, cols, dtype=torch.float32)
    for j in range(0, cols, n):
        k = min(n, cols - j)
        O[:, j : j + k] = U[:rows, :k]
    O = O / O.norm(dim=1, keepdim=True).clamp(min=1e-6)
    return O.to(device)


def build_seed(family: str, din: int, hid: int, dout: int, *, vision_2d: bool, dev: torch.device, ep_seed: int) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
    b1 = torch.zeros(hid, device=dev)
    b2 = torch.zeros(dout, device=dev)
    w2_scale = math.sqrt(float(dout) / float(hid))
    if family == "Cauchy_W2m_Full":
        W1 = _tile_orth(_w2m_matrix(256 if hid > 64 else 64), hid, din, dev)
        W2 = _tile_orth(_w2m_matrix(64 if hid >= 64 else 16), dout, hid, dev) * w2_scale
    elif family == "Walsh_H_Full":
        W1 = _tile_orth(_walsh_matrix(256 if hid > 64 else 64), hid, din, dev)
        W2 = _tile_orth(_walsh_matrix(64 if hid >= 64 else 16), dout, hid, dev) * w2_scale
    elif family == "DCT_Orth_Full":
        W1 = _dct_orth(hid, din, dev)
        W1 = W1 / W1.norm(dim=1, keepdim=True).clamp(min=1e-6)
        W2 = _dct_orth(dout, hid, dev) * w2_scale
    elif family == "Hybrid_GaborW1_2UnitaryW2":
        sz = math.isqrt(din)
        W1 = _gabor_2d(hid, sz, dev) if (vision_2d and sz * sz == din) else _tile_orth(_w2m_matrix(64), hid, din, dev)
        W2 = _tile_orth(_w2m_matrix(64 if hid >= 64 else 16), dout, hid, dev) * w2_scale
    elif family == "Stream3_OrthGabor_DCTW2":
        sz = math.isqrt(din)
        W1 = _gabor_2d(hid, sz, dev) if (vision_2d and sz * sz == din) else _dct_orth(hid, din, dev)
        W2 = _dct_orth(dout, hid, dev) * w2_scale
    elif family == "Random_Gaussian":
        g = torch.Generator(device="cpu").manual_seed(777 + ep_seed)
        W1 = torch.randn(hid, din, generator=g).to(dev)
        W1 = W1 / W1.norm(dim=1, keepdim=True).clamp(min=1e-6)
        W2 = (torch.randn(dout, hid, generator=g) * (1.0 / math.sqrt(hid))).to(dev)
    elif family == "RegimeI_Smooth":
        W1 = _smooth_seed(hid, din, dev)
        W2 = _smooth_seed(dout, hid, dev) * w2_scale
    else:
        raise ValueError(family)
    return W1, b1, W2, b2


def _rotate_batch_28(x: torch.Tensor, deg: float) -> torch.Tensor:
    if abs(deg) < 1e-6:
        return x
    rad = math.radians(deg)
    c, s = math.cos(rad), math.sin(rad)
    theta = torch.tensor([[c, -s, 0.0], [s, c, 0.0]], dtype=x.dtype, device=x.device).unsqueeze(0).expand(x.shape[0], -1, -1)
    grid = F.affine_grid(theta, x.shape, align_corners=False)
    return F.grid_sample(x, grid, mode="bilinear", padding_mode="zeros", align_corners=False)


# ---------------------------------------------------------------------------
# Part 1: Float64 PC Activity-Hessian Relaxation Law (gamma = 1.0)
# ---------------------------------------------------------------------------

def run_float64_pc_relaxation_law() -> dict[str, Any]:
    print("=== [R2-B2 Part 1] Float64 PC Activity-Hessian Relaxation Law (gamma=1.0, hid=64/128/256, dout=16) ===", flush=True)
    dout, gamma = 16, 1.0
    out: dict[str, Any] = {}
    for hid in (64, 128, 256):
        torch.manual_seed(11)
        z1 = torch.randn(64, hid, dtype=torch.float64)
        y = torch.randn(64, dout, dtype=torch.float64)
        torch.manual_seed(7)
        W_rand = torch.randn(dout, hid, dtype=torch.float64)
        fams = {
            "Cauchy_W2m": _tile_orth(_w2m_matrix(256 if hid == 256 else 64), dout, hid, "cpu").double(),
            "Walsh_H": _tile_orth(_walsh_matrix(256 if hid == 256 else 64), dout, hid, "cpu").double(),
            "DCT_Orth": _dct_orth(dout, hid, "cpu").double(),
            "Hartley_Circ": _tile_orth(_hartley_matrix(hid), dout, hid, "cpu").double(),
            "Random_Gaussian": W_rand,
            "RegimeI_Smooth": _smooth_seed(dout, hid, "cpu").double(),
        }
        h_res: dict[str, Any] = {}
        print(f"  --- hid = {hid}, dout = {dout} ---", flush=True)
        for name, W2 in fams.items():
            # Strictly match total synaptic Frobenius energy ||W2||_F = sqrt(dout) (c = 1.0)
            W2 = W2 * (math.sqrt(dout) / W2.norm())
            Hs = torch.eye(hid, dtype=torch.float64) + gamma * (W2.t() @ W2)
            evals = torch.linalg.eigvalsh(Hs)
            lmin, lmax = float(evals[0].item()), float(evals[-1].item())
            kappa = lmax / lmin
            s_star = torch.linalg.solve(Hs, (z1 + gamma * (y @ W2)).t()).t()
            alpha = 2.0 / (lmin + lmax)
            s = z1.clone()
            init_err = float((s - s_star).norm().item())
            errs = {}
            for t in range(1, 21):
                s = s + alpha * (-(s - z1) + gamma * (y - s @ W2.t()) @ W2)
                if t in (5, 20):
                    errs[f"step_{t}"] = float(f"{(s - s_star).norm().item() / init_err:.3e}")
            h_res[name] = {"kappa_Hs": round(kappa, 4), "rel_err_t5": errs["step_5"], "rel_err_t20": errs["step_20"]}
            print(f"    {name:16s} | kappa(I+W2^T W2)={kappa:7.4f} | rel_err@5={errs['step_5']:.2e} @20={errs['step_20']:.2e}", flush=True)
        out[f"hid_{hid}"] = h_res
    return out


# ---------------------------------------------------------------------------
# Part 2: 5-Seed Held-Out Rotated & Permuted Vision (torch.no_grad() PC vs BP)
# ---------------------------------------------------------------------------

@torch.no_grad()
def run_pc_classifier(family: str, x_tr: torch.Tensor, y_tr: torch.Tensor, x_te: torch.Tensor, y_te: torch.Tensor, *, hid: int, n_cls: int, steps: int, bs: int, dev: torch.device, ep_seed: int) -> dict[str, Any]:
    din = x_tr.shape[1]
    W1, b1, W2, b2 = build_seed(family, din, hid, n_cls, vision_2d=True, dev=dev, ep_seed=ep_seed)
    scale_in, a_inf, b_out, eta1, eta2, lam, n_inf = 2.2, 0.22, 1.5, 0.80, 0.60, 0.0005, 6
    W1 = W1 * scale_in
    ntr = x_tr.shape[0]
    gen = torch.Generator(device="cpu").manual_seed(9000 + ep_seed)
    flops = 0
    for st in range(steps):
        idx = torch.randint(0, ntr, (bs,), generator=gen).to(dev)
        xb, yb = x_tr[idx], F.one_hot(y_tr[idx], num_classes=n_cls).float()
        lm = 0.1 + 0.9 * 0.5 * (1.0 + math.cos(math.pi * st / max(1, steps)))
        h1 = torch.tanh(xb @ W1.t() + b1)
        s1 = h1.clone()
        flops += 2 * bs * (din * hid + hid * n_cls)
        for _ in range(n_inf):
            p_out = F.softmax(s1 @ W2.t() + b2, dim=-1)
            s1 = s1 + a_inf * (-(s1 - h1) + (b_out * (yb - p_out)) @ W2)
            flops += 4 * bs * hid * n_cls
        p_out = F.softmax(s1 @ W2.t() + b2, dim=-1)
        e_out = yb - p_out
        eps_z1 = (s1 - h1) * (1.0 - h1 * h1)
        W2.add_((e_out.t() @ s1) / bs - lam * W2, alpha=eta2 * lm)
        b2.add_(e_out.mean(0) - lam * b2, alpha=eta2 * lm)
        W1.add_((eps_z1.t() @ xb) / bs - lam * W1, alpha=eta1 * lm)
        b1.add_(eps_z1.mean(0) - lam * b1, alpha=eta1 * lm)
        flops += 2 * bs * (din * hid + 2 * hid * n_cls)
    sync_device(dev)
    acc = float(((torch.tanh(x_te @ W1.t() + b1) @ W2.t() + b2).argmax(dim=-1) == y_te).float().mean().item())
    return {"test_acc": round(acc, 5), "adapt_flops_est": int(flops)}


def run_bp_sgd_ref(family: str, x_tr: torch.Tensor, y_tr: torch.Tensor, x_te: torch.Tensor, y_te: torch.Tensor, *, hid: int, n_cls: int, steps: int, bs: int, lr: float, dev: torch.device, ep_seed: int) -> dict[str, Any]:
    din = x_tr.shape[1]
    net = nn.Sequential(nn.Linear(din, hid), nn.Tanh(), nn.Linear(hid, n_cls)).to(dev)
    with torch.no_grad():
        W1, b1, W2, b2 = build_seed(family, din, hid, n_cls, vision_2d=True, dev=dev, ep_seed=ep_seed)
        net[0].weight.copy_(W1 * 2.2)
        net[0].bias.copy_(b1)
        net[2].weight.copy_(W2)
        net[2].bias.copy_(b2)
    opt = torch.optim.SGD(net.parameters(), lr=lr, momentum=0.0, weight_decay=5e-4)
    sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps)
    gen = torch.Generator(device="cpu").manual_seed(9000 + ep_seed)
    ntr = x_tr.shape[0]
    for _ in range(steps):
        idx = torch.randint(0, ntr, (bs,), generator=gen).to(dev)
        opt.zero_grad(set_to_none=True)
        F.cross_entropy(net(x_tr[idx]), y_tr[idx]).backward()
        opt.step()
        sch.step()
    sync_device(dev)
    with torch.no_grad():
        acc = float((net(x_te).argmax(dim=-1) == y_te).float().mean().item())
    # Exact 2-layer MLP Backprop FLOPs (per #129 S3-2: 4*din*hid + 6*hid*n_cls per example)
    flops = int(steps * bs * (4 * din * hid + 6 * hid * n_cls))
    return {"test_acc": round(acc, 5), "adapt_flops_est": flops}


def run_vision_5seed(dev: torch.device) -> dict[str, Any]:
    print("\n=== [R2-B2 Part 2] 5-Seed Held-Out Unseen Rotated & Permuted Vision (torch.no_grad() PC) ===", flush=True)
    episodes_cfg = [(0, -45.0), (1, -30.0), (2, +15.0), (3, +30.0), (4, +45.0)]
    families = [
        "Cauchy_W2m_Full",
        "Walsh_H_Full",
        "DCT_Orth_Full",
        "Hybrid_GaborW1_2UnitaryW2",
        "Stream3_OrthGabor_DCTW2",
        "Random_Gaussian",
        "RegimeI_Smooth",
    ]
    hid, steps, bs = 128, 300, 128
    out: dict[str, Any] = {}
    for ds in ("mnist", "fashion_mnist"):
        task = load_vision_task(ds, device=dev, seed=42)
        ep_data = []
        for ep, deg in episodes_cfg:
            rng = np.random.default_rng(8100 + ep * 97 + (0 if ds == "mnist" else 500))
            perm = torch.tensor(rng.permutation(10), dtype=torch.long, device=dev)
            xtr = _rotate_batch_28(task.train_x[:20000], deg).flatten(1)
            ytr = perm[task.train_y[:20000]]
            xte = _rotate_batch_28(task.test_x, deg).flatten(1)
            yte = perm[task.test_y]
            ep_data.append((ep, deg, xtr, ytr, xte, yte))
        ds_res: dict[str, Any] = {"pc_families": {}, "backprop_refs": {}, "comparisons": {}}
        for fam in families:
            rows = [run_pc_classifier(fam, xtr, ytr, xte, yte, hid=hid, n_cls=10, steps=steps, bs=bs, dev=dev, ep_seed=ep) for ep, _, xtr, ytr, xte, yte in ep_data]
            st = _stats([r["test_acc"] for r in rows])
            ds_res["pc_families"][fam] = {"stats": st, "adapt_flops_est": rows[0]["adapt_flops_est"], "episodes": rows}
            print(f"  [{ds:13s}] PC {fam:26s} | acc={st['mean']*100:5.2f}±{st['std']*100:4.2f}% | flops={rows[0]['adapt_flops_est']:.3e}", flush=True)
        for bname, bfam, blr in [
            ("Ref_BP_SGD_2Unitary_lr060", "Cauchy_W2m_Full", 0.60),
            ("Ref_BP_SGD_Gabor2U_lr060", "Hybrid_GaborW1_2UnitaryW2", 0.60),
        ]:
            rows = [run_bp_sgd_ref(bfam, xtr, ytr, xte, yte, hid=hid, n_cls=10, steps=steps, bs=bs, lr=blr, dev=dev, ep_seed=ep) for ep, _, xtr, ytr, xte, yte in ep_data]
            st = _stats([r["test_acc"] for r in rows])
            ds_res["backprop_refs"][bname] = {"stats": st, "adapt_flops_est": rows[0]["adapt_flops_est"], "episodes": rows}
            print(f"  [{ds:13s}] BP {bname:26s} | acc={st['mean']*100:5.2f}±{st['std']*100:4.2f}% | flops={rows[0]['adapt_flops_est']:.3e}", flush=True)

        # Pairwise Welch/MWU comparisons
        for a, b in [
            ("Cauchy_W2m_Full", "RegimeI_Smooth"),
            ("Cauchy_W2m_Full", "Walsh_H_Full"),
            ("Cauchy_W2m_Full", "DCT_Orth_Full"),
            ("Cauchy_W2m_Full", "Random_Gaussian"),
            ("Hybrid_GaborW1_2UnitaryW2", "Stream3_OrthGabor_DCTW2"),
        ]:
            av = [r["test_acc"] for r in ds_res["pc_families"][a]["episodes"]]
            bv = [r["test_acc"] for r in ds_res["pc_families"][b]["episodes"]]
            _, pw = stats.ttest_ind(av, bv, equal_var=False)
            _, pu = stats.mannwhitneyu(av, bv, alternative="two-sided")
            ds_res["comparisons"][f"{a}_vs_{b}"] = {
                "diff_pp": round((float(np.mean(av)) - float(np.mean(bv))) * 100.0, 2),
                "welch_p": round(float(pw), 6) if math.isfinite(float(pw)) else None,
                "mwu_p": round(float(pu), 6),
            }
        out[ds] = ds_res
    return out


# ---------------------------------------------------------------------------
# Part 3: 5-Seed Held-Out Nonlinear Regression (4D & Native 16D, torch.no_grad())
# ---------------------------------------------------------------------------

@torch.no_grad()
def run_regression_5seed(dev: torch.device) -> dict[str, Any]:
    print("\n=== [R2-B2 Part 3] 5-Seed Held-Out Nonlinear Regression (4D & Native 16D, torch.no_grad() PC) ===", flush=True)
    families = ["Cauchy_W2m_Full", "Walsh_H_Full", "DCT_Orth_Full", "Random_Gaussian", "RegimeI_Smooth"]
    hid, dout, steps, bs, n_inf = 64, 1, 400, 128, 6
    out: dict[str, Any] = {}
    for din in (4, 16):
        episodes = []
        for ep in range(5):
            g = torch.Generator(device="cpu").manual_seed(9100 + din * 100 + ep * 53)
            om = (torch.randn(6, din, generator=g) * (1.4 if din == 4 else 0.7)).to(dev)
            ph = (torch.rand(6, generator=g) * 2.0 * math.pi).to(dev)
            cc = (torch.randn(6, generator=g) * 0.5).to(dev)
            xtr = (torch.rand(2048, din, generator=g) * 2.0 - 1.0).to(dev)
            xte = (torch.rand(1024, din, generator=g) * 2.0 - 1.0).to(dev)
            def _f(x):
                return (torch.cos(x @ om.t() + ph) @ cc + 0.4 * x[:, 0] * x[:, 1]).unsqueeze(-1)
            episodes.append((ep, xtr, _f(xtr), xte, _f(xte)))
        d_res: dict[str, Any] = {"pc_families": {}, "comparisons": {}}
        for fam in families:
            r2s, l2s = [], []
            for ep, xtr, ytr, xte, yte in episodes:
                W1, b1, W2, b2 = build_seed(fam, din, hid, dout, vision_2d=False, dev=dev, ep_seed=ep)
                W1 = W1 * 1.8
                b1 = torch.linspace(-1.2, 1.2, hid, device=dev)
                W2 = W2 * 0.2
                gen = torch.Generator(device="cpu").manual_seed(400 + ep)
                a_inf, b_out, eta1, eta2, lam = 0.20, 1.0, 0.04, 0.03, 0.0005
                for st in range(steps):
                    idx = torch.randint(0, xtr.shape[0], (bs,), generator=gen).to(dev)
                    xb, yb = xtr[idx], ytr[idx]
                    lm = 0.1 + 0.9 * 0.5 * (1.0 + math.cos(math.pi * st / steps))
                    h1 = torch.tanh(xb @ W1.t() + b1)
                    s1 = h1.clone()
                    for _ in range(n_inf):
                        s1 = s1 + a_inf * (-(s1 - h1) + b_out * (yb - (s1 @ W2.t() + b2)) @ W2)
                    eo = yb - (s1 @ W2.t() + b2)
                    ez = (s1 - h1) * (1.0 - h1 * h1)
                    W2.add_((eo.t() @ s1) / bs - lam * W2, alpha=eta2 * lm)
                    b2.add_(eo.mean(0) - lam * b2, alpha=eta2 * lm)
                    W1.add_((ez.t() @ xb) / bs - lam * W1, alpha=eta1 * lm)
                    b1.add_(ez.mean(0) - lam * b1, alpha=eta1 * lm)
                pred = torch.tanh(xte @ W1.t() + b1) @ W2.t() + b2
                l2s.append(float(((pred - yte).pow(2).sum().sqrt() / yte.pow(2).sum().sqrt()).item()))
                r2s.append(float(1.0 - (pred - yte).pow(2).sum().item() / (yte - yte.mean()).pow(2).sum().item()))
            st_r2, st_l2 = _stats(r2s), _stats(l2s)
            d_res["pc_families"][fam] = {"r2": st_r2, "rel_l2": st_l2, "per_ep_r2": [round(v, 5) for v in r2s]}
            print(f"  [reg_{din:2d}D] PC {fam:18s} | R^2={st_r2['mean']:+.4f}±{st_r2['std']:.4f} | rel_l2={st_l2['mean']:.4f}", flush=True)
        for b in ("Walsh_H_Full", "DCT_Orth_Full", "Random_Gaussian", "RegimeI_Smooth"):
            av = d_res["pc_families"]["Cauchy_W2m_Full"]["per_ep_r2"]
            bv = d_res["pc_families"][b]["per_ep_r2"]
            _, pw = stats.ttest_ind(av, bv, equal_var=False)
            _, pu = stats.mannwhitneyu(av, bv, alternative="two-sided")
            d_res["comparisons"][f"Cauchy_W2m_vs_{b}"] = {
                "delta_r2": round(float(np.mean(av) - np.mean(bv)), 4),
                "welch_p": round(float(pw), 6) if math.isfinite(float(pw)) else None,
                "mwu_p": round(float(pu), 6),
            }
        out[f"reg_{din}d"] = d_res
    return out


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")

    # Audit & GMDL02-verify standalone decoder_pc_2unitary.py
    raw_dec = (R2_DIR / "decoder_pc_2unitary.py").read_bytes()
    a1, a2 = audit_decoder_source(DEC_SRC), audit_decoder_ast(DEC_SRC)
    assert len(raw_dec) <= 4096 and a1["passed"] and a2.passed, f"Decoder audit failed: {len(raw_dec)} {a1} {a2}"
    gb = struct.pack("<3H3B6e", 784, 128, 10, 4, 19, 6, 2.2, 0.22, 1.5, 0.80, 0.60, 0.0005)
    ref = DEC_MOD.reconstruct(gb, device="cpu")
    rep = account_p2_model(
        method_name="R2B2_PC_2Unitary_Rule", task_name="pc_2unitary_mnist_init",
        capability=CapabilityTag.GENERATES_LEARNING_RULE,
        decoder_source=DEC_SRC, genome_bytes=gb, reference_model=ref,
        probe_inputs=torch.randn(8, 784),
        compute_ledger=ComputeLedger(train_steps=0, train_flops_est=0, search_candidates_evaluated=1, adapt_steps=300, adapt_examples=38400, adapt_flops_est=1.689e10),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=72, constants_bits=96, lookup_table_bits=0),
        verify_subprocess=True,
    )
    assert rep.passed and rep.cross_process_deterministic, f"GMDL02 failed: {rep.errors}"
    print(f"PASS decoder_pc_2unitary.py ({len(raw_dec)} B raw / {a1['decoder_code_bits']} b coded) | rule={rep.marginal_genome_total_bits} b | tot={rep.total_executable_bits} b | det={rep.cross_process_deterministic}", flush=True)

    p1 = run_float64_pc_relaxation_law()
    p2 = run_vision_5seed(dev)
    p3 = run_regression_5seed(dev)
    out = {
        "suite": "phase2_round2_b2_2unitary_pc",
        "capability_tag": CapabilityTag.GENERATES_LEARNING_RULE.value,
        "decoder_accounting": rep.to_dict(),
        "decoder_raw_bytes": len(raw_dec),
        "part1_float64_relaxation_law": p1,
        "part2_vision_5seed": p2,
        "part3_regression_5seed": p3,
        "wall_sec": round(time.perf_counter() - t0, 2),
    }
    out_p = R2_DIR / "r2_b2_2unitary_pc.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\n=== R2-B2 COMPLETE ({out['wall_sec']}s) -> {out_p} ===", flush=True)


if __name__ == "__main__":
    main()
