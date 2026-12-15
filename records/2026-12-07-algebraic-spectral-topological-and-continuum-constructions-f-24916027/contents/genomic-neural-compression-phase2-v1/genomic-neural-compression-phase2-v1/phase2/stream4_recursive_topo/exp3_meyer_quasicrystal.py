#!/usr/bin/env python3
"""Phase 2 Stream 4 — H-RecTopo-3: Provable Diophantine Meyer-Set Diffraction Spectral Law.

Turns Phase 1's unproved empirical Regime II observation (`H3`, sqrt(p_k) mod 1) into an
exact proved mathematical theorem (Theorem RT-3) with explicit finite-N bounds, adversarial
frequency counterexamples (rational, Liouville, large-prime sqrt(p_k) vs Golden/Noble/Metallic),
and a functional MNIST comparison + width-scaling diagnosis.

Runs:
  - Exp 3A: Verification of Theorem RT-3 (Quadratic-Irrational Diophantine Lower Bound,
    5-Line Elementary Gershgorin Riesz-Frame Bound + Selberg Large-Sieve Bound, Exact
    Diffraction Singular-Value Convergence sigma_k(A/N) -> |sin(pi h r)/(pi h)| across
    sharp windows r=0.5..0.02, exact sign window 2/(pi(2m+1)), smooth tanh(beta) transition
    Regime I <-> II <-> III, and tunable stable rank srank ~ 1/r across N=64..2048).
  - Exp 3B (Adversarial Frequency Perturbation Counterexamples — Preempting Gate P2-4):
    Golden Ratio phi^{-1} (optimal Markoff 1/sqrt(5)) vs Metallic means vs Phase 1 sqrt(p_k)
    (showing degradation for large primes / large partial quotients like sqrt(19), sqrt(31), sqrt(271))
    vs Rational p/q (exact rank <= q collapse!) vs Liouville sum 10^{-k!} (exact multi-scale
    rank plateau collapse at q_2 = 100 for N in [64, 1024]!).
  - Exp 3C (Functional MNIST Test + Width-Scaling Diagnosis + GMDL02 Clean-Room Accounting):
    Compare Noble/Metallic vs Phase 1 sqrt(p_k) vs Rational vs Liouville Meyer weight generators
    on MNIST (3-seed Round 1 screen on MPS, strict GENERATES_TRAINED_PARAMS accounting) AND
    diagnose index-mode vs normalized-quadrature width scaling (H=32 -> 64 -> 128 -> 256).
"""
from __future__ import annotations

import json
import math
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

STREAM_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = STREAM_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import get_device, load_vision_task, sync_device
from phase2.stream4_recursive_topo.decoder_meyer_qc import reconstruct as meyer_reconstruct

DECODER_PATH = STREAM_DIR / "decoder_meyer_qc.py"
DECODER_SOURCE = DECODER_PATH.read_text(encoding="utf-8")


# ---------------------------------------------------------------------------
# Helpers: Diophantine distances, Meyer matrices, and diffraction spectra
# ---------------------------------------------------------------------------

def torus_dist(x: np.ndarray | float) -> np.ndarray | float:
    return np.abs(((np.asarray(x) + 0.5) % 1.0) - 0.5)


def primes_list(n: int) -> list[int]:
    ps: list[int] = []
    x = 2
    while len(ps) < n:
        if all(x % p != 0 for p in ps):
            ps.append(x)
        x += 1
    return ps


def build_meyer_matrix_np(
    N: int,
    alpha: float,
    beta_slope: float,
    r: float = 0.1,
    s0: float = 0.123456,
    window: str = "sharp",
    sharpness: float = 16.0,
) -> np.ndarray:
    ii = np.arange(N, dtype=np.float64)[:, None]
    jj = np.arange(N, dtype=np.float64)[None, :]
    z = (alpha * ii - beta_slope * jj + s0) % 1.0
    if window == "sharp":
        d = np.abs(((z + 0.5) % 1.0) - 0.5)
        return (d <= 0.5 * r).astype(np.float64) - r
    if window == "sign":
        return np.where(np.cos(2.0 * np.pi * z) >= 0.0, 1.0, -1.0)
    if window == "tanh":
        return np.tanh(sharpness * (np.cos(2.0 * np.pi * z) - math.cos(math.pi * r)))
    raise ValueError(window)


def spectral_metrics(A: np.ndarray) -> dict[str, Any]:
    s = np.linalg.svd(A, compute_uv=False)
    s_nz = s[s > 1e-12]
    s2 = s_nz * s_nz
    srank = float(s2.sum() / (s2[0] + 1e-30))
    p1 = s_nz / s_nz.sum()
    erank_rv = float(math.exp(-np.sum(p1 * np.log(p1 + 1e-30))))
    cum = np.cumsum(s2) / (s2.sum() + 1e-30)
    r99 = int(np.searchsorted(cum, 0.99) + 1)
    return {
        "svals_norm": (s / float(A.shape[0])),
        "srank": srank,
        "erank_rv": erank_rv,
        "r99": r99,
        "num_rank": int(len(s_nz)),
    }


def sharp_window_diffraction_sorted(r: float, H_max: int = 20000) -> np.ndarray:
    hs = np.arange(1, H_max + 1, dtype=np.float64)
    amps = np.abs(np.sin(np.pi * hs * r) / (np.pi * hs))
    # Each positive h appears twice (+h and -h)
    both = np.repeat(amps, 2)
    return np.sort(both)[::-1]


# ---------------------------------------------------------------------------
# Exp 3A: Theorem RT-3 Verification (Diophantine, Gershgorin/LS, Diffraction)
# ---------------------------------------------------------------------------

def run_exp3a() -> dict[str, Any]:
    print("\n=== EXP 3A: THEOREM RT-3 (DIOPHANTINE RIESZ-FRAME & MEYER DIFFRACTION LAW) ===")
    phi_inv = (math.sqrt(5.0) - 1.0) / 2.0
    sqrt2 = math.sqrt(2.0) % 1.0
    out: dict[str, Any] = {}

    # 1. Verify exact elementary Diophantine lower bounds for ALL q in 1..20000!
    dioph_check = {}
    slopes_dioph = [
        ("golden_phi_inv", phi_inv, lambda q: 1.0 / (math.sqrt(5.0) * q + 0.5)),
        ("silver_sqrt2", sqrt2, lambda q: 1.0 / ((2.0 * math.sqrt(2.0) + 0.5) * q)),
        ("sqrt3", math.sqrt(3.0) % 1.0, lambda q: 1.0 / ((2.0 * math.sqrt(3.0) + 0.5) * q)),
        ("sqrt5", math.sqrt(5.0) % 1.0, lambda q: 1.0 / ((2.0 * math.sqrt(5.0) + 0.5) * q)),
        ("sqrt19", math.sqrt(19.0) % 1.0, lambda q: 1.0 / ((2.0 * math.sqrt(19.0) + 0.5) * q)),
        ("sqrt31", math.sqrt(31.0) % 1.0, lambda q: 1.0 / ((2.0 * math.sqrt(31.0) + 0.5) * q)),
        ("sqrt271_p58", math.sqrt(271.0) % 1.0, lambda q: 1.0 / ((2.0 * math.sqrt(271.0) + 0.5) * q)),
    ]
    qs = np.arange(1, 20001, dtype=np.float64)
    for name, al, lb_fn in slopes_dioph:
        dists = torus_dist(qs * al)
        lbs = np.array([lb_fn(q) for q in qs])
        assert np.all(dists >= lbs - 1e-15), f"Diophantine bound violated for {name}!"
        emp_c = float(np.min(qs * dists))
        c_unif = float(np.min(qs * lbs))
        c_asymp = float(qs[-1] * lbs[-1])
        dioph_check[name] = {
            "alpha": round(al, 8),
            "emp_inf_q_norm_qa": round(emp_c, 6),
            "proved_c_uniform_all_q": round(c_unif, 6),
            "proved_c_asymptotic": round(c_asymp, 6),
            "all_20k_verified": True,
        }
        print(f"  Diophantine [{name:15s}]: emp inf q||q*a|| = {emp_c:.5f} >= uniform lb = {c_unif:.5f} (asymp = {c_asymp:.5f})")
    out["diophantine_bounds"] = dioph_check

    # 2. Verify 5-line Elementary Gershgorin Riesz-Frame Bound AND Selberg Large-Sieve Bound on U_H^* U_H!
    riesz_check = {}
    for N, H in [(128, 4), (256, 8), (512, 16), (1024, 32), (2048, 64)]:
        hs = np.array([h for h in range(-H, H + 1) if h != 0], dtype=np.float64)
        ii = np.arange(N, dtype=np.float64)[:, None]
        U_H = np.exp(2j * np.pi * phi_inv * ii * hs[None, :]) / math.sqrt(N)
        G_H = U_H.conj().T @ U_H
        ev = np.linalg.eigvalsh(G_H)
        max_dev = float(np.max(np.abs(ev - 1.0)))
        delta_H = float(np.min(torus_dist(np.arange(1, 2 * H + 1) * phi_inv)))
        H_harm = float(np.sum(1.0 / np.arange(1, H + 1)))
        eta_gersh = 2.0 * H_harm / (N * delta_H)
        eta_selberg = 1.0 / (N * delta_H)
        assert max_dev <= eta_gersh + 1e-12, (N, H, max_dev, eta_gersh)
        assert max_dev <= eta_selberg + 1e-12, (N, H, max_dev, eta_selberg)
        riesz_check[f"N{N}_H{H}"] = {
            "delta_H": round(delta_H, 6),
            "emp_max_eig_dev": round(max_dev, 6),
            "selberg_ls_bound": round(eta_selberg, 6),
            "gershgorin_5line_bound": round(eta_gersh, 6),
            "bounds_satisfied": True,
        }
        print(f"  Riesz Frame N={N:4d}, H={H:2d}: emp_dev={max_dev:.5f} <= Selberg={eta_selberg:.5f} <= Gersh={eta_gersh:.5f}")
    out["riesz_frame_bounds"] = riesz_check

    # 3. Exact Diffraction Singular-Value Convergence across sharp windows r in {0.5, 0.25, 0.1, 0.05, 0.02} at N=1024!
    diff_res = {}
    for r in (0.5, 0.25, 0.10, 0.05, 0.02):
        A = build_meyer_matrix_np(1024, phi_inv, sqrt2, r=r, window="sharp")
        m = spectral_metrics(A)
        th = sharp_window_diffraction_sorted(r, H_max=20000)
        top_k = min(64, int(2.0 / r) + 10)
        max_err_top20 = float(np.max(np.abs(m["svals_norm"][:20] - th[:20])))
        l2_err_top64 = float(np.linalg.norm(m["svals_norm"][:top_k] - th[:top_k]) / np.linalg.norm(th[:top_k]))
        srank_th = (r * (1.0 - r)) / ((math.sin(math.pi * r) / math.pi) ** 2)
        diff_res[f"r_{r:.2f}"] = {
            "sigma_1_emp": round(float(m["svals_norm"][0]), 5),
            "sigma_1_theory": round(float(th[0]), 5),
            "max_abs_err_top20": round(max_err_top20, 6),
            "rel_l2_err_top": round(l2_err_top64, 6),
            "srank_emp": round(m["srank"], 3),
            "srank_theory_exact": round(srank_th, 3),
            "erank_rv": round(m["erank_rv"], 2),
            "r99": m["r99"],
        }
        print(f"  Meyer Sharp r={r:.2f} (N=1024): s1={m['svals_norm'][0]:.5f} (th={th[0]:.5f}) | "
              f"top20_err={max_err_top20:.5f} | srank={m['srank']:.2f} (th={srank_th:.2f}) | erank_RV={m['erank_rv']:.1f}")
    out["sharp_window_diffraction_N1024"] = diff_res

    # 4. Exact Sign Window sgn(cos(2pi z)) -> exact 2/(pi (2m+1)) heavy tail!
    A_sgn = build_meyer_matrix_np(1024, phi_inv, sqrt2, window="sign")
    m_sgn = spectral_metrics(A_sgn)
    th_sgn = np.repeat([2.0 / (math.pi * (2 * j + 1)) for j in range(256)], 2)
    err_sgn_top30 = float(np.max(np.abs(m_sgn["svals_norm"][:30] - th_sgn[:30])))
    out["exact_sign_window_N1024"] = {
        "top6_emp": [round(float(x), 5) for x in m_sgn["svals_norm"][:6]],
        "top6_theory": [round(float(x), 5) for x in th_sgn[:6]],
        "max_abs_err_top30": round(err_sgn_top30, 6),
        "srank_emp": round(m_sgn["srank"], 4),
        "srank_theory_pi2_over_4": round((math.pi ** 2) / 4.0, 4),
        "erank_rv": round(m_sgn["erank_rv"], 2),
    }
    print(f"  Sign Window (N=1024): top30 max err vs 2/(pi*(2m+1)) = {err_sgn_top30:.5f}, "
          f"srank={m_sgn['srank']:.4f} (th pi^2/4={math.pi**2/4:.4f})")

    # 5. Smooth-to-Sharp Continuous 3-Regime Phase Transition via sharpness beta in {0.5, 2, 8, 32, 128, 512} at r=0.05!
    beta_sweep = {}
    for beta_sh in (0.5, 2.0, 8.0, 32.0, 128.0, 512.0):
        A_b = build_meyer_matrix_np(512, phi_inv, sqrt2, r=0.05, window="tanh", sharpness=beta_sh)
        A_b = A_b - A_b.mean()
        mb = spectral_metrics(A_b)
        beta_sweep[f"beta_{beta_sh}"] = {
            "srank": round(mb["srank"], 2),
            "erank_rv": round(mb["erank_rv"], 2),
            "r99": mb["r99"],
            "sigma_32_over_sigma_1": round(float(mb["svals_norm"][31] / mb["svals_norm"][0]), 5),
        }
        print(f"  Smooth->Sharp r=0.05, beta={beta_sh:5.1f} (N=512): srank={mb['srank']:6.2f} | "
              f"erank_RV={mb['erank_rv']:6.2f} | r99={mb['r99']:3d} | s32/s1={mb['svals_norm'][31]/mb['svals_norm'][0]:.5f}")
    out["three_regime_beta_transition"] = beta_sweep
    return out


# ---------------------------------------------------------------------------
# Exp 3B: Adversarial Frequency Perturbation Counterexamples (Preempting P2-4!)
# ---------------------------------------------------------------------------

def run_exp3b() -> dict[str, Any]:
    print("\n=== EXP 3B: ADVERSARIAL FREQUENCY COUNTEREXAMPLES (GOLDEN vs SQRT(P) vs RATIONAL vs LIOUVILLE) ===")
    phi_inv = (math.sqrt(5.0) - 1.0) / 2.0
    sqrt2 = math.sqrt(2.0) % 1.0
    # Liouville constant: sum_{k=1}^5 10^{-k!} = 0.110001000... (within 10^{-6} of 11/100!)
    liouville = sum(10.0 ** (-math.factorial(k)) for k in range(1, 6))
    liouville_b = sum(10.0 ** (-math.factorial(k)) * (2 if k == 1 else 1) for k in range(1, 6)) % 1.0

    # Test single-atom sharp window r=0.02 across scales N in {64, 128, 256, 512, 1024}!
    # Theory predicts:
    # - Golden / Silver: srank -> ~1/r = 50, erank grows smoothly!
    # - Rational q=7, q=13: exact num_rank <= q ALWAYS (exact rank collapse)!
    # - Liouville (~11/100): rank collapses & plateaus at <= 100 for ALL N <= 1024!
    # - Large prime sqrt(271) / sqrt(311) (Phase 1 H3 atom k=30..64): worse finite-N separation than Golden/Silver!
    families = [
        ("Golden_Silver_Optimal", phi_inv, sqrt2),
        ("Metallic_m1_m2", phi_inv, (math.sqrt(8.0) - 2.0) / 2.0),
        ("Phase1_SmallPrime_p2_p3", math.sqrt(2.0) % 1.0, math.sqrt(3.0) % 1.0),
        ("Phase1_LargePrime_p58_p59", math.sqrt(271.0) % 1.0, math.sqrt(277.0) % 1.0),
        ("Adversary_Rational_q7", 2.0 / 7.0, 3.0 / 7.0),
        ("Adversary_Rational_q13", 5.0 / 13.0, 8.0 / 13.0),
        ("Adversary_Liouville", liouville, liouville_b),
    ]
    out: dict[str, Any] = {"per_family_scaling_r002": {}, "diophantine_vs_spectral_error_sqrt_primes": {}}
    th = sharp_window_diffraction_sorted(0.02, H_max=20000)
    for name, al, be in families:
        rows = {}
        for N in (64, 128, 256, 512, 1024):
            A = build_meyer_matrix_np(N, al, be, r=0.02, window="sharp")
            m = spectral_metrics(A)
            spec_err_32 = float(np.linalg.norm(m["svals_norm"][:32] - th[:32]) / np.linalg.norm(th[:32]))
            rows[f"N{N}"] = {
                "num_rank": m["num_rank"],
                "srank": round(m["srank"], 2),
                "erank_rv": round(m["erank_rv"], 2),
                "r99": m["r99"],
                "diffraction_rel_l2_err_top32": round(spec_err_32, 5),
            }
        out["per_family_scaling_r002"][name] = rows
        print(f"  {name:27s} | N=1024: rank={rows['N1024']['num_rank']:4d} srank={rows['N1024']['srank']:5.2f} "
              f"erank_RV={rows['N1024']['erank_rv']:6.2f} diff_err32={rows['N1024']['diffraction_rel_l2_err_top32']:.4f}")

    # Direct quantitative correlation check: Diophantine constant c(sqrt(p_k)) vs finite-N diffraction error across 30 primes!
    ps = primes_list(60)
    qs_test = np.arange(1, 513, dtype=np.float64)
    c_vals, errs_vals = [], []
    prime_rows = []
    th_r05 = sharp_window_diffraction_sorted(0.05, H_max=10000)
    for k in range(30):
        p1, p2 = ps[2 * k], ps[2 * k + 1]
        al, be = math.sqrt(p1) % 1.0, math.sqrt(p2) % 1.0
        c_min = min(float(np.min(qs_test * torus_dist(qs_test * al))),
                    float(np.min(qs_test * torus_dist(qs_test * be))))
        A = build_meyer_matrix_np(256, al, be, r=0.05, window="sharp")
        m = spectral_metrics(A)
        d_err = float(np.linalg.norm(m["svals_norm"][:24] - th_r05[:24]) / np.linalg.norm(th_r05[:24]))
        c_vals.append(c_min)
        errs_vals.append(d_err)
        prime_rows.append({"k": k, "p1": p1, "p2": p2, "c_dioph_min": round(c_min, 5), "diff_err24": round(d_err, 5), "srank": round(m["srank"], 2)})
    corr = float(np.corrcoef(np.log(c_vals), np.log(errs_vals))[0, 1])
    out["diophantine_vs_spectral_error_sqrt_primes"] = {
        "n_prime_pairs": 30,
        "log_log_pearson_r_c_vs_err": round(corr, 4),
        "best_5": sorted(prime_rows, key=lambda x: x["diff_err24"])[:5],
        "worst_5": sorted(prime_rows, key=lambda x: -x["diff_err24"])[:5],
    }
    print(f"  30 Prime Pairs sqrt(p_k) (N=256, r=0.05): log-log Pearson r(c_Dioph, diff_err) = {corr:.4f}!")
    print(f"    Best pair: {out['diophantine_vs_spectral_error_sqrt_primes']['best_5'][0]}")
    print(f"    Worst pair: {out['diophantine_vs_spectral_error_sqrt_primes']['worst_5'][0]}")
    return out


# ---------------------------------------------------------------------------
# Exp 3C: Functional MNIST Test (Slope Families) + Width-Scaling Diagnosis + Accounting
# ---------------------------------------------------------------------------

class TrainableMeyerMLP(nn.Module):
    """Differentiable Meyer-quasicrystal MLP (2-layer 784 -> H -> 10) parameterized by K atom coeffs."""

    def __init__(self, H: int, K: int, al: torch.Tensor, be: torch.Tensor, r: float = 0.12, beta: float = 12.0, coord_mode: str = "index"):
        super().__init__()
        self.H, self.K, self.r, self.beta, self.coord_mode = H, K, r, beta, coord_mode
        self.register_buffer("al", al.clone())
        self.register_buffer("be", be.clone())
        self.s0 = nn.Parameter(torch.linspace(0.0, 1.0, K + 1)[:-1])
        self.c1 = nn.Parameter(torch.randn(K) * 0.5)
        self.c2 = nn.Parameter(torch.randn(K) * 0.5)
        self.b1 = nn.Parameter(torch.zeros(1))
        self.b2 = nn.Parameter(torch.zeros(10))

    def _make_W(self, m: int, n: int, c: torch.Tensor, layer_shift: float) -> torch.Tensor:
        dv = c.device
        if self.coord_mode == "index":
            ii = torch.arange(m, device=dv, dtype=torch.float32)[:, None, None]
            jj = torch.arange(n, device=dv, dtype=torch.float32)[None, :, None]
            z = self.al[None, None, :] * ii - self.be[None, None, :] * jj + (self.s0 + layer_shift * self.be)[None, None, :]
            scale = 1.0 / math.sqrt(float(self.K * n))
        else:
            # Sub-Nyquist continuous quadrature mode (normalized [0,1]^2 + 1/n quadrature weight!)
            uu = ((torch.arange(m, device=dv, dtype=torch.float32) + 0.5) / float(m))[:, None, None]
            vv = ((torch.arange(n, device=dv, dtype=torch.float32) + 0.5) / float(n))[None, :, None]
            # Keep frequencies bounded (sub-Nyquist <= 4 cycles!) so midpoint quadrature converges O(H^{-2})!
            fk = 1.0 + 3.0 * self.al
            gk = 1.0 + 3.0 * self.be
            z = fk[None, None, :] * uu - gk[None, None, :] * vv + (self.s0 + layer_shift * self.be)[None, None, :]
            scale = 1.0 / (math.sqrt(float(self.K)) * float(n))
        at = torch.tanh(self.beta * (torch.cos(2.0 * math.pi * z) - math.cos(math.pi * self.r)))
        return torch.einsum("ijk,k->ij", at, c) * scale

    def forward(self, x: torch.Tensor, H_override: int | None = None) -> torch.Tensor:
        H_cur = int(H_override or self.H)
        h = x.reshape(x.shape[0], -1)
        W1 = self._make_W(H_cur, h.shape[1], self.c1, 0.0)
        W2 = self._make_W(10, H_cur, self.c2, 1.0)
        if self.coord_mode == "index":
            # Layer 1 fan-in is fixed (784), Layer 2 fan-in is H_cur
            pass
        h = F.gelu(F.linear(h, W1) + self.b1)
        return F.linear(h, W2, self.b2)


def run_exp3c(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 3C: FUNCTIONAL MNIST SLOPE COMPARISON, WIDTH-SCALING DIAGNOSIS & ACCOUNTING ===")
    vis = load_vision_task("mnist", device=device, seed=42)
    K = 64
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    ps = primes_list(2 * K)
    liouv = sum(10.0 ** (-math.factorial(k)) for k in range(1, 6))

    slope_sets = {
        "Noble_Golden_SL2Z": (
            torch.tensor([((k + 1) * phi + 1.0) / ((k + 2) * phi + 1.0) % 1.0 for k in range(K)], dtype=torch.float32),
            torch.tensor([((k + 2) * phi + 1.0) / ((k + 3) * phi + 1.0) % 1.0 for k in range(K)], dtype=torch.float32),
        ),
        "Metallic_BoundedPQ": (
            torch.tensor([(math.sqrt((2 * k + 1) ** 2 + 4) - (2 * k + 1)) * 0.5 for k in range(K)], dtype=torch.float32),
            torch.tensor([(math.sqrt((2 * k + 2) ** 2 + 4) - (2 * k + 2)) * 0.5 for k in range(K)], dtype=torch.float32),
        ),
        "Phase1_SqrtPrimes": (
            torch.tensor([math.sqrt(ps[2 * k]) % 1.0 for k in range(K)], dtype=torch.float32),
            torch.tensor([math.sqrt(ps[2 * k + 1]) % 1.0 for k in range(K)], dtype=torch.float32),
        ),
        "Adversary_Rational_q7": (
            torch.tensor([((2 * k + 1) % 7) / 7.0 for k in range(K)], dtype=torch.float32),
            torch.tensor([((2 * k + 2) % 7) / 7.0 for k in range(K)], dtype=torch.float32),
        ),
        "Adversary_Liouville": (
            torch.tensor([((k + 1) * liouv) % 1.0 for k in range(K)], dtype=torch.float32),
            torch.tensor([((k + 2) * liouv) % 1.0 for k in range(K)], dtype=torch.float32),
        ),
    }

    out: dict[str, Any] = {
        "capability_tag": CapabilityTag.GENERATES_TRAINED_PARAMS.value,
        "mnist_slope_comparison_3seed": {},
        "width_scaling_diagnosis_H32_to_256": {},
        "accounting": {},
    }

    # 1. Functional MNIST test (3 seeds, H=64, K=64, 400 steps on MPS) comparing the 5 slope families!
    for sname, (al, be) in slope_sets.items():
        id_accs, ood_accs = [], []
        t0 = time.perf_counter()
        for seed in range(3):
            torch.manual_seed(seed)
            mod = TrainableMeyerMLP(H=64, K=K, al=al, be=be, r=0.12, beta=12.0, coord_mode="index").to(device)
            opt = torch.optim.AdamW(mod.parameters(), lr=2e-2, weight_decay=1e-4)
            for _ in range(400):
                bx, by = vis.sample_batch(512, split="train")
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(mod(bx), by)
                loss.backward()
                opt.step()
            ev = vis.evaluate(mod)
            id_accs.append(ev["id_acc"])
            ood_accs.append(ev["ood_mean_acc"])
        sync_device(device)
        wall = round(time.perf_counter() - t0, 3)
        out["mnist_slope_comparison_3seed"][sname] = {
            "id_acc_mean": round(float(np.mean(id_accs)), 5),
            "id_acc_std": round(float(np.std(id_accs, ddof=1)), 5),
            "ood_acc_mean": round(float(np.mean(ood_accs)), 5),
            "ood_acc_std": round(float(np.std(ood_accs, ddof=1)), 5),
            "per_seed_id": [round(x, 5) for x in id_accs],
            "train_steps": 400,
            "wall_sec_3seeds": wall,
        }
        print(f"  MNIST [{sname:22s}] (K={K}, H=64, 3s): ID={np.mean(id_accs):.4f} +/- {np.std(id_accs, ddof=1):.4f} | "
              f"OOD={np.mean(ood_accs):.4f}")

    # 2. Width-Scaling Diagnosis (train ONLY at H=32, unfold ZERO-SHOT to H=16, 32, 64, 128, 256!)
    # Compare Phase 1 Index Mode (super-Nyquist -> collapses!) vs Sub-Nyquist Continuous Quadrature Mode (converges!)
    al_m, be_m = slope_sets["Metallic_BoundedPQ"]
    for cmode in ("index", "quadrature_subnyquist"):
        torch.manual_seed(0)
        mod = TrainableMeyerMLP(H=32, K=64, al=al_m, be=be_m, r=0.25 if cmode != "index" else 0.12,
                                beta=4.0 if cmode != "index" else 12.0, coord_mode=cmode).to(device)
        opt = torch.optim.AdamW(mod.parameters(), lr=2e-2, weight_decay=1e-4)
        for _ in range(500):
            bx, by = vis.sample_batch(512, split="train")
            opt.zero_grad(set_to_none=True)
            F.cross_entropy(mod(bx), by).backward()
            opt.step()
        mod.eval()
        w_res = {}
        with torch.no_grad():
            for H_eval in (16, 32, 64, 128, 256):
                # Evaluate zero-shot at H_eval with ZERO retraining!
                correct = 0
                n_tot = vis.test_x.shape[0]
                for i in range(0, n_tot, 1024):
                    preds = mod(vis.test_x[i : i + 1024], H_override=H_eval).argmax(-1)
                    correct += int((preds == vis.test_y[i : i + 1024]).sum().item())
                w_res[f"H{H_eval}"] = round(correct / float(n_tot), 5)
        out["width_scaling_diagnosis_H32_to_256"][cmode] = w_res
        print(f"  Width-Scaling H=32->256 [{cmode:22s}]: {w_res}")

    # 3. Clean-Room P2 Accounting on standalone decoder_meyer_qc.py (strict Section 7 separation!):
    # (a) Explicitly UNTRAINED deterministic architectural init -> GENERATES_ARCHITECTURE (train_steps=0)
    K_ac = 32
    dims = [784, 64, 10]
    s0_arr = np.linspace(0.0, 1.0, K_ac + 1)[:-1].astype("<f4")
    c_arr = (np.sin(np.arange(K_ac * 2, dtype=np.float64) + 1.0) * 0.25).astype("<f4")
    gb_arch = (b"MQ01" + struct.pack("<6B", 2, 1, 0, K_ac, len(dims), 0)
               + struct.pack(f"<{len(dims)}H", *dims)
               + struct.pack("<2f", 0.12, 12.0)
               + s0_arr.tobytes() + c_arr.tobytes())
    ref_arch = meyer_reconstruct(gb_arch, device="cpu")
    rep_arch = account_p2_model(
        method_name="meyer_qc_untrained_arch_init",
        task_name="mnist_mlp_H64_untrained_init",
        capability=CapabilityTag.GENERATES_ARCHITECTURE,
        decoder_source=DECODER_SOURCE,
        genome_bytes=gb_arch,
        reference_model=ref_arch,
        probe_inputs=torch.randn(4, 1, 28, 28),
        compute_ledger=ComputeLedger(),
        marginal_breakdown=MarginalBitBreakdown(architecture_bits=128, constants_bits=(len(gb_arch) - 16) * 8),
        device="cpu",
        verify_subprocess=True,
    )
    assert rep_arch.passed, f"Meyer QC arch accounting failed: {rep_arch.errors}"
    out["accounting"]["meyer_qc_untrained_arch_init"] = rep_arch.to_dict()
    print(f"  [P2-ACCT PASS] meyer_qc_untrained_arch_init (GENERATES_ARCHITECTURE): "
          f"raw={rep_arch.marginal_genome_raw_bits}b coded={rep_arch.marginal_genome_coded_bits}b total={rep_arch.total_executable_bits}b")

    # (b) Explicitly MNIST-TRAINED Phase1_SqrtPrimes Meyer MLP (K=64, H=64, 400 steps) -> GENERATES_TRAINED_PARAMS!
    t0_tr = time.perf_counter()
    torch.manual_seed(0)
    al_p, be_p = slope_sets["Phase1_SqrtPrimes"]
    mod_tr = TrainableMeyerMLP(H=64, K=K, al=al_p, be=be_p, r=0.12, beta=12.0, coord_mode="index").to(device)
    # Zero biases so it maps 1-to-1 to decoder_meyer_qc.py (zero-bias Meyer MLP)
    mod_tr.b1.requires_grad_(False); mod_tr.b2.requires_grad_(False)
    opt_tr = torch.optim.AdamW([mod_tr.s0, mod_tr.c1, mod_tr.c2], lr=2e-2, weight_decay=1e-4)
    for _ in range(400):
        bx, by = vis.sample_batch(512, split="train")
        opt_tr.zero_grad(set_to_none=True)
        F.cross_entropy(mod_tr(bx), by).backward()
        opt_tr.step()
    sync_device(device)
    wall_tr = round(time.perf_counter() - t0_tr, 3)
    with torch.no_grad():
        s0_tr = mod_tr.s0.detach().cpu().numpy().astype("<f4")
        c_tr = np.concatenate([mod_tr.c1.detach().cpu().numpy(), mod_tr.c2.detach().cpu().numpy()]).astype("<f4")
    gb_tr = (b"MQ01" + struct.pack("<6B", 1, 1, 0, K, len(dims), 0)
             + struct.pack(f"<{len(dims)}H", *dims)
             + struct.pack("<2f", 0.12, 12.0)
             + s0_tr.tobytes() + c_tr.tobytes())
    ref_tr = meyer_reconstruct(gb_tr, device="cpu")
    ev_tr = vis.evaluate(meyer_reconstruct(gb_tr, device=device))
    flops_tr = float(400 * 512 * (784 * 64 + 64 * 10) * 6)
    rep_tr = account_p2_model(
        method_name="meyer_qc_sqrtprimes_mnist_trained",
        task_name="mnist_mlp_H64",
        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
        decoder_source=DECODER_SOURCE,
        genome_bytes=gb_tr,
        reference_model=ref_tr,
        probe_inputs=vis.test_x[:8].cpu(),
        compute_ledger=ComputeLedger(train_steps=400, train_flops_est=flops_tr, search_candidates_evaluated=1, train_wall_sec=wall_tr),
        marginal_breakdown=MarginalBitBreakdown(precision_bits=64, architecture_bits=128, constants_bits=(len(gb_tr) - 24) * 8),
        device="cpu",
        verify_subprocess=True,
    )
    assert rep_tr.passed, f"Meyer QC trained accounting failed: {rep_tr.errors}"
    out["accounting"]["meyer_qc_sqrtprimes_mnist_trained"] = {
        "eval_reconstructed": ev_tr,
        "accounting": rep_tr.to_dict(),
    }
    print(f"  [P2-ACCT PASS] meyer_qc_sqrtprimes_mnist_trained (GENERATES_TRAINED_PARAMS): "
          f"id={ev_tr['id_acc']:.4f} raw={rep_tr.marginal_genome_raw_bits}b coded={rep_tr.marginal_genome_coded_bits}b total={rep_tr.total_executable_bits}b")
    return out


def main() -> None:
    t0 = time.perf_counter()
    device = get_device("auto")
    print(f"Running H-RecTopo-3 on device={device}")
    results = {
        "hypothesis": "H-RecTopo-3",
        "device": str(device),
        "exp3a_theorem_rt3_verification": run_exp3a(),
        "exp3b_adversarial_frequency_counterexamples": run_exp3b(),
        "exp3c_functional_mnist_and_width_diagnosis": run_exp3c(device),
        "total_wall_sec": round(time.perf_counter() - t0, 3),
    }
    if device.type == "mps":
        results["peak_mps_memory_mb"] = round(torch.mps.driver_allocated_memory() / (1024 * 1024), 2)
    out_path = STREAM_DIR / "exp3_meyer_quasicrystal_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {results['total_wall_sec']} s.")


if __name__ == "__main__":
    main()
