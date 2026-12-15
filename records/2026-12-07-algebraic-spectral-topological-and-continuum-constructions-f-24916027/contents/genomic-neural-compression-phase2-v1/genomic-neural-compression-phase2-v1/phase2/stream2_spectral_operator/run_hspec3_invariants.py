#!/usr/bin/env python3
"""Phase 2 Stream 2 — H-Spec-3 Quantitative Spectral-Invariant Laws & Counterexamples.

Tests three quantitative spectral-invariant laws and active P2-4 counterexamples:
  3A. Trained-Transformer RoPE Nyquist Parity Counterfactual (5 seeds, V=64, L=16->256):
      Tests whether replacing ONE single RoPE frequency (omega_{h-1} = 10000^{-(h-1)/h} -> pi,
      ZERO extra params / FLOPs / bits!) breaks the analytical collision ceiling A*(L, V)
      in gradient-trained (AdamW) SmallRoPETransformers, and measures learned Nyquist-channel
      attention energy rho_pi and Layer-0 shift alignment predicting L=64/128/256 OOD recall!
  3B. Triple Separation of Mutually Unbiased Unitary Generators (N = 16, 64, 256 + prime N = 17):
      Explicitly differentiating beyond linear circulant-diagonal universality (Schmid 2000;
      Huhtanen-Peramaki 2015; CDFlow 2025) along three orthogonal invariants:
        (I1) Mutual coherence sqrt(N) * mu(U),
        (I2) Alternating-commutant Jacobian rank & condition number kappa(J_{M_K}) at K=2..N+2,
        (I3) Bipartite Matrix Product Operator (MPO) Schmidt rank chi_MPO & operator entropy S_op(U),
      PLUS adversarial P2-4 counterexamples: reducible BlockDiag (hard rank ceiling N^2/2),
      poor-expander LocalCayley (~9x condition explosion), and prime N=17 (where Cauchy W_{2,m}
      is algebraically undefined and truncated/padded variants lose unitarity).
  3C. Quantitative OOD Correlation Laws (Spearman rho & Pearson R^2):
      (i) Learned Nyquist-channel energy rho_pi + shift alignment vs OOD L=64/128/256 recall;
      (ii) PDE spectral transfer-function smoothness/high-freq decay vs N=256 & hf OOD error.
"""
from __future__ import annotations

import importlib.util
import json
import math
import os
import sys
import time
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

from harness.tasks import get_device, sync_device
from phase2.infra.p2_benchmarks import LongRangeAssociativeRecallBenchmark, PDEOperatorBenchmarkP2


def _load_dec_gsf():
    p = STREAM_DIR / "decoder_gsf_v2.py"
    spec = importlib.util.spec_from_file_location("decoder_gsf_v2", str(p))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


DEC_GSF = _load_dec_gsf()


def exact_rope_ceiling(L: int, V: int) -> float:
    m = max(2, L // 2)
    p = 1.0 - 1.0 / float(V - 2)
    return sum(p ** r for r in range(m)) / float(m)


def _stats(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    n = len(a)
    mean = float(a.mean())
    std = float(a.std(ddof=1)) if n > 1 else 0.0
    ci = float(stats.t.ppf(0.975, df=n - 1)) * std / math.sqrt(n) if n > 1 else 0.0
    return {"n": n, "mean": round(mean, 5), "std": round(std, 5), "ci95_half": round(ci, 5)}


# =============================================================================
# 3A. TRAINED-TRANSFORMER ROPE NYQUIST PARITY COUNTERFACTUAL (5 SEEDS)
# =============================================================================

@torch.no_grad()
def inspect_rope_spectral_diagnostics(model: nn.Module, d_model: int, n_heads: int) -> dict[str, float]:
    """Compute exact spectral diagnostics of Layer 0 & Layer 1 RoPE QK bilinear forms.

    For each head h_i and RoPE frequency pair r in 0..h-1 (where h = head_dim // 2):
      - Extract Q_r (2 x d) and K_r (2 x d) rows for pair r.
      - Energy E_r = ||Q_r^T K_r||_F^2 (exact contribution of frequency r to QK^T).
      - Rotation-commutant alignment eta_r: fraction of Frobenius energy in the SO(2)-commutant
        subspace (a*I + b*J) of the 2x2 paired-frequency cross-Gram Q_r K_r^T.
    Reports:
      - l1_nyquist_energy_frac: fraction of Layer-1 QK^T energy on the last RoPE pair (r = h-1,
        where omega_{h-1} = pi in NyquistPiRoPE vs 10000^{-(h-1)/h} in StdRoPE!).
      - l0_highfreq_energy_frac: fraction of Layer-0 QK^T energy on top-2 high frequencies (r=0,1).
      - l1_commutant_eta: energy-weighted SO(2) commutant alignment across Layer-1 pairs.
    """
    hd = d_model // n_heads
    h = hd // 2
    res: dict[str, float] = {}
    for li, blk in enumerate(model.b):
        # blk[1] is qkv Linear(d, 3*d)
        W = blk[1].weight.detach().cpu().float()  # [3*d, d]
        Wq = W[:d_model].view(n_heads, hd, d_model)
        Wk = W[d_model : 2 * d_model].view(n_heads, hd, d_model)
        freq_e = np.zeros(h, dtype=np.float64)
        comm_num = 0.0
        comm_den = 0.0
        for hi in range(n_heads):
            for r in range(h):
                # Pair (r, r + h) is the 2D RoPE rotation plane!
                qr = torch.stack([Wq[hi, r], Wq[hi, r + h]], dim=0)  # [2, d]
                kr = torch.stack([Wk[hi, r], Wk[hi, r + h]], dim=0)  # [2, d]
                G = (qr @ kr.T).numpy().astype(np.float64)  # [2, 2]
                e_r = float((G * G).sum())
                freq_e[r] += e_r
                # SO(2) commutant projection of 2x2 matrix G: a = (G00+G11)/2, b = (G01-G10)/2
                a_c = 0.5 * (G[0, 0] + G[1, 1])
                b_c = 0.5 * (G[0, 1] - G[1, 0])
                comm_num += 2.0 * (a_c * a_c + b_c * b_c)
                comm_den += e_r
        tot_e = float(freq_e.sum()) + 1e-12
        res[f"l{li}_last_freq_energy_frac"] = round(float(freq_e[-1] / tot_e), 5)
        res[f"l{li}_top2_freq_energy_frac"] = round(float((freq_e[0] + freq_e[1]) / tot_e), 5)
        res[f"l{li}_commutant_eta"] = round(float(comm_num / (comm_den + 1e-12)), 5)
    return res


def run_exp3a_trained_rope_counterfactual(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2, 3, 4), steps: int = 2400) -> dict[str, Any]:
    print("=== [Exp 3A] Trained-Transformer RoPE Nyquist Parity Counterfactual (5 seeds, V=64, L=16..256) ===", flush=True)
    lengths = (16, 32, 64, 128, 256)
    bench = LongRangeAssociativeRecallBenchmark(vocab_size=64, train_len=16, eval_lengths=lengths, device=dev, seed=42)
    d_model, n_heads, n_layers, d_ff = 64, 4, 2, 128
    theory = {f"L={L}": round(exact_rope_ceiling(L, 64), 5) for L in lengths}

    runs: dict[str, list[dict[str, Any]]] = {"StdRoPE": [], "NyquistPiRoPE": []}
    for mode, ca in [("StdRoPE", 1), ("NyquistPiRoPE", 3)]:
        for seed in seeds:
            torch.manual_seed(55000 + seed)  # IDENTICAL init & batch stream for StdRoPE vs NyquistPiRoPE!
            t0 = time.perf_counter()
            model = DEC_GSF._N(2, [64, d_model, n_heads, n_layers, d_ff, ca]).to(dev)
            opt = torch.optim.AdamW(model.parameters(), lr=4e-3, weight_decay=1e-2)
            sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=steps, eta_min=2e-4)
            model.train()
            for st in range(steps):
                # Deterministic identical data stream per (seed, step) across StdRoPE vs NyquistPiRoPE!
                inp, tgt, msk = bench.sample_batch(256, seq_len=16, seed=100000 * seed + st)
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(model(inp)[msk], tgt[msk])
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                opt.step()
                sch.step()
            sync_device(dev)
            dt = time.perf_counter() - t0
            ev = bench.evaluate(model, batch_size=512)
            diag = inspect_rope_spectral_diagnostics(model, d_model, n_heads)
            runs[mode].append({"seed": seed, "metrics": ev, "diagnostics": diag, "wall_sec": round(dt, 2)})
            print(
                f"  [{mode:14s}|s={seed}] L16={ev['id_tok_acc']*100:5.2f}% L32={ev['ood_L32_tok_acc']*100:5.2f}% "
                f"L64={ev['ood_L64_tok_acc']*100:5.2f}% L128={ev['ood_L128_tok_acc']*100:5.2f}% L256={ev['ood_L256_tok_acc']*100:5.2f}% "
                f"| rho_pi(L1)={diag['l1_last_freq_energy_frac']:.3f} eta(L1)={diag['l1_commutant_eta']:.3f} | {dt:.1f}s",
                flush=True,
            )

    summary: dict[str, Any] = {"theory_ceiling": theory, "modes": {}, "welch_mwu": {}, "correlations": {}}
    metric_keys = ["id_tok_acc", "ood_L32_tok_acc", "ood_L64_tok_acc", "ood_L128_tok_acc", "ood_L256_tok_acc"]
    for mode in ("StdRoPE", "NyquistPiRoPE"):
        summary["modes"][mode] = {
            mk: _stats([r["metrics"][mk] for r in runs[mode]]) for mk in metric_keys
        }
        summary["modes"][mode]["l1_last_freq_energy_frac"] = _stats([r["diagnostics"]["l1_last_freq_energy_frac"] for r in runs[mode]])
        summary["modes"][mode]["l1_commutant_eta"] = _stats([r["diagnostics"]["l1_commutant_eta"] for r in runs[mode]])

    for mk in metric_keys:
        av = [r["metrics"][mk] for r in runs["NyquistPiRoPE"]]
        bv = [r["metrics"][mk] for r in runs["StdRoPE"]]
        t_st, p_w = stats.ttest_ind(av, bv, equal_var=False)
        u_st, p_u = stats.mannwhitneyu(av, bv, alternative="two-sided")
        summary["welch_mwu"][mk] = {
            "nyquist_mean": round(float(np.mean(av)), 5),
            "std_mean": round(float(np.mean(bv)), 5),
            "lift_pct_pts": round((float(np.mean(av)) - float(np.mean(bv))) * 100.0, 2),
            "welch_t": round(float(t_st), 4) if math.isfinite(float(t_st)) else None,
            "welch_p": round(float(p_w), 6) if math.isfinite(float(p_w)) else None,
            "mwu_p": round(float(p_u), 6),
        }

    # Correlation between learned Nyquist-channel energy frac rho_pi(L1) and OOD recall across all 10 runs!
    all_runs = runs["StdRoPE"] + runs["NyquistPiRoPE"]
    rho_pi = np.array([r["diagnostics"]["l1_last_freq_energy_frac"] for r in all_runs])
    for mk in ("id_tok_acc", "ood_L32_tok_acc", "ood_L64_tok_acc", "ood_L128_tok_acc"):
        yv = np.array([r["metrics"][mk] for r in all_runs])
        r_p, p_p = stats.pearsonr(rho_pi, yv)
        r_s, p_s = stats.spearmanr(rho_pi, yv)
        summary["correlations"][f"rho_pi_vs_{mk}"] = {
            "pearson_r": round(float(r_p), 4),
            "r2": round(float(r_p * r_p), 4),
            "pearson_p": round(float(p_p), 6),
            "spearman_rho": round(float(r_s), 4),
            "spearman_p": round(float(p_s), 6),
        }

    print(f"  Theory A*(L,64): { {k: round(v*100, 2) for k, v in theory.items()} }", flush=True)
    for mk, st_d in summary["welch_mwu"].items():
        print(f"  LIFT {mk:18s}: Std={st_d['std_mean']*100:5.2f}% -> NyquistPi={st_d['nyquist_mean']*100:5.2f}% ({st_d['lift_pct_pts']:+5.2f} pp) | p_W={st_d['welch_p']} p_U={st_d['mwu_p']}", flush=True)
    return {"summary": summary, "runs": runs}


# =============================================================================
# 3B. TRIPLE SEPARATION OF MUTUALLY UNBIASED UNITARY OPERATORS (N=16,64,256 + PRIME N=17)
# =============================================================================

def _build_cauchy_w2m(m: int, poly: int) -> np.ndarray:
    qc = 1 << m
    Mc, tc = DEC_GSF._gf(m, poly)
    tt = tc[Mc]
    xc, yc = np.divmod(np.arange(qc * qc), qc)
    q0 = tt[xc, yc]
    m2, m3 = Mc[(Mc[2] == 1).argmax()], Mc[(Mc[3] == 1).argmax()]
    f = lambda u, v: tt[u[:, None], v]
    bits = q0[:, None] ^ q0 ^ f(m2[xc], xc) ^ f(m3[xc], yc) ^ f(m3[yc], xc) ^ f(m2[yc], yc)
    return (1.0 - 2.0 * bits.astype(np.float64)) / float(qc)


def _build_walsh(n: int) -> np.ndarray:
    H = np.array([[1.0]], dtype=np.float64)
    while H.shape[0] < n:
        H = np.block([[H, H], [H, -H]])
    return H / math.sqrt(float(n))


def _build_hartley(n: int) -> np.ndarray:
    k = np.arange(n, dtype=np.float64)[:, None]
    j = np.arange(n, dtype=np.float64)[None, :]
    ang = 2.0 * math.pi * k * j / float(n)
    return (np.cos(ang) + np.sin(ang)) / math.sqrt(float(n))


def _build_dct2(n: int) -> np.ndarray:
    k = np.arange(n, dtype=np.float64)[:, None]
    j = np.arange(n, dtype=np.float64)[None, :]
    M = np.cos(math.pi * k * (j + 0.5) / float(n))
    M[0] *= math.sqrt(1.0 / n)
    M[1:] *= math.sqrt(2.0 / n)
    return M


def _build_local_cayley(n: int) -> np.ndarray:
    """Nearest-neighbor 1D Givens-chain orthogonal operator (spectral gap O(1/N^2))."""
    U = np.eye(n, dtype=np.float64)
    c, s = math.cos(math.pi / 4.0), math.sin(math.pi / 4.0)
    for start in (0, 1):
        for i in range(start, n - 1, 2):
            r0 = c * U[i] - s * U[i + 1]
            r1 = s * U[i] + c * U[i + 1]
            U[i], U[i + 1] = r0, r1
    return U


def _build_block_diag(n: int) -> np.ndarray:
    """Reducible 2-block commutant I_2 kron H_{N/2} (hard alternating rank ceiling N^2/2)."""
    H = _build_walsh(n // 2)
    U = np.zeros((n, n), dtype=np.float64)
    U[: n // 2, : n // 2] = H
    U[n // 2 :, n // 2 :] = H
    return U


def _build_haar(n: int, seed: int = 12345) -> np.ndarray:
    rng = np.random.default_rng(seed)
    A = rng.standard_normal((n, n))
    Q, R = np.linalg.qr(A)
    Q *= np.sign(np.diag(R))[None, :]
    return Q


def mpo_bipartite_invariants(U: np.ndarray, tol: float = 1e-6) -> dict[str, float]:
    """Exact bipartite Realignment (Dual-Unitarity) & Partial-Transpose (2-Unitarity / AME(4,q)) invariants.

    For N = s * s, reshapes U into a 4-leg tensor U[i1, i2, j1, j2]:
      - Realignment U^R[(i1, j1), (i2, j2)] : dual-unitarity / MPO operator entanglement (chi_Re, S_Re).
      - Partial Transpose U^Gamma[(i1, j2), (i2, j1)] : 2-unitarity / swap entanglement (chi_PT, S_PT).
    A unitary U is a 2-unitary / perfect 4-leg tensor (AME(4, s)) iff BOTH U^R and U^Gamma are unitary,
    achieving exact maximal entropies S_Re = S_PT = log2(N) bits!
    """
    N = U.shape[0]
    s = int(round(math.sqrt(N)))
    assert s * s == N, f"N={N} is not a perfect square"
    U4 = U.reshape(s, s, s, s)
    max_h = math.log2(float(N))

    def _chan(M: np.ndarray) -> tuple[float, int, float]:
        err = float(np.max(np.abs(M @ M.conj().T - np.eye(N))))
        sv = np.linalg.svd(M / math.sqrt(float(N)), compute_uv=False)
        p = sv * sv
        p = p / max(1e-30, float(p.sum()))
        p_nz = p[p > 1e-18]
        ent = float(-(p_nz * np.log2(p_nz)).sum())
        chi = int(np.sum(sv > tol * sv[0]))
        return err, chi, ent

    re_err, chi_re, s_re = _chan(U4.transpose(0, 2, 1, 3).reshape(N, N))
    pt_err, chi_pt, s_pt = _chan(U4.transpose(0, 3, 1, 2).reshape(N, N))
    return {
        "realign_unitarity_err": float(f"{re_err:.2e}"),
        "chi_re_1e6": chi_re,
        "s_re_bits": round(s_re, 4),
        "s_re_ratio": round(s_re / max_h, 4),
        "pt_unitarity_err": float(f"{pt_err:.2e}"),
        "chi_pt_1e6": chi_pt,
        "s_pt_bits": round(s_pt, 4),
        "s_pt_ratio": round(s_pt / max_h, 4),
        "max_entropy_bits": round(max_h, 4),
        "is_exact_2unitary": bool(re_err < 1e-10 and pt_err < 1e-10),
    }


def alternating_jacobian_invariants(U: np.ndarray, ks: tuple[int, ...] = (2, 4, 8, 16, 17, 18), n_trials: int = 3) -> dict[str, Any]:
    """Compute exact Jacobian rank & condition number of M_K = D_K U D_{K-1} U^T ... D_1."""
    N = U.shape[0]
    out: dict[str, Any] = {}
    for K in ks:
        ranks, conds, smin_ratios = [], [], []
        for tr in range(n_trials):
            rng = np.random.default_rng(7000 + 31 * K + tr)
            # Well-conditioned bounded diagonals in [0.6, 1.4] with random signs
            ds = [(rng.choice([-1.0, 1.0], size=N) * rng.uniform(0.6, 1.4, size=N)) for _ in range(K)]
            # Build prefix & suffix matrices so dM/d(d_k[i]) is exact without autograd overhead!
            # M_K = D_{K-1} U_{K-2} ... D_1 U_0 D_0 where U_t = U if t even else U.T
            mats_U = [U if (t % 2 == 0) else U.T for t in range(K - 1)]
            # Left[k] = D_{K-1} U_{K-2} ... U_k (size N x N); Right[k] = U_{k-1} D_{k-2} ... D_0
            left = [None] * K
            left[K - 1] = np.eye(N, dtype=np.float64)
            for k in range(K - 2, -1, -1):
                left[k] = left[k + 1] @ np.diag(ds[k + 1]) @ mats_U[k]
            right = [None] * K
            right[0] = np.eye(N, dtype=np.float64)
            for k in range(1, K):
                right[k] = mats_U[k - 1] @ np.diag(ds[k - 1]) @ right[k - 1]
            # Exact Jacobian columns: dM / d(d_k[i]) = left[k][:, i:i+1] @ right[k][i:i+1, :]
            J = np.empty((N * N, K * N), dtype=np.float64)
            col = 0
            for k in range(K):
                Lk = left[k]
                Rk = right[k]
                for i in range(N):
                    J[:, col] = np.outer(Lk[:, i], Rk[i, :]).ravel()
                    col += 1
            sv = np.linalg.svd(J, compute_uv=False)
            tol = 1e-9 * sv[0]
            rk = int(np.sum(sv > tol))
            ranks.append(rk)
            if rk == N * N:
                conds.append(float(sv[0] / sv[N * N - 1]))
            else:
                conds.append(float("inf"))
            smin_ratios.append(float(sv[min(len(sv) - 1, N * N - 1)] / sv[0]))
        med_cond = float(np.median(conds))
        out[f"K{K}"] = {
            "expected_dof": min(N * N, K * (N - 1) + 1),
            "rank_median": int(np.median(ranks)),
            "cond_median": round(med_cond, 2) if math.isfinite(med_cond) else None,
            "s_N2_over_s1": float(f"{np.median(smin_ratios):.3e}"),
        }
    return out


def run_exp3b_triple_separation() -> dict[str, Any]:
    print("\n=== [Exp 3B] Triple Separation of Mutually Unbiased Unitary Generators (N=16, 64, 256 + Prime N=17) ===", flush=True)
    cauchy_cfgs = {16: (2, 7), 64: (3, 11), 256: (4, 19)}
    results: dict[str, Any] = {"by_size": {}, "jacobian_N16": {}, "prime_N17_counterexample": {}}

    for N in (16, 64, 256):
        cm, cp = cauchy_cfgs[N]
        k_i = np.arange(N, dtype=np.float64)[:, None]
        j_i = np.arange(N, dtype=np.float64)[None, :]
        dft_c = np.exp(-2j * np.pi * k_i * j_i / float(N)) / math.sqrt(float(N))
        fams: dict[str, np.ndarray] = {
            "Cauchy_W2m": _build_cauchy_w2m(cm, cp),
            "Walsh_H": _build_walsh(N),
            "DFT_complex": dft_c,
            "Hartley_Circ": _build_hartley(N),
            "DCT2": _build_dct2(N),
            "Haar_PRNG": _build_haar(N),
            "LocalCayley": _build_local_cayley(N),
            "BlockDiag": _build_block_diag(N),
        }
        size_res: dict[str, Any] = {}
        print(f"\n  --- N = {N} ---", flush=True)
        for name, U in fams.items():
            ortho_err = float(np.max(np.abs(U @ U.conj().T - np.eye(N))))
            mu = float(np.max(np.abs(U)))
            mpo = mpo_bipartite_invariants(U)
            entry = {
                "ortho_err": float(f"{ortho_err:.2e}"),
                "mu": round(mu, 6),
                "sqrtN_mu": round(math.sqrt(N) * mu, 4),
                "tensor_2unitarity": mpo,
            }
            size_res[name] = entry
            print(
                f"    {name:14s} | sqrtN*mu={entry['sqrtN_mu']:6.3f} | S_Re={mpo['s_re_bits']:5.3f}/{mpo['max_entropy_bits']:.1f}b (err={mpo['realign_unitarity_err']:.1e}) "
                f"| S_PT={mpo['s_pt_bits']:5.3f}/{mpo['max_entropy_bits']:.1f}b (err={mpo['pt_unitarity_err']:.1e}) | 2U={mpo['is_exact_2unitary']}",
                flush=True,
            )
            if N == 16 and not np.iscomplexobj(U):
                jac = alternating_jacobian_invariants(U, ks=(2, 4, 8, 16, 17, 18), n_trials=3)
                results["jacobian_N16"][name] = jac
        results["by_size"][f"N{N}"] = size_res

    print("\n  --- N = 16 Alternating-Commutant Jacobian Rank & Condition Number (K = 16, 17=N+1, 18=N+2) ---", flush=True)
    for name, jac in results["jacobian_N16"].items():
        print(
            f"    {name:14s} | K16 rk={jac['K16']['rank_median']:3d}/241 | "
            f"K17(N+1) rk={jac['K17']['rank_median']:3d}/256 cond={jac['K17']['cond_median']} | "
            f"K18(N+2) rk={jac['K18']['rank_median']:3d}/256 cond={jac['K18']['cond_median']}",
            flush=True,
        )

    # Adversarial P2-4 Counterexample: Prime N = 17!
    print("\n  --- P2-4 Adversarial Counterexample: Prime N = 17 ---", flush=True)
    H17 = _build_hartley(17)
    W64 = _build_cauchy_w2m(3, 11)
    C17_slice = W64[:17, :17] * math.sqrt(64.0 / 17.0)  # naive 17x17 slice of W_{2,3}
    W16 = _build_cauchy_w2m(2, 7)
    C17_pad = np.eye(17, dtype=np.float64)
    C17_pad[:16, :16] = W16  # block-padded W_{2,2} (+) [1] -> REDUCIBLE!
    for cname, M in [("Hartley_17_exact", H17), ("Cauchy_17_naive_slice", C17_slice), ("Cauchy_17_pad1_reducible", C17_pad)]:
        o_err = float(np.linalg.norm(M @ M.T - np.eye(17), ord="fro"))
        jac17 = alternating_jacobian_invariants(M, ks=(18, 19), n_trials=2)
        results["prime_N17_counterexample"][cname] = {
            "unitarity_fro_err": round(o_err, 5),
            "sqrtN_mu": round(math.sqrt(17.0) * float(np.max(np.abs(M))), 4),
            "K18_rank": jac17["K18"]["rank_median"],
            "K18_cond": jac17["K18"]["cond_median"],
            "K19_rank": jac17["K19"]["rank_median"],
            "K19_cond": jac17["K19"]["cond_median"],
        }
        print(f"    {cname:26s} | unitarity_err={o_err:7.4f} | K18 rk={jac17['K18']['rank_median']}/289 cond={jac17['K18']['cond_median']} | K19 rk={jac17['K19']['rank_median']}/289", flush=True)
    return results


# =============================================================================
# 3C. PDE SPECTRAL HIGH-FREQ ALIASING INVARIANT LAW (E_high vs OOD r256 / hf)
# =============================================================================

def run_exp3c_pde_aliasing_law(dev: torch.device) -> dict[str, Any]:
    print("\n=== [Exp 3C] PDE Spectral Tail Decay / High-Freq Aliasing Law (32 -> 64 -> 128 -> 256 + hf) ===", flush=True)
    pde = PDEOperatorBenchmarkP2("burgers_1d", train_res=32, eval_resolutions=(32, 64, 128, 256), n_train=2048, n_val=128, n_test=256, device=dev)

    # Compare models spanning the spectrum of high-frequency transfer smoothness:
    # (1) Discrete Conv1D (k=3, k=5, k=7: periodic discrete kernel has O(1) high-freq Nyquist aliasing when mesh refines!)
    # (2) Truncated-mode FNO (hard spectral cutoff m=4, m=8: zero response above cutoff -> fails hf!)
    # (3) Continuous Rational-Pole Spectral Semigroup (p=2, p=4 poles: smooth analytic decay 1/(1 + c*k^2/4)!)
    class _Conv1DOp(nn.Module):
        def __init__(self, ch: int, k: int):
            super().__init__()
            self.k = k
            self.c1 = nn.Conv1d(1, ch, k, padding=0)
            self.c2 = nn.Conv1d(ch, ch, k, padding=0)
            self.c3 = nn.Conv1d(ch, 1, k, padding=0)
        def forward(self, x):
            p = self.k // 2
            h = F.gelu(self.c1(F.pad(x, (p, p), mode="circular")))
            h = F.gelu(self.c2(F.pad(h, (p, p), mode="circular")))
            return x + self.c3(F.pad(h, (p, p), mode="circular"))

    class _FNO1DOp(nn.Module):
        def __init__(self, w: int, modes: int):
            super().__init__()
            self.modes = modes
            self.w_in = nn.Conv1d(1, w, 1)
            self.w1 = nn.Conv1d(w, w, 1)
            self.w2 = nn.Conv1d(w, w, 1)
            self.w_out = nn.Conv1d(w, 1, 1)
            self.s1 = nn.Parameter(torch.randn(w, w, modes, 2) * 0.05)
            self.s2 = nn.Parameter(torch.randn(w, w, modes, 2) * 0.05)
        def _spec(self, h, sp):
            xh = torch.fft.rfft(h, dim=-1)
            m = min(self.modes, xh.shape[-1])
            out = torch.zeros_like(xh)
            wc = torch.complex(sp[..., 0], sp[..., 1])[:, :, :m]
            out[:, :, :m] = torch.einsum("bim,oim->bom", xh[:, :, :m], wc)
            return torch.fft.irfft(out, n=h.shape[-1], dim=-1)
        def forward(self, x):
            h = self.w_in(x)
            h = F.gelu(self._spec(h, self.s1) + self.w1(h))
            h = F.gelu(self._spec(h, self.s2) + self.w2(h))
            return x + self.w_out(h)

    # Probe spectral aliasing discrepancy E_alias:
    # Relative L2 difference between applying model on N=32 vs downsampling model(upsample(x, 256)) -> 32!
    # A discretization-invariant continuous operator has E_alias -> 0, whereas discrete Conv1D has huge E_alias!
    @torch.no_grad()
    def compute_discretization_aliasing_invariant(model: nn.Module) -> float:
        model.eval()
        # Use smooth N=32 inputs upsampled spectrally (zero-padded rFFT) to N=256
        x32 = pde.val_x[:64]  # [64, 1, 32]
        xh = torch.fft.rfft(x32, dim=-1)
        xh_256 = F.pad(xh, (0, 129 - xh.shape[-1])) * (256.0 / 32.0)
        x256 = torch.fft.irfft(xh_256, n=256, dim=-1)
        y32 = model(x32)
        y256 = model(x256)
        # Project y256 back to N=32 modes
        yh256 = torch.fft.rfft(y256, dim=-1)[:, :, :17] * (32.0 / 256.0)
        y256_down = torch.fft.irfft(yh256, n=32, dim=-1)
        return float(((y32 - y256_down).pow(2).sum().sqrt() / (y32.pow(2).sum().sqrt() + 1e-12)).item())

    configs = [
        ("Conv1D_k3", lambda: _Conv1DOp(12, 3)),
        ("Conv1D_k5", lambda: _Conv1DOp(12, 5)),
        ("Conv1D_k7", lambda: _Conv1DOp(12, 7)),
        ("FNO1D_m4", lambda: _FNO1DOp(8, 4)),
        ("FNO1D_m8", lambda: _FNO1DOp(8, 8)),
        ("SpecPole_p2", lambda: DEC_GSF._N(4, [1, 2, 1, 8, 8, 1])),
        ("SpecPole_p4", lambda: DEC_GSF._N(4, [1, 4, 1, 8, 8, 1])),
    ]
    rows: list[dict[str, Any]] = []
    for name, ctor in configs:
        torch.manual_seed(66000)
        m = ctor().to(dev)
        if name.startswith("SpecPole"):
            with torch.no_grad():
                for p in m.parameters():
                    nn.init.normal_(p, 0.0, 0.15)
        opt = torch.optim.AdamW(m.parameters(), lr=1.5e-2, weight_decay=1e-4)
        sch = torch.optim.lr_scheduler.CosineAnnealingLR(opt, T_max=1000, eta_min=5e-4)
        m.train()
        n_tr = pde.train_x.shape[0]
        for _ in range(1000):
            idx = torch.randint(0, n_tr, (256,), device=dev)
            opt.zero_grad(set_to_none=True)
            loss = F.mse_loss(m(pde.train_x[idx]), pde.train_y[idx])
            loss.backward()
            torch.nn.utils.clip_grad_norm_(m.parameters(), 1.0)
            opt.step()
            sch.step()
        sync_device(dev)
        ev = pde.evaluate(m)
        e_alias = compute_discretization_aliasing_invariant(m)
        rows.append({"model": name, "e_alias_32_256": round(e_alias, 5), "metrics": ev})
        print(
            f"  {name:14s} | E_alias(32->256)={e_alias:.5f} | r32={ev['id_rel_l2']:.4f} "
            f"r128={ev['ood_res128_rel_l2']:.4f} r256={ev['ood_res256_rel_l2']:.4f} hf={ev['ood_highfreq_rel_l2']:.4f}",
            flush=True,
        )

    ea = np.array([r["e_alias_32_256"] for r in rows])
    r256 = np.array([r["metrics"]["ood_res256_rel_l2"] for r in rows])
    rp, pp = stats.pearsonr(ea, r256)
    rs, ps = stats.spearmanr(ea, r256)
    corr = {
        "e_alias_vs_ood_res256": {
            "pearson_r": round(float(rp), 4),
            "r2": round(float(rp * rp), 4),
            "pearson_p": round(float(pp), 6),
            "spearman_rho": round(float(rs), 4),
            "spearman_p": round(float(ps), 6),
        }
    }
    print(f"  CORRELATION E_alias vs ood_res256: Pearson r={corr['e_alias_vs_ood_res256']['pearson_r']} (R^2={corr['e_alias_vs_ood_res256']['r2']}, p={corr['e_alias_vs_ood_res256']['pearson_p']}), Spearman rho={corr['e_alias_vs_ood_res256']['spearman_rho']}", flush=True)
    return {"rows": rows, "correlations": corr}


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")
    exp3a = run_exp3a_trained_rope_counterfactual(dev, seeds=(0, 1, 2, 3, 4), steps=2400)
    exp3b = run_exp3b_triple_separation()
    exp3c = run_exp3c_pde_aliasing_law(dev)
    out = {
        "suite": "phase2_stream2_hspec3_invariants",
        "device": str(dev),
        "wall_sec": round(time.perf_counter() - t0, 2),
        "exp3a_trained_rope_nyquist": exp3a,
        "exp3b_triple_separation": exp3b,
        "exp3c_pde_aliasing_law": exp3c,
    }
    out_p = STREAM_DIR / "h_spec3_results.json"
    out_p.write_text(json.dumps(out, indent=2) + "\n")
    print(f"\n=== ALL H-Spec-3 INVARIANT EXPERIMENTS COMPLETED -> {out_p} ({out['wall_sec']}s) ===", flush=True)


if __name__ == "__main__":
    main()
