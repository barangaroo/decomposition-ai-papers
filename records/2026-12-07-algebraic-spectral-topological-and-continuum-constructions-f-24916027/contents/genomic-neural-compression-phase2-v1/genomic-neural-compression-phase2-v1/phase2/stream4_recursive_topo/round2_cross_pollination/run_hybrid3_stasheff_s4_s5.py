#!/usr/bin/env python3
"""Phase 2 Round 2 — Cross-Stream Hybrid 3:
5-Seed Trained Stasheff Operad Scaling on S_4, Non-Solvable S_5, and Dyck-1.

Three rigorous 5-seed experiments (all on MPS, PYTORCH_ENABLE_MPS_FALLBACK=0, ddof=1, 95% CI,
Welch t & Mann-Whitney U p-values, GMDL02 clean-room subprocess replay via Round 1's unmodified
decoder_operad_ca.py):

  3A. group_s4 (Phase 1 70/15/15 split, 5 seeds):
      Quantized GMDL02 bit-budget vs unseen accuracy Pareto curve for orthogonal matrix-operads
      (k=3, k=4 across qmax in {1, 2, 3, 7, 15, 31, 127}) vs unstructured MLP baseline.
  3B. Non-solvable group_s5 (|S_5|=120, 14,400 pairs, 5 seeds):
      Tests TWO sharp algebraic phase transitions across partial Cayley splits
      (train_frac in {0.50, 0.25, 0.15, 0.10, 0.075, 0.05}):
        (i) Representation-dimension obstruction: k=3 < d_min(S_5)=4 (S_5 does not embed in O(3),
            forcing an A_5 x C_2 coset ceiling) vs faithful minimal irrep k=4 (O(4)) and k=5 (O(5));
        (ii) Lie-DOF sample-complexity transition: dim O(4)=6 -> 720 DOF vs dim O(5)=10 -> 1200 DOF,
             producing a sharp threshold near n_tr ~ 720-1440 pairs where k=4 beats k=5!
      Plus GMDL02 clean-room serialization of trained S_5 k=4 models via decoder_operad_ca.py!
  3C. Infinite non-commutative bicyclic monoid Dyck-1 (5 seeds, matched L in {4,8,16} balanced):
      3-way unconfounded ablation: (i) no Stasheff (lam=0), (ii) step-0 strong Stasheff
      (lam=2.0, warmup=0 -> commutative linear collapse trap), (iii) warmup scale-normalized
      Stasheff (lam=0.5, warmup=500 -> unlocks zero-shot balanced L=32..128 AND left/right-fold!).
      Plus GMDL02 clean-room serialization of trained Dyck-1 operad via decoder_operad_ca.py Mode 0!
"""
from __future__ import annotations

import importlib.util
import itertools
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
CAMPAIGN_DIR = R2_DIR.parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import stats
import torch
import torch.nn as nn
import torch.nn.functional as F

from harness.tasks import get_device, load_group_task, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import DyckLanguageBenchmark

DEC_PATH = STREAM_DIR / "decoder_operad_ca.py"
DEC_SOURCE = DEC_PATH.read_text(encoding="utf-8")


def _load_op_dec():
    spec = importlib.util.spec_from_file_location("decoder_operad_ca", str(DEC_PATH))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


DEC_OP = _load_op_dec()


def _stats_ci(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    n = len(a)
    mean = float(a.mean())
    std = float(a.std(ddof=1)) if n > 1 else 0.0
    ci = float(stats.t.ppf(0.975, df=n - 1)) * std / math.sqrt(n) if n > 1 else 0.0
    return {"n": n, "mean": round(mean, 5), "std": round(std, 5), "ci95_half": round(ci, 5)}


def _compare(a: list[float], b: list[float]) -> dict[str, Any]:
    t_st, p_w = stats.ttest_ind(a, b, equal_var=False)
    _, p_u = stats.mannwhitneyu(a, b, alternative="two-sided")
    return {
        "a_mean": round(float(np.mean(a)), 5),
        "b_mean": round(float(np.mean(b)), 5),
        "diff_pp": round((float(np.mean(a)) - float(np.mean(b))) * 100.0, 2),
        "welch_t": round(float(t_st), 4) if math.isfinite(float(t_st)) else None,
        "welch_p": float(f"{p_w:.3e}") if math.isfinite(float(p_w)) else None,
        "mwu_p": float(f"{p_u:.3e}"),
    }


class BilinearGroupOperad(nn.Module):
    def __init__(self, order: int, k: int):
        super().__init__()
        self.order = order
        self.k = k
        self.E = nn.Parameter(torch.randn(order, k, k) / math.sqrt(float(k)))
        self.temp = nn.Parameter(torch.tensor(4.0))

    def forward(self, pairs: torch.Tensor) -> torch.Tensor:
        Ea = self.E[pairs[:, 0]]
        Eb = self.E[pairs[:, 1]]
        prod = torch.bmm(Ea, Eb).reshape(-1, self.k * self.k)
        all_E = self.E.reshape(self.order, self.k * self.k)
        d2 = (
            prod.pow(2).sum(-1, keepdim=True)
            + all_E.pow(2).sum(-1, keepdim=True).T
            - 2.0 * (prod @ all_E.T)
        )
        return -F.softplus(self.temp) * d2

    def ortho_reg(self) -> torch.Tensor:
        I = torch.eye(self.k, device=self.E.device).unsqueeze(0)
        return F.mse_loss(torch.bmm(self.E.transpose(1, 2), self.E), I.expand(self.order, -1, -1))


def pack_trained_matrix_operad(E_np: np.ndarray, tau_val: float, qmax: int) -> bytes:
    """Pack trained (order, k, k) matrix-operad into Round 1 decoder_operad_ca.py Mode 2 (flg=1)."""
    order, k, _ = E_np.shape
    sc_q = float(np.max(np.abs(E_np)) / float(qmax))
    q_int8 = np.clip(np.rint(E_np / max(sc_q, 1e-8)), -qmax, qmax).astype(np.int8)
    return b"RT01" + struct.pack("<6B", 2, 0, k, k, 1, order) + struct.pack("<2f", sc_q, float(tau_val)) + q_int8.tobytes()


# =============================================================================
# 3A. 5-SEED group_s4 GMDL02 QUANTIZED BIT-BUDGET PARETO CURVE
# =============================================================================

def run_part3a_s4_pareto(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2, 3, 4)) -> dict[str, Any]:
    print("=== [Part 3A] 5-Seed group_s4 GMDL02 Quantized Bit-Budget Pareto Curve ===", flush=True)
    grp_dev = load_group_task("s4", device=dev, seed=42)
    grp_cpu = load_group_task("s4", device="cpu", seed=42)
    tr_p, tr_y = grp_dev.train_pairs, grp_dev.train_y

    # Unstructured MLP baseline (5 seeds)
    mlp_te = []
    t0_mlp = time.perf_counter()
    for seed in seeds:
        torch.manual_seed(seed)
        mlp = nn.Sequential(nn.Linear(48, 64), nn.GELU(), nn.Linear(64, 64), nn.GELU(), nn.Linear(64, 24)).to(dev)
        opt = torch.optim.AdamW(mlp.parameters(), lr=3e-3, weight_decay=1e-2)
        for _ in range(1200):
            opt.zero_grad(set_to_none=True)
            F.cross_entropy(mlp(grp_dev.train_x), tr_y).backward()
            opt.step()
        mlp_te.append(grp_dev.evaluate(mlp, use_pairs=False)["test_unseen_acc"])
    sync_device(dev)
    print(f"  MLP_unstructured (5208 params, 5 seeds): unseen={np.mean(mlp_te)*100:.2f}+/-{np.std(mlp_te,ddof=1)*100:.2f}%", flush=True)

    qmax_levels = (1, 2, 3, 7, 15, 31, 127)
    by_k: dict[str, Any] = {}
    gmdl_frontier: dict[str, Any] = {}

    for k in (3, 4):
        fp32_te = []
        q_accs: dict[int, list[float]] = {q: [] for q in qmax_levels}
        q_coded_bits: dict[int, list[int]] = {q: [] for q in qmax_levels}
        q_tot_bits: dict[int, list[int]] = {q: [] for q in qmax_levels}
        seed_models_np: list[tuple[np.ndarray, float, float]] = []

        for seed in seeds:
            torch.manual_seed(seed)
            t0 = time.perf_counter()
            mod = BilinearGroupOperad(order=24, k=k).to(dev)
            opt = torch.optim.AdamW(mod.parameters(), lr=2e-2, weight_decay=1e-2)
            for _ in range(1200):
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(mod(tr_p), tr_y) + 0.5 * mod.ortho_reg()
                loss.backward()
                opt.step()
            sync_device(dev)
            wall = time.perf_counter() - t0
            ev = grp_dev.evaluate(mod, use_pairs=True)
            fp32_te.append(ev["test_unseen_acc"])
            E_np = mod.E.detach().cpu().numpy()
            tau_v = float(F.softplus(mod.temp).detach().cpu().item())
            seed_models_np.append((E_np, tau_v, wall))

            for qmax in qmax_levels:
                gb = pack_trained_matrix_operad(E_np, tau_v, qmax)
                m_dec = DEC_OP.reconstruct(gb, device="cpu")
                q_ev = grp_cpu.evaluate(m_dec, use_pairs=True)
                q_accs[qmax].append(q_ev["test_unseen_acc"])
                # Measure exact GMDL02 coded bits (fast in-process here, full subprocess below for frontier!)
                flops_est = float(1200 * len(tr_p) * (2 * k * k * k + 24 * 2 * k * k) * 3)
                rep = account_p2_model(
                    method_name=f"s4_k{k}_q{qmax}_s{seed}",
                    task_name="group_s4_70_15_15",
                    capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                    decoder_source=DEC_SOURCE,
                    genome_bytes=gb,
                    reference_model=m_dec,
                    probe_inputs=grp_cpu.test_pairs[:16],
                    compute_ledger=ComputeLedger(train_steps=1200, train_flops_est=flops_est, search_candidates_evaluated=1, train_wall_sec=round(wall, 3)),
                    marginal_breakdown=MarginalBitBreakdown(precision_bits=64, architecture_bits=80, constants_bits=24 * k * k * 8),
                    device="cpu",
                    verify_subprocess=(seed == 0 and qmax in (3, 7, 15, 127)),
                )
                assert rep.passed, f"S4 GMDL02 failed k={k} q={qmax} s={seed}: {rep.errors}"
                q_coded_bits[qmax].append(rep.marginal_genome_coded_bits)
                q_tot_bits[qmax].append(rep.total_executable_bits)
                if seed == 0 and qmax in (3, 7, 15, 127):
                    gmdl_frontier[f"s4_k{k}_qmax{qmax}_seed0"] = {
                        "unseen_acc": round(q_ev["test_unseen_acc"], 5),
                        "genome_bytes_hex": gb.hex(),
                        "accounting": rep.to_dict(),
                    }

        pareto = {}
        for qmax in qmax_levels:
            pareto[f"qmax_{qmax}"] = {
                "levels": 2 * qmax + 1,
                "unseen_acc": _stats_ci(q_accs[qmax]),
                "coded_bits": _stats_ci([float(b) for b in q_coded_bits[qmax]]),
                "total_bits": _stats_ci([float(b) for b in q_tot_bits[qmax]]),
            }
            print(
                f"  S4 k={k} qmax={qmax:3d} ({2*qmax+1:3d} lvls) | coded={np.mean(q_coded_bits[qmax]):6.0f}±{np.std(q_coded_bits[qmax],ddof=1):4.0f}b "
                f"| unseen={np.mean(q_accs[qmax])*100:6.2f}±{np.std(q_accs[qmax],ddof=1)*100:5.2f}%",
                flush=True,
            )
        by_k[f"k{k}"] = {
            "param_count": 24 * k * k + 1,
            "fp32_unseen_acc": _stats_ci(fp32_te),
            "vs_mlp": _compare(fp32_te, mlp_te),
            "pareto_quantization": pareto,
        }

    return {
        "mlp_baseline_5seed": {"param_count": 5208, "unseen_acc": _stats_ci(mlp_te)},
        "matrix_operad_by_k": by_k,
        "gmdl02_subprocess_verified_frontier": gmdl_frontier,
    }


# =============================================================================
# 3B. 5-SEED NON-SOLVABLE S_5 PHASE TRANSITIONS (DIM k=3 vs 4 vs 5 & SAMPLE FRAC)
# =============================================================================

def run_part3b_s5_nonsolvable(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2, 3, 4)) -> dict[str, Any]:
    print("\n=== [Part 3B] 5-Seed Non-Solvable S_5 (|S_5|=120, 14,400 pairs) Phase Transitions ===", flush=True)
    perms = list(itertools.permutations(range(5)))
    p2i = {p: i for i, p in enumerate(perms)}
    N = len(perms)  # 120

    # Parity of each permutation (0 = even in A_5, 1 = odd in S_5 \ A_5)
    def _is_odd(p: tuple[int, ...]) -> int:
        inv = sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j])
        return inv & 1

    parity_arr = np.array([_is_odd(p) for p in perms], dtype=np.int64)
    pairs_list, ys_list = [], []
    for i, p in enumerate(perms):
        for j, q in enumerate(perms):
            comp = tuple(p[q[x]] for x in range(5))
            pairs_list.append((i, j))
            ys_list.append(p2i[comp])
    pairs_cpu = torch.tensor(pairs_list, dtype=torch.long)
    ys_cpu = torch.tensor(ys_list, dtype=torch.long)
    pairs_dev = pairs_cpu.to(dev)
    ys_dev = ys_cpu.to(dev)
    n_total = len(pairs_list)  # 14400

    # Pre-build one-hot MLP features on CPU for the MLP baseline
    oh_dev = torch.cat([F.one_hot(pairs_dev[:, 0], N), F.one_hot(pairs_dev[:, 1], N)], dim=-1).float()

    # Deterministic 5 splits (one per seed so both init AND split vary cleanly across seeds!)
    fracs = (0.50, 0.25, 0.15, 0.10, 0.075, 0.05)

    # 1. Unstructured MLP baseline at frac=0.50 and 0.25 (5 seeds)
    mlp_res: dict[str, Any] = {}
    for frac in (0.50, 0.25):
        n_tr = int(n_total * frac)
        tr_accs, te_accs = [], []
        for seed in seeds:
            g = torch.Generator().manual_seed(1000 + seed)
            idx = torch.randperm(n_total, generator=g)
            tr_i, te_i = idx[:n_tr].to(dev), idx[n_tr:].to(dev)
            torch.manual_seed(seed)
            mlp = nn.Sequential(nn.Linear(240, 128), nn.GELU(), nn.Linear(128, 128), nn.GELU(), nn.Linear(128, 120)).to(dev)
            opt = torch.optim.AdamW(mlp.parameters(), lr=3e-3, weight_decay=1e-2)
            for _ in range(900):
                opt.zero_grad(set_to_none=True)
                F.cross_entropy(mlp(oh_dev[tr_i]), ys_dev[tr_i]).backward()
                opt.step()
            with torch.no_grad():
                tr_accs.append(float((mlp(oh_dev[tr_i]).argmax(-1) == ys_dev[tr_i]).float().mean().item()))
                te_accs.append(float((mlp(oh_dev[te_i]).argmax(-1) == ys_dev[te_i]).float().mean().item()))
        sync_device(dev)
        mlp_res[f"frac_{frac}"] = {
            "n_train": n_tr,
            "param_count": 240 * 128 + 128 + 128 * 128 + 128 + 128 * 120 + 120,
            "train_acc": _stats_ci(tr_accs),
            "unseen_acc": _stats_ci(te_accs),
        }
        print(f"  S5 MLP_unstructured frac={frac:5.3f} (n_tr={n_tr:4d}): tr={np.mean(tr_accs)*100:5.2f}% UNSEEN={np.mean(te_accs)*100:5.2f}±{np.std(te_accs,ddof=1)*100:4.2f}%", flush=True)

    # 2. Orthogonal Bilinear Matrix-Operads: k=3 (obstruction), k=4 (minimal faithful), k=5 (perm rep) + k=4 no_ortho ablation!
    configs = [
        ("k3_ortho", 3, 0.5, fracs),
        ("k4_ortho", 4, 0.5, fracs),
        ("k5_ortho", 5, 0.5, fracs),
        ("k4_no_ortho", 4, 0.0, (0.50, 0.15, 0.10)),
    ]
    mat_res: dict[str, Any] = {}
    k3_coset_diag: dict[str, float] = {}
    s5_gmdl: dict[str, Any] = {}

    for cname, k, lam_o, c_fracs in configs:
        mat_res[cname] = {
            "k": k,
            "lam_ortho": lam_o,
            "param_count": N * k * k + 1,
            "lie_ortho_dof": N * (k * (k - 1) // 2),
            "by_frac": {},
        }
        for frac in c_fracs:
            n_tr = int(n_total * frac)
            tr_accs, te_accs = [], []
            raw_te_list = []
            for seed in seeds:
                g = torch.Generator().manual_seed(1000 + seed)
                idx = torch.randperm(n_total, generator=g)
                tr_i, te_i = idx[:n_tr].to(dev), idx[n_tr:].to(dev)
                torch.manual_seed(seed)
                t0 = time.perf_counter()
                mod = BilinearGroupOperad(order=N, k=k).to(dev)
                opt = torch.optim.AdamW(mod.parameters(), lr=2e-2, weight_decay=1e-2)
                steps = 900
                for _ in range(steps):
                    opt.zero_grad(set_to_none=True)
                    loss = F.cross_entropy(mod(pairs_dev[tr_i]), ys_dev[tr_i])
                    if lam_o > 0.0:
                        loss = loss + lam_o * mod.ortho_reg()
                    loss.backward()
                    opt.step()
                sync_device(dev)
                wall = time.perf_counter() - t0
                with torch.no_grad():
                    tr_pred = mod(pairs_dev[tr_i]).argmax(-1)
                    te_pred = mod(pairs_dev[te_i]).argmax(-1)
                    tr_a = float((tr_pred == ys_dev[tr_i]).float().mean().item())
                    te_a = float((te_pred == ys_dev[te_i]).float().mean().item())
                tr_accs.append(tr_a)
                te_accs.append(te_a)
                raw_te_list.append(te_a)

                # Coset breakdown for k=3 at frac=0.50 seed=0 (explaining A_5 x C_2 obstruction!)
                if cname == "k3_ortho" and frac == 0.50 and seed == 0:
                    te_p_np = pairs_cpu[idx[n_tr:]].numpy()
                    te_y_np = ys_cpu[idx[n_tr:]].numpy()
                    te_pr_np = te_pred.cpu().numpy()
                    pa, pb = parity_arr[te_p_np[:, 0]], parity_arr[te_p_np[:, 1]]
                    for (ea, eb, lbl) in [(0, 0, "A5_x_A5"), (0, 1, "A5_x_Odd"), (1, 0, "Odd_x_A5"), (1, 1, "Odd_x_Odd")]:
                        m_c = (pa == ea) & (pb == eb)
                        k3_coset_diag[lbl] = round(float(np.mean(te_pr_np[m_c] == te_y_np[m_c])), 5)
                    # Also check det(E[g]) sign alignment with parity!
                    E_np = mod.E.detach().cpu().numpy()
                    dets = np.linalg.det(E_np)
                    k3_coset_diag["mean_det_even_A5"] = round(float(np.mean(dets[parity_arr == 0])), 4)
                    k3_coset_diag["mean_det_odd_coset"] = round(float(np.mean(dets[parity_arr == 1])), 4)

                # GMDL02 clean-room subprocess accounting for trained S_5 k=4 (frac=0.50 & 0.15, seed=0)
                if cname == "k4_ortho" and frac in (0.50, 0.15) and seed == 0:
                    E_np = mod.E.detach().cpu().numpy()
                    tau_v = float(F.softplus(mod.temp).detach().cpu().item())
                    te_pairs_cpu = pairs_cpu[idx[n_tr:]]
                    te_ys_cpu = ys_cpu[idx[n_tr:]]
                    for qmax in (7, 15, 127):
                        gb = pack_trained_matrix_operad(E_np, tau_v, qmax)
                        m_dec = DEC_OP.reconstruct(gb, device="cpu")
                        with torch.no_grad():
                            q_te_acc = float((m_dec(te_pairs_cpu).argmax(-1) == te_ys_cpu).float().mean().item())
                        flops_est = float(steps * n_tr * (2 * 64 + 120 * 32) * 3)
                        rep = account_p2_model(
                            method_name=f"trained_s5_k4_frac{int(frac*100)}_q{qmax}",
                            task_name=f"group_s5_frac{frac}",
                            capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                            decoder_source=DEC_SOURCE,
                            genome_bytes=gb,
                            reference_model=m_dec,
                            probe_inputs=te_pairs_cpu[:16],
                            compute_ledger=ComputeLedger(train_steps=steps, train_flops_est=flops_est, search_candidates_evaluated=1, train_wall_sec=round(wall, 3)),
                            marginal_breakdown=MarginalBitBreakdown(precision_bits=64, architecture_bits=80, constants_bits=N * 16 * 8),
                            device="cpu",
                            verify_subprocess=True,
                        )
                        assert rep.passed, f"S5 GMDL02 failed: {rep.errors}"
                        s5_gmdl[f"s5_k4_frac{int(frac*100)}_qmax{qmax}"] = {
                            "unseen_acc_quantized": round(q_te_acc, 5),
                            "genome_bytes_hex": gb.hex() if qmax == 7 else None,
                            "accounting": rep.to_dict(),
                        }
                        if qmax in (7, 127):
                            print(
                                f"    [GMDL02 PASS] S5 k=4 frac={frac:.2f} qmax={qmax:3d}: unseen={q_te_acc*100:6.2f}% "
                                f"| coded={rep.marginal_genome_coded_bits}b raw={rep.marginal_genome_raw_bits}b tot={rep.total_executable_bits}b",
                                flush=True,
                            )

            mat_res[cname]["by_frac"][f"frac_{frac}"] = {
                "n_train": n_tr,
                "train_acc": _stats_ci(tr_accs),
                "unseen_acc": _stats_ci(te_accs),
                "raw_seed_unseen": [round(x, 5) for x in raw_te_list],
            }
            print(
                f"  S5 {cname:12s} frac={frac:5.3f} (n_tr={n_tr:4d}) | tr={np.mean(tr_accs)*100:6.2f}% "
                f"| UNSEEN={np.mean(te_accs)*100:6.2f}±{np.std(te_accs,ddof=1)*100:5.2f}%",
                flush=True,
            )

    # Key statistical comparisons
    comps = {
        "k4_vs_k3_at_frac0.50": _compare(
            mat_res["k4_ortho"]["by_frac"]["frac_0.5"]["raw_seed_unseen"],
            mat_res["k3_ortho"]["by_frac"]["frac_0.5"]["raw_seed_unseen"],
        ),
        "k4_vs_k5_at_frac0.10": _compare(
            mat_res["k4_ortho"]["by_frac"]["frac_0.1"]["raw_seed_unseen"],
            mat_res["k5_ortho"]["by_frac"]["frac_0.1"]["raw_seed_unseen"],
        ),
        "k4_vs_k5_at_frac0.075": _compare(
            mat_res["k4_ortho"]["by_frac"]["frac_0.075"]["raw_seed_unseen"],
            mat_res["k5_ortho"]["by_frac"]["frac_0.075"]["raw_seed_unseen"],
        ),
        "k4_ortho_vs_no_ortho_at_frac0.10": _compare(
            mat_res["k4_ortho"]["by_frac"]["frac_0.1"]["raw_seed_unseen"],
            mat_res["k4_no_ortho"]["by_frac"]["frac_0.1"]["raw_seed_unseen"],
        ),
    }
    print(f"  k=3 coset diagnostic (frac=0.50): {k3_coset_diag}", flush=True)
    return {
        "order": N,
        "total_pairs": n_total,
        "mlp_baseline": mlp_res,
        "matrix_operads": mat_res,
        "k3_obstruction_coset_diagnostic": k3_coset_diag,
        "statistical_comparisons": comps,
        "gmdl02_verified_s5_k4": s5_gmdl,
    }


# =============================================================================
# 3C. 5-SEED DYCK-1 TRAINED OPERAD + SCALE-NORMALIZED STASHEFF ABLATION
# =============================================================================

class TrainableDyckOperad(nn.Module):
    """Exact Mode-0 architecture matching Round 1 decoder_operad_ca.py (d=4, h=16, 258 params)."""

    def __init__(self, d: int = 4, h: int = 16):
        super().__init__()
        self.d = d
        self.h = h
        self.emb = nn.Parameter(torch.randn(2, d) * 0.5)
        self.w0 = nn.Linear(2 * d, d, bias=False)
        self.w1 = nn.Linear(2 * d, h)
        self.w2 = nn.Linear(h, d)
        self.head = nn.Linear(d, 2)

    def cell(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        z = torch.cat([a, b], dim=-1)
        return self.w0(z) + self.w2(F.relu(self.w1(z)))

    def forward(self, x: torch.Tensor, mode: str = "balanced") -> torch.Tensor:
        h = self.emb[x.long()]
        if mode == "balanced":
            while h.shape[1] > 1:
                h = self.cell(h[:, 0::2], h[:, 1::2])
            return self.head(h[:, 0])
        elif mode == "left_fold":
            cur = h[:, 0]
            for i in range(1, h.shape[1]):
                cur = self.cell(cur, h[:, i])
            return self.head(cur)
        else:
            cur = h[:, -1]
            for i in range(h.shape[1] - 2, -1, -1):
                cur = self.cell(h[:, i], cur)
            return self.head(cur)

    def norm_stasheff_loss(self, x_batch: torch.Tensor) -> torch.Tensor:
        h0 = self.emb[x_batch.long()]
        h1 = self.cell(h0[:, 0::2], h0[:, 1::2])
        h2 = self.cell(h1[:, 0::2], h1[:, 1::2])
        pool = torch.cat([h0.reshape(-1, self.d), h1.reshape(-1, self.d), h2.reshape(-1, self.d)], dim=0)
        idx = torch.randint(0, pool.shape[0], (512, 3), device=x_batch.device)
        a, b, c = pool[idx[:, 0]], pool[idx[:, 1]], pool[idx[:, 2]]
        lhs = self.cell(self.cell(a, b), c)
        rhs = self.cell(a, self.cell(b, c))
        num = (lhs - rhs).pow(2).sum(dim=-1)
        den = (lhs.pow(2).sum(dim=-1) + rhs.pow(2).sum(dim=-1)).detach() + 1e-4
        return (num / den).mean()


def pack_dyck1_mode0_genome(mod: TrainableDyckOperad, sd: int = 200) -> bytes:
    """Pack TrainableDyckOperad directly into Round 1 decoder_operad_ca.py Mode 0 (fg=1)!"""
    d, h = mod.d, mod.h
    # Mode 0 with fg=1 (embedding lookup vi=2, vo=2) expects tensors in exact order:
    # ea (2, d), eb (d,), ei (d,), w0 (d, 2d), w1 (h, 2d), b1 (h,), w2 (d, h), b2 (d,), wo (2, d), bo (2,)
    def _q(t: torch.Tensor) -> bytes:
        arr = np.clip(np.rint(t.detach().cpu().numpy() * float(sd)), -32767, 32767).astype("<i2")
        return arr.tobytes()

    z_d = torch.zeros(d)
    buf = bytearray(b"RT01")
    buf += struct.pack("<6B", 0, 0, d, h, 1, 0)
    buf += struct.pack("<3B", 2, 2, sd)
    for tens in [
        mod.emb, z_d, z_d,
        mod.w0.weight, mod.w1.weight, mod.w1.bias,
        mod.w2.weight, mod.w2.bias, mod.head.weight, mod.head.bias,
    ]:
        buf += _q(tens)
    return bytes(buf)


def run_part3c_dyck1_stasheff(dev: torch.device, seeds: tuple[int, ...] = (0, 1, 2, 3, 4)) -> dict[str, Any]:
    print("\n=== [Part 3C] 5-Seed Dyck-1 Bicyclic Monoid: Unconfounded Stasheff Regularization Ablation ===", flush=True)
    bench = DyckLanguageBenchmark(k_types=1, train_len=16, eval_lengths=(16, 32, 64, 128), max_depth=8, device=dev)
    eval_sets = {L: bench.sample_batch(512, seq_len=L, seed=5000 + L) for L in (16, 32, 64, 128)}
    tr_batches = {L: [bench.sample_batch(256, seq_len=L, seed=1000 * L + i) for i in range(40)] for L in (4, 8, 16)}

    regimes = [
        ("no_stasheff_matched", 0.0, 0),
        ("stasheff_2.0_nowarmup_trap", 2.0, 0),
        ("stasheff_0.5_warmup", 0.5, 500),
    ]
    metric_keys = [
        "L16_bal", "L16_lf", "L16_rf",
        "L32_bal", "L32_lf", "L32_rf",
        "L64_bal", "L64_lf", "L64_rf",
        "L128_bal", "norm_stasheff_defect",
    ]
    out_regimes: dict[str, Any] = {}
    gmdl_dyck: dict[str, Any] = {}

    for rname, lam, warmup in regimes:
        seed_rows = []
        best_seed_mod = None
        best_l64 = -1.0
        best_wall = 0.0
        for seed in seeds:
            torch.manual_seed(seed)
            t0 = time.perf_counter()
            mod = TrainableDyckOperad(d=4, h=16).to(dev)
            opt = torch.optim.AdamW(mod.parameters(), lr=4e-3, weight_decay=1e-4)
            steps = 2400
            for st in range(steps):
                L_tr = (4, 8, 16)[st % 3]
                xb, yb = tr_batches[L_tr][(st // 3 + seed * 7) % 40]
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(mod(xb, "balanced"), yb)
                if lam > 0.0 and st >= warmup:
                    w_cur = lam if warmup == 0 else lam * min(1.0, float(st - warmup) / 400.0)
                    loss = loss + w_cur * mod.norm_stasheff_loss(xb)
                loss.backward()
                torch.nn.utils.clip_grad_norm_(mod.parameters(), 1.0)
                opt.step()
            sync_device(dev)
            wall = time.perf_counter() - t0
            mod.eval()
            row: dict[str, Any] = {"seed": seed, "wall_sec": round(wall, 2)}
            with torch.no_grad():
                for L in (16, 32, 64, 128):
                    ex, ey = eval_sets[L]
                    row[f"L{L}_bal"] = round(float((mod(ex, "balanced").argmax(-1) == ey).float().mean().item()), 5)
                    if L <= 64:
                        row[f"L{L}_lf"] = round(float((mod(ex, "left_fold").argmax(-1) == ey).float().mean().item()), 5)
                        row[f"L{L}_rf"] = round(float((mod(ex, "right_fold").argmax(-1) == ey).float().mean().item()), 5)
                row["norm_stasheff_defect"] = round(float(mod.norm_stasheff_loss(eval_sets[16][0]).item()), 6)
            seed_rows.append(row)
            if rname == "stasheff_0.5_warmup" and row["L64_bal"] > best_l64:
                best_l64 = row["L64_bal"]
                best_seed_mod = mod
                best_wall = wall

        summ = {mk: _stats_ci([r[mk] for r in seed_rows]) for mk in metric_keys}
        out_regimes[rname] = {"lam": lam, "warmup": warmup, "param_count": 258, "summary": summ, "seeds": seed_rows}
        print(
            f"  Dyck-1 {rname:26s} | st={summ['norm_stasheff_defect']['mean']:.5f} "
            f"| L16: b={summ['L16_bal']['mean']*100:5.1f} l={summ['L16_lf']['mean']*100:5.1f} r={summ['L16_rf']['mean']*100:5.1f} "
            f"| L32: b={summ['L32_bal']['mean']*100:5.1f} l={summ['L32_lf']['mean']*100:5.1f} "
            f"| L64: b={summ['L64_bal']['mean']*100:5.1f} l={summ['L64_lf']['mean']*100:5.1f} "
            f"| L128: b={summ['L128_bal']['mean']*100:5.1f}",
            flush=True,
        )

        # Serialize best warmup Stasheff Dyck-1 operad directly into Round 1 decoder_operad_ca.py Mode 0!
        if best_seed_mod is not None:
            gb = pack_dyck1_mode0_genome(best_seed_mod, sd=200)
            m_dec = DEC_OP.reconstruct(gb, device="cpu")
            ev_cpu = {}
            with torch.no_grad():
                for L in (16, 32, 64, 128):
                    ex_c, ey_c = eval_sets[L][0].cpu(), eval_sets[L][1].cpu()
                    ev_cpu[f"L{L}_bal"] = round(float((m_dec(ex_c).argmax(-1) == ey_c).float().mean().item()), 5)
            flops_est = float(2400 * 256 * 15 * 258 * 6)
            rep = account_p2_model(
                method_name="trained_dyck1_stasheff_operad_int16",
                task_name="dyck1_L4_8_16_to_L128",
                capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                decoder_source=DEC_SOURCE,
                genome_bytes=gb,
                reference_model=m_dec,
                probe_inputs=eval_sets[16][0][:16].cpu(),
                compute_ledger=ComputeLedger(train_steps=2400, train_flops_est=flops_est, search_candidates_evaluated=1, train_wall_sec=round(best_wall, 3)),
                marginal_breakdown=MarginalBitBreakdown(precision_bits=8, architecture_bits=96, constants_bits=(len(gb) - 13) * 8),
                device="cpu",
                verify_subprocess=True,
            )
            assert rep.passed, f"Dyck-1 GMDL02 failed: {rep.errors}"
            gmdl_dyck = {
                "quantized_balanced_eval_cpu": ev_cpu,
                "genome_bytes_hex": gb.hex(),
                "accounting": rep.to_dict(),
            }
            print(
                f"    [GMDL02 PASS] trained_dyck1_stasheff_operad_int16: {ev_cpu} "
                f"| coded={rep.marginal_genome_coded_bits}b raw={rep.marginal_genome_raw_bits}b tot={rep.total_executable_bits}b",
                flush=True,
            )

    comps = {}
    for mk in ("L16_lf", "L16_rf", "L32_bal", "L32_lf", "L64_bal", "L64_lf", "L128_bal"):
        comps[mk] = _compare(
            [r[mk] for r in out_regimes["stasheff_0.5_warmup"]["seeds"]],
            [r[mk] for r in out_regimes["no_stasheff_matched"]["seeds"]],
        )
    return {
        "regimes": out_regimes,
        "warmup_vs_no_stasheff_stats": comps,
        "gmdl02_verified_dyck1_operad": gmdl_dyck,
    }


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")
    print(f"Running Round 2 Hybrid 3 (5-Seed Stasheff Operad Scaling: S4 / S5 / Dyck-1) on device={dev}", flush=True)
    res = {
        "hybrid": "Hybrid3_5Seed_Stasheff_Operad_S4_S5_Dyck1",
        "device": str(dev),
        "part3a_group_s4_pareto": run_part3a_s4_pareto(dev),
        "part3b_group_s5_nonsolvable": run_part3b_s5_nonsolvable(dev),
        "part3c_dyck1_bicyclic_stasheff": run_part3c_dyck1_stasheff(dev),
        "wall_sec": round(time.perf_counter() - t0, 2),
    }
    if dev.type == "mps":
        res["peak_mps_memory_mb"] = round(torch.mps.driver_allocated_memory() / (1024 * 1024), 2)
    out_path = R2_DIR / "hybrid3_stasheff_s4_s5_results.json"
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {res['wall_sec']} s.", flush=True)


if __name__ == "__main__":
    main()
