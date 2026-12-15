#!/usr/bin/env python3
"""Round 2 Cross-Stream Hybrid 1: H4 RoPE-Commutant + Nyquist-pi RoPE Factorial (5 Seeds, MPS).

Fuses:
  - Phase 1 `H4` RoPE-Commutant Symplectic-Legendre Kronecker Generator (`3,859 B` disk)
  - Stream 1 Proposition 4 & Theorem P2-2 (`kappa = h -> 1` via rank-1 DeepSets `B_6`)
  - Stream 2 Law 1C & 3A (`NyquistPiRoPE`: replacing omega_last -> pi with +0 marginal bits!)

Runs a 5-seed (`seeds = [0, 1, 2, 3, 4]`) matched-step (`1,100` & `2,500` steps) factorial:
  - {Dense_tf64, H4_Q4_ord1, H4_Q4_ord2} x {StdRoPE, NyquistPiRoPE} at 1,100 steps
  - {Dense_tf64, H4_Q4_ord1, H4_Q4_ord2, H4_Q4_ord2_NoB6} x {StdRoPE, NyquistPiRoPE} at 2,500 steps
Evaluates zero-shot on `LongRangeAssociativeRecallBenchmark(V=64, L=16, 32, 64, 128, 256)`
(0 query ambiguity), measures Layer-1 QK energy concentration into omega_7 = pi, computes
ddof=1 std, 95% Student-t CIs, paired/Welch t-tests & Mann-Whitney U p-values, and runs
live `GMDL02` clean-room `account_p2_model(..., verify_subprocess=True)` verification.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

R2_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = R2_DIR.parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import stats
import torch
import torch.nn as nn
import torch.nn.functional as F

from experiments.morpho.mechanisms import WolpertMorphoModel, pack_genome
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import (
    LongRangeAssociativeRecallBenchmark,
    get_device,
    sync_device,
)
from phase2.stream4_recursive_topo.round2_cross_pollination.decoder_h4_nyquist import (
    _N as H4HostNet,
    reconstruct as h4_ny_reconstruct,
)

DECODER_PATH = R2_DIR / "decoder_h4_nyquist.py"
DECODER_SOURCE = DECODER_PATH.read_text(encoding="utf-8")
T_CRIT_DF4 = 2.7764451051977987
TF64_SPEC = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}
TF64_ARGS = (64, 64, 4, 2, 128, 1)


def _warmup_cosine(opt: torch.optim.Optimizer, total: int, wf: float = 0.04):
    ws = max(1, int(round(total * wf)))
    def fn(step: int) -> float:
        if step < ws:
            return float(step + 1) / float(ws)
        p = float(step - ws) / float(max(1, total - ws))
        return 0.02 + 0.98 * 0.5 * (1.0 + math.cos(math.pi * min(1.0, p)))
    return torch.optim.lr_scheduler.LambdaLR(opt, fn)


class H4NyquistTrainer(WolpertMorphoModel):
    """Exact Phase 1 H4 WolpertMorphoModel + 1-bit Nyquist-pi RoPE toggle (+0 marginal bits!)."""

    def __init__(self, Q_blk: int = 4, order: int = 1, use_const: bool = True, nyquist_pi: bool = False):
        super().__init__(TF64_SPEC, Q_blk=Q_blk, order=order, use_wolpert=True, use_sgn=True, use_const=use_const)
        self.nyquist_pi = bool(nyquist_pi)
        if self.nyquist_pi:
            self.mech_flags |= 8
        # Replace template host net with decoder_h4_nyquist._N (exact match!)
        self._template = H4HostNet(2, TF64_ARGS, ny=int(self.nyquist_pi))

    def export_h4_nyquist(self, bw_layer: int = 4, bw_gain: int = 8) -> tuple[nn.Module, bytes, dict[str, int]]:
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=5,
            mech_flags=self.mech_flags,
            meta_u8=[self.Q_blk, self.order],
            groups=[(self.layer_vec, bw_layer), (self.gain_vec, bw_gain)],
        )
        ref = h4_ny_reconstruct(gb, device="cpu")
        return ref, gb, bd


@torch.no_grad()
def evaluate_long_range_ar(
    model: nn.Module,
    eval_batches: dict[int, tuple[torch.Tensor, torch.Tensor, torch.Tensor]],
) -> dict[str, float]:
    model.eval()
    out: dict[str, float] = {}
    for L, (inp, tgt, mask) in eval_batches.items():
        logits = model(inp)
        preds = logits[mask].argmax(dim=-1)
        acc = float((preds == tgt[mask]).float().mean().item())
        out[f"L{L}"] = round(acc, 5)
    return out


@torch.no_grad()
def measure_layer1_qk_pi_energy(model: nn.Module) -> dict[str, float]:
    """Measure fraction of Layer-1 QK bilinear energy concentrated in rotary pair r=h-1 (omega_7)."""
    sd = model.state_dict()
    W_qkv = sd["ls.0.1.weight"].detach().cpu().float()  # (192, 64)
    n_heads = 4
    d_model = 64
    d_h = d_model // n_heads  # 16
    h = d_h // 2  # 8
    Wq, Wk, _ = W_qkv.chunk(3, dim=0)  # each (64, 64)
    Wq = Wq.view(n_heads, d_h, d_model)
    Wk = Wk.view(n_heads, d_h, d_model)

    per_pair_energy = np.zeros(h, dtype=np.float64)
    head_pi_fracs = []
    head_pi_vs_full_fracs = []
    for a in range(n_heads):
        Qa, Ka = Wq[a], Wk[a]  # (16, 64)
        full_e = float((Qa.T @ Ka).pow(2).sum().item()) + 1e-30
        pair_es = []
        for r in range(h):
            Qr = torch.stack([Qa[r], Qa[r + h]], dim=0)  # (2, 64)
            Kr = torch.stack([Ka[r], Ka[r + h]], dim=0)  # (2, 64)
            er = float((Qr.T @ Kr).pow(2).sum().item())
            pair_es.append(er)
            per_pair_energy[r] += er
        tot_p = sum(pair_es) + 1e-30
        head_pi_fracs.append(pair_es[-1] / tot_p)
        head_pi_vs_full_fracs.append(pair_es[-1] / full_e)

    per_pair_frac = (per_pair_energy / (per_pair_energy.sum() + 1e-30)).tolist()
    return {
        "qk_pi_pair_frac_mean": round(float(np.mean(head_pi_fracs)), 5),
        "qk_pi_pair_frac_max_head": round(float(np.max(head_pi_fracs)), 5),
        "qk_pi_vs_full_qk_mean": round(float(np.mean(head_pi_vs_full_fracs)), 5),
        "per_pair_fracs": [round(x, 4) for x in per_pair_frac],
    }


def _stat_summary(vals: list[float]) -> dict[str, float]:
    arr = np.asarray(vals, dtype=np.float64)
    m = float(np.mean(arr))
    s = float(np.std(arr, ddof=1)) if len(arr) > 1 else 0.0
    ci = T_CRIT_DF4 * s / math.sqrt(len(arr)) if len(arr) == 5 else 0.0
    return {"mean": round(m, 5), "std": round(s, 5), "ci95": round(ci, 5)}


def _compare_pair(a: list[float], b: list[float]) -> dict[str, float]:
    aa, bb = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
    diff = float(np.mean(aa) - np.mean(bb))
    if np.allclose(aa, bb):
        return {"diff": round(diff, 5), "welch_p": 1.0, "mwu_p": 1.0, "paired_p": 1.0}
    _, pw = stats.ttest_ind(aa, bb, equal_var=False)
    _, pu = stats.mannwhitneyu(aa, bb, alternative="two-sided")
    _, pp = stats.ttest_rel(aa, bb)
    return {
        "diff": round(diff, 5),
        "welch_p": float(pw) if np.isfinite(pw) else 1.0,
        "mwu_p": float(pu) if np.isfinite(pu) else 1.0,
        "paired_p": float(pp) if np.isfinite(pp) else 1.0,
    }


def main() -> None:
    t_all = time.perf_counter()
    device = get_device("auto")
    print(f"Running Round 2 Hybrid 1 (H4 + Nyquist-pi 5-seed factorial) on device={device}")

    eval_Ls = (16, 32, 64, 128, 256)
    task = LongRangeAssociativeRecallBenchmark(vocab_size=64, train_len=16, eval_lengths=eval_Ls, device=device, seed=42)
    # Pre-build deterministic 512-sample eval batches on device once for fast, identical zero-shot evaluation!
    eval_batches = {
        L: task.sample_batch(512, seq_len=L, seed=77000 + L)
        for L in eval_Ls
    }
    probe_cpu = eval_batches[16][0][:8].detach().cpu()

    # Exact 5-seed factorial configs (1,100-step AND 2,500-step suites + B6 kappa ablation!)
    cfgs = [
        # --- 1,100-step matched suite ---
        ("Dense_tf64_StdRoPE_s1100",       "dense", False, 4, 1, True,  1100, 3.0e-3, False),
        ("Dense_tf64_NyquistPi_s1100",     "dense", True,  4, 1, True,  1100, 3.0e-3, False),
        ("H4_Q4_ord1_StdRoPE_s1100",       "h4",    False, 4, 1, True,  1100, 1.8e-2, True),
        ("H4_Q4_ord1_NyquistPi_s1100",     "h4",    True,  4, 1, True,  1100, 1.8e-2, True),
        ("H4_Q4_ord2_StdRoPE_s1100",       "h4",    False, 4, 2, True,  1100, 1.8e-2, True),
        ("H4_Q4_ord2_NyquistPi_s1100",     "h4",    True,  4, 2, True,  1100, 1.8e-2, True),
        # --- 2,500-step matched suite + B6 kappa=h ablation ---
        ("Dense_tf64_StdRoPE_s2500",       "dense", False, 4, 1, True,  2500, 2.0e-3, False),
        ("Dense_tf64_NyquistPi_s2500",     "dense", True,  4, 1, True,  2500, 2.0e-3, False),
        ("H4_Q4_ord1_StdRoPE_s2500",       "h4",    False, 4, 1, True,  2500, 1.2e-2, True),
        ("H4_Q4_ord1_NyquistPi_s2500",     "h4",    True,  4, 1, True,  2500, 1.2e-2, True),
        ("H4_Q4_ord2_StdRoPE_s2500",       "h4",    False, 4, 2, True,  2500, 1.2e-2, True),
        ("H4_Q4_ord2_NyquistPi_s2500",     "h4",    True,  4, 2, True,  2500, 1.2e-2, True),
        ("H4_Q4_ord2_NoB6_StdRoPE_s2500",  "h4",    False, 4, 2, False, 2500, 1.2e-2, True),
        ("H4_Q4_ord2_NoB6_NyquistPi_s2500","h4",    True,  4, 2, False, 2500, 1.2e-2, True),
    ]

    seeds = (0, 1, 2, 3, 4)
    all_records: dict[str, list[dict[str, Any]]] = {}
    summaries: dict[str, dict[str, Any]] = {}
    saved_winner_genomes: dict[str, str] = {}

    for c_idx, (cname, kind, nyq, qblk, order, use_b6, steps, lr, do_gmdl) in enumerate(cfgs):
        seed_rows = []
        t0_cfg = time.perf_counter()
        for seed in seeds:
            t0 = time.perf_counter()
            # Identical init seed for paired StdRoPE vs NyquistPi comparison!
            base_seed = 9100 + seed * 97 + (0 if kind == "dense" else (10 * order + (0 if use_b6 else 5)))
            torch.manual_seed(base_seed)
            if kind == "dense":
                m: nn.Module = H4HostNet(2, TF64_ARGS, ny=int(nyq)).to(device)
            else:
                m = H4NyquistTrainer(Q_blk=qblk, order=order, use_const=use_b6, nyquist_pi=nyq).to(device)

            params = [p for p in m.parameters() if p.requires_grad]
            opt = torch.optim.AdamW(params, lr=lr, weight_decay=1e-3)
            sched = _warmup_cosine(opt, steps)
            qs = int(round(steps * 0.72))

            # Deterministic batch stream shared identically across paired configs for the same seed!
            for st in range(steps):
                if kind == "h4" and st == qs:
                    m.set_qat(8, 4)
                inp, tgt, mask = task.sample_batch(256, seq_len=16)
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(m(inp)[mask], tgt[mask])
                loss.backward()
                torch.nn.utils.clip_grad_norm_(params, 1.0)
                opt.step()
                sched.step()
            sync_device(device)
            wall_s = round(time.perf_counter() - t0, 3)

            # Approximate forward+backward FLOPs for 2-layer tf64 (batch 256, seq 18, 75,328 params)
            flops_est = float(steps * 256 * 18 * 75328 * 6)

            if kind == "h4":
                ref_cpu, gb, bd = m.export_h4_nyquist(bw_layer=4, bw_gain=8)
                eval_mod = ref_cpu.to(device)
                ev = evaluate_long_range_ar(eval_mod, eval_batches)
                qk_diag = measure_layer1_qk_pi_energy(ref_cpu)
                # Full live GMDL02 subprocess check on EVERY seed of every H4 config!
                rep = account_p2_model(
                    method_name=cname,
                    task_name="long_range_ar_V64_L16_256",
                    capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                    decoder_source=DECODER_SOURCE,
                    genome_bytes=gb,
                    reference_model=ref_cpu.to("cpu"),
                    probe_inputs=probe_cpu,
                    compute_ledger=ComputeLedger(
                        train_steps=steps,
                        train_flops_est=flops_est,
                        search_candidates_evaluated=1,
                        train_wall_sec=wall_s,
                    ),
                    marginal_breakdown=MarginalBitBreakdown(
                        precision_bits=bd.get("quant_scales_bits", 32),
                        architecture_bits=bd.get("header_bits", 160),
                        constants_bits=max(0, len(gb) * 8 - bd.get("header_bits", 160)),
                    ),
                    device="cpu",
                    atol=1e-5,
                    weight_atol=1e-5,
                    verify_subprocess=True,
                )
                assert rep.passed and rep.cross_process_deterministic and rep.max_forward_abs_err == 0.0, (cname, seed, rep.errors)
                if seed == 0 and steps == 2500 and use_b6 and order == 2:
                    saved_winner_genomes[cname] = gb.hex()
                row = {
                    "seed": seed,
                    "eval": ev,
                    "qk_diag": qk_diag,
                    "wall_sec": wall_s,
                    "accounting": rep.to_dict(),
                }
            else:
                ev = evaluate_long_range_ar(m, eval_batches)
                qk_diag = measure_layer1_qk_pi_energy(m)
                row = {
                    "seed": seed,
                    "eval": ev,
                    "qk_diag": qk_diag,
                    "wall_sec": wall_s,
                    "param_count": sum(p.numel() for p in m.parameters()),
                    "fp32_bits": sum(p.numel() for p in m.parameters()) * 32,
                    "int4_uncompressed_bits": sum(p.numel() for p in m.parameters()) * 4,
                    "compute_ledger": ComputeLedger(
                        train_steps=steps, train_flops_est=flops_est, search_candidates_evaluated=1, train_wall_sec=wall_s
                    ).to_dict(),
                }
            seed_rows.append(row)

        all_records[cname] = seed_rows
        summ: dict[str, Any] = {
            "kind": kind, "nyquist_pi": nyq, "order": order, "use_b6": use_b6, "steps": steps,
            "wall_sec_5seeds": round(time.perf_counter() - t0_cfg, 2),
        }
        for L in eval_Ls:
            summ[f"L{L}"] = _stat_summary([r["eval"][f"L{L}"] for r in seed_rows])
        summ["qk_pi_pair_frac"] = _stat_summary([r["qk_diag"]["qk_pi_pair_frac_mean"] for r in seed_rows])
        if kind == "h4":
            summ["marginal_coded_bits"] = _stat_summary([float(r["accounting"]["marginal_genome_coded_bits"]) for r in seed_rows])
            summ["total_exec_bits"] = _stat_summary([float(r["accounting"]["total_executable_bits"]) for r in seed_rows])
            summ["shared_decoder_code_bits"] = seed_rows[0]["accounting"]["shared_decoder_code_bits"]
        summaries[cname] = summ
        bits_str = f"cod={summ['marginal_coded_bits']['mean']:.0f}b tot={summ['total_exec_bits']['mean']:.0f}b" if kind == "h4" else "dense_75k"
        print(
            f"  {cname:32s} | {bits_str:19s} | "
            f"L16={summ['L16']['mean']*100:5.2f}±{summ['L16']['std']*100:4.2f}% "
            f"L32={summ['L32']['mean']*100:5.2f}±{summ['L32']['std']*100:4.2f}% "
            f"L64={summ['L64']['mean']*100:5.2f}±{summ['L64']['std']*100:4.2f}% "
            f"L128={summ['L128']['mean']*100:5.2f}±{summ['L128']['std']*100:4.2f}% "
            f"L256={summ['L256']['mean']*100:5.2f}±{summ['L256']['std']*100:4.2f}% | "
            f"QK_pi={summ['qk_pi_pair_frac']['mean']*100:4.1f}%"
        )

    # Compute key statistical hypothesis tests (NyquistPi vs StdRoPE, WithB6 vs NoB6, H4+Nyq vs Dense)
    comparisons = {}
    pairs_to_test = [
        ("Dense_Nyq_vs_Std_s1100",    "Dense_tf64_NyquistPi_s1100",       "Dense_tf64_StdRoPE_s1100"),
        ("H4_ord1_Nyq_vs_Std_s1100",  "H4_Q4_ord1_NyquistPi_s1100",       "H4_Q4_ord1_StdRoPE_s1100"),
        ("H4_ord2_Nyq_vs_Std_s1100",  "H4_Q4_ord2_NyquistPi_s1100",       "H4_Q4_ord2_StdRoPE_s1100"),
        ("Dense_Nyq_vs_Std_s2500",    "Dense_tf64_NyquistPi_s2500",       "Dense_tf64_StdRoPE_s2500"),
        ("H4_ord1_Nyq_vs_Std_s2500",  "H4_Q4_ord1_NyquistPi_s2500",       "H4_Q4_ord1_StdRoPE_s2500"),
        ("H4_ord2_Nyq_vs_Std_s2500",  "H4_Q4_ord2_NyquistPi_s2500",       "H4_Q4_ord2_StdRoPE_s2500"),
        ("H4_ord2_Nyq_vs_DenseStd_s2500", "H4_Q4_ord2_NyquistPi_s2500",   "Dense_tf64_StdRoPE_s2500"),
        ("H4_ord2_Nyq_vs_DenseNyq_s2500", "H4_Q4_ord2_NyquistPi_s2500",   "Dense_tf64_NyquistPi_s2500"),
        ("B6_kappa1_vs_NoB6_Std_s2500",   "H4_Q4_ord2_StdRoPE_s2500",     "H4_Q4_ord2_NoB6_StdRoPE_s2500"),
        ("B6_kappa1_vs_NoB6_Nyq_s2500",   "H4_Q4_ord2_NyquistPi_s2500",   "H4_Q4_ord2_NoB6_NyquistPi_s2500"),
    ]
    print("\n=== KEY STATISTICAL COMPARISONS (n=5, ddof=1) ===")
    for label, a_name, b_name in pairs_to_test:
        comp = {}
        for L in eval_Ls:
            comp[f"L{L}"] = _compare_pair(
                [r["eval"][f"L{L}"] for r in all_records[a_name]],
                [r["eval"][f"L{L}"] for r in all_records[b_name]],
            )
        comparisons[label] = comp
        print(
            f"  {label:32s}: dL16={comp['L16']['diff']*100:+6.2f}pp "
            f"dL64={comp['L64']['diff']*100:+6.2f}pp (pW={comp['L64']['welch_p']:.2e}) "
            f"dL128={comp['L128']['diff']*100:+6.2f}pp (pW={comp['L128']['welch_p']:.2e}) "
            f"dL256={comp['L256']['diff']*100:+6.2f}pp (pW={comp['L256']['welch_p']:.2e})"
        )

    out = {
        "hybrid": "Hybrid1_H4_NyquistPi",
        "capability_tag": CapabilityTag.GENERATES_TRAINED_PARAMS.value,
        "device": str(device),
        "decoder_file": "decoder_h4_nyquist.py",
        "decoder_raw_bytes": len(DECODER_SOURCE.encode("utf-8")),
        "summaries": summaries,
        "comparisons": comparisons,
        "saved_winner_genomes_hex": saved_winner_genomes,
        "records": all_records,
        "total_wall_sec": round(time.perf_counter() - t_all, 2),
        "peak_mps_memory_mb": round(torch.mps.driver_allocated_memory() / (1024.0 ** 2), 2) if device.type == "mps" else 0.0,
    }
    out_path = R2_DIR / "hybrid1_h4_nyquist_results.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {out['total_wall_sec']} s.")


if __name__ == "__main__":
    main()
