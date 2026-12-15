#!/usr/bin/env python3
"""Phase 2 Round 2 — Hybrid 1C Mechanistic Cure:
Frequency-Curriculum Saddle Escape (StdRoPE -> Nyquist-pi at step 500/2500, +0 bits / +0 params).

Diagnoses why naive step-0 `H4 + NyquistPi` suffers a bimodal pure-parity saddle (~1/m = 12.5%
at L=16 with QK_pi ~ 74-87% on 3/5 seeds for ord2, 2/5 seeds for ord1) even after decoupling
r=7 (`Hybrid 1B`, 2/5 conv) or lowering LR (`lr=2e-3`, 2/5 conv):
  - In `H4`, `em.weight` is itself compressed into the Q=4 Kronecker-Legendre basis, so at
    step 0 token keys are weakly separated while the discrete omega_7=pi parity gate gives
    an immediate greedy gradient (ln 64 -> ln 8 by uniform attention over odd value slots),
    trapping softmax in the pure-parity saddle before key matching forms.
  - Cure (ZERO extra parameters, ZERO extra bits, IDENTICAL `decoder_h4_nyquist.py` `fg & 8`
    genomes, IDENTICAL 2,500 total steps!): train the first 500 steps with `StdRoPE` (`ny=0`)
    so `H4` reliably forms its key-matching embedding & induction circuit (5/5 seeds), then
    activate the 0-bit Nyquist-pi frequency toggle (`ny=1`, omega_7 -> pi) for steps 500..2500!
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

R2_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = R2_DIR.parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
from scipy import stats
import torch
import torch.nn.functional as F

from harness.tasks import get_device, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import LongRangeAssociativeRecallBenchmark

sys.path.insert(0, str(R2_DIR))
from run_hybrid1_h4_nyquist import (
    DECODER_SOURCE,
    H4NyquistTrainer,
    _warmup_cosine,
    evaluate_long_range_ar,
    h4_ny_reconstruct,
    measure_layer1_qk_pi_energy,
)

T_CRIT_DF4 = float(stats.t.ppf(0.975, df=4))


def _stat(vals: list[float]) -> dict[str, float]:
    a = np.asarray(vals, dtype=np.float64)
    m = float(a.mean())
    s = float(a.std(ddof=1)) if len(a) > 1 else 0.0
    return {"mean": round(m, 5), "std": round(s, 5), "ci95": round(T_CRIT_DF4 * s / math.sqrt(len(a)), 5)}


def _cmp(a: list[float], b: list[float]) -> dict[str, Any]:
    aa, bb = np.asarray(a, dtype=np.float64), np.asarray(b, dtype=np.float64)
    _, pw = stats.ttest_ind(aa, bb, equal_var=False)
    _, pu = stats.mannwhitneyu(aa, bb, alternative="two-sided")
    _, pp = stats.ttest_rel(aa, bb)
    return {
        "diff_pp": round(float(aa.mean() - bb.mean()) * 100.0, 2),
        "welch_p": float(f"{pw:.3e}") if math.isfinite(float(pw)) else 1.0,
        "mwu_p": float(f"{pu:.3e}"),
        "paired_p": float(f"{pp:.3e}") if math.isfinite(float(pp)) else 1.0,
    }


def main() -> None:
    t0_all = time.perf_counter()
    dev = get_device("auto")
    print(f"Running Hybrid 1C (StdRoPE->NyquistPi Frequency-Curriculum Cure, 5 seeds, 2500 steps) on device={dev}", flush=True)

    lengths = (16, 32, 64, 128, 256)
    bench = LongRangeAssociativeRecallBenchmark(vocab_size=64, train_len=16, eval_lengths=lengths, device=dev, seed=42)
    eval_batches = {L: bench.sample_batch(512, seq_len=L, seed=7000 + L) for L in lengths}
    probe_x = eval_batches[16][0][:8].cpu()
    h1 = json.load(open(R2_DIR / "hybrid1_h4_nyquist_results.json"))

    results: dict[str, Any] = {
        "hybrid": "Hybrid1C_Frequency_Curriculum_Cure",
        "curriculum": "StdRoPE (steps 0..499) -> NyquistPi (steps 500..2499), matched 2500 total steps, +0 bits",
        "configs": {},
        "summaries": {},
        "comparisons_vs_hybrid1": {},
        "saved_genomes_hex": {},
    }

    steps = 2500
    switch_step = 500
    qat_start = int(steps * 0.65)

    for order in (1, 2):
        cname = f"H4_Q4_ord{order}_NyquistPi_Curr_s2500"
        rows = []
        best_l256 = -1.0
        best_hex = ""
        for seed in range(5):
            torch.manual_seed(2026 + seed)
            t0 = time.perf_counter()
            tr_mod = H4NyquistTrainer(Q_blk=4, order=order, use_const=True, nyquist_pi=True).to(dev)
            # Phase 1 of curriculum (steps 0..switch_step-1): StdRoPE (ny=0)
            tr_mod._template.ny = 0
            opt = torch.optim.AdamW(tr_mod.parameters(), lr=5e-3, weight_decay=1e-2)
            sch = _warmup_cosine(opt, steps)
            tr_mod.train()
            for st in range(steps):
                if st == switch_step:
                    tr_mod._template.ny = 1  # Activate 0-bit Nyquist-pi frequency toggle!
                if st == qat_start:
                    tr_mod.set_qat(None, 4, 8)
                inp, tgt, msk = bench.sample_batch(128, seq_len=16, seed=100000 * seed + st)
                opt.zero_grad(set_to_none=True)
                loss = F.cross_entropy(tr_mod(inp)[msk], tgt[msk])
                loss.backward()
                torch.nn.utils.clip_grad_norm_(tr_mod.parameters(), 1.0)
                opt.step()
                sch.step()
            sync_device(dev)
            wall = time.perf_counter() - t0
            tr_mod.eval()
            ref_cpu, gb, bd = tr_mod.export_h4_nyquist(4, 8)
            ref_dev = h4_ny_reconstruct(gb, device=dev)
            ev = evaluate_long_range_ar(ref_dev, eval_batches)
            qd = measure_layer1_qk_pi_energy(ref_cpu)
            flops_est = float(steps * 128 * 16 * 75328 * 6)
            rep = account_p2_model(
                method_name=f"{cname}_seed{seed}",
                task_name="long_range_ar_V64_L16_to_256",
                capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
                decoder_source=DECODER_SOURCE,
                genome_bytes=gb,
                reference_model=ref_cpu,
                probe_inputs=probe_x,
                compute_ledger=ComputeLedger(train_steps=steps, train_flops_est=flops_est, search_candidates_evaluated=1, train_wall_sec=round(wall, 2)),
                marginal_breakdown=MarginalBitBreakdown(
                    architecture_bits=bd.get("header_bits", 0),
                    precision_bits=bd.get("scale_bits", 0),
                    constants_bits=bd.get("payload_bits", 0),
                ),
                device="cpu",
                verify_subprocess=True,
            )
            assert rep.passed, f"GMDL02 failed for {cname} s={seed}: {rep.errors}"
            rows.append({
                "seed": seed,
                "eval": ev,
                "qk_diag": qd,
                "wall_sec": round(wall, 2),
                "accounting": rep.to_dict(),
            })
            if ev["L256"] > best_l256:
                best_l256 = ev["L256"]
                best_hex = gb.hex()
            print(
                f"  [{cname}|s={seed}] L16={ev['L16']*100:5.1f} L32={ev['L32']*100:5.1f} L64={ev['L64']*100:5.1f} "
                f"L128={ev['L128']*100:5.1f} L256={ev['L256']*100:5.1f} | QK_pi={qd['qk_pi_pair_frac_mean']*100:4.1f}% "
                f"| cod={rep.marginal_genome_coded_bits}b tot={rep.total_executable_bits}b | {wall:.1f}s",
                flush=True,
            )

        summ = {f"L{L}": _stat([r["eval"][f"L{L}"] for r in rows]) for L in lengths}
        summ["qk_pi_frac"] = _stat([r["qk_diag"]["qk_pi_pair_frac_mean"] for r in rows])
        summ["coded_bits"] = _stat([float(r["accounting"]["marginal_genome_coded_bits"]) for r in rows])
        summ["total_bits"] = _stat([float(r["accounting"]["total_executable_bits"]) for r in rows])
        summ["converged_seeds_gt90_L16"] = sum(1 for r in rows if r["eval"]["L16"] > 0.90)
        results["configs"][cname] = rows
        results["summaries"][cname] = summ
        results["saved_genomes_hex"][cname] = best_hex
        print(
            f"  SUMMARY {cname:34s} ({summ['converged_seeds_gt90_L16']}/5 conv) | cod={summ['coded_bits']['mean']:.0f}b "
            f"| L16={summ['L16']['mean']*100:5.2f}±{summ['L16']['std']*100:4.2f}% "
            f"L32={summ['L32']['mean']*100:5.2f}±{summ['L32']['std']*100:4.2f}% "
            f"L64={summ['L64']['mean']*100:5.2f}±{summ['L64']['std']*100:4.2f}% "
            f"L128={summ['L128']['mean']*100:5.2f}±{summ['L128']['std']*100:4.2f}% "
            f"L256={summ['L256']['mean']*100:5.2f}±{summ['L256']['std']*100:4.2f}% | QK_pi={summ['qk_pi_frac']['mean']*100:4.1f}%",
            flush=True,
        )

        for base_name in (
            "Dense_tf64_StdRoPE_s2500",
            "Dense_tf64_NyquistPi_s2500",
            f"H4_Q4_ord{order}_StdRoPE_s2500",
            f"H4_Q4_ord{order}_NyquistPi_s2500",
        ):
            base_rows = h1["records"][base_name]
            results["comparisons_vs_hybrid1"][f"{cname}_vs_{base_name}"] = {
                f"L{L}": _cmp([r["eval"][f"L{L}"] for r in rows], [r["eval"][f"L{L}"] for r in base_rows])
                for L in lengths
            }

    results["wall_sec"] = round(time.perf_counter() - t0_all, 2)
    out_path = R2_DIR / "hybrid1c_curriculum_cure_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {results['wall_sec']} s.", flush=True)


if __name__ == "__main__":
    main()
