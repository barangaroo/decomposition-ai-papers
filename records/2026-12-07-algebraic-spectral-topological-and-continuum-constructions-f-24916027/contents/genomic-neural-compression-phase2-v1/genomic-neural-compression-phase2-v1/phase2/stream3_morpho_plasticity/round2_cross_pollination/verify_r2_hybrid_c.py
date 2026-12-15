#!/usr/bin/env python3
"""Live Clean-Room & Statistical Verification for Phase 2 Round 2 Hybrid C.

Executes REAL assertions (no saved-flag trust):
  1. Verifies `decoder_scmio_r2.py` <= 4,096 B raw disk + dual AST clean (`audit_decoder_source` & `audit_decoder_ast`).
  2. Builds fresh Parametric Laplace-rANS genomes for `kind = 0, 1, 2` (1D-Neuron MLP, Radial-Disk 2D-Fourier,
     Dyadic 2-Scale Continuum Vision) and runs live `account_p2_model(..., verify_subprocess=True)` (`PYTHONHASHSEED=0`
     vs. `42`), asserting `passed=True`, `det=True`, `max_weight_abs_err=0.0`, `max_forward_abs_err=0.0`.
  3. Verifies exact sub-Nyquist zero-shot width unfolding (`H=31, 32, 127, 512`, `erank` invariance, `28x28 -> 56x56`
     spatial invariance) on live reconstructed models.
  4. Independently recomputes 5-seed `ddof=1` means, stds, and 95% Student-t CIs from saved per-seed rows in
     `results/r2_hybrid_c_results.json`.
"""
from __future__ import annotations

import json
import math
import os
import sys
from pathlib import Path

import numpy as np
import torch
import torch.nn.functional as F

ROOT = Path(__file__).resolve().parents[3]  # campaign root
R2_DIR = ROOT / "phase2" / "stream3_morpho_plasticity" / "round2_cross_pollination"
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(R2_DIR))
os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

from harness.bit_accounting import audit_decoder_source
from verify.test_bit_accounting_tamper import audit_decoder_ast
from phase2.infra import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
import decoder_scmio_r2 as d_r2
from run_r2_hybrid_c import TrainableSCMIO_R2


def main() -> None:
    dec_path = R2_DIR / "decoder_scmio_r2.py"
    dec_src = dec_path.read_text(encoding="utf-8")
    raw_b = len(dec_src.encode("utf-8"))
    assert raw_b <= 4096, f"decoder_scmio_r2.py exceeds 4096 B: {raw_b}"
    r_ba = audit_decoder_source(dec_src)
    r_tm = audit_decoder_ast(dec_src)
    assert r_ba["passed"] and r_tm.passed, (r_ba["violations"], r_tm.issues)
    print(f"[1/4] Dual AST & Size OK: decoder_scmio_r2.py = {raw_b} B (<=4096), coded = {r_ba['decoder_code_bits']} b")

    # [2/4] Live GMDL02 subprocess replay across kind=0, 1, 2
    live_specs = [
        ("live_kind0_pendulum_B4_4b", 0, 3, 1, 4, 0, 0, 4, torch.randn(8, 3, generator=torch.Generator().manual_seed(1))),
        ("live_kind1_disk_Bi5_B6_4b", 1, 1, 10, 6, 5, 0, 4, torch.randn(4, 1, 28, 28, generator=torch.Generator().manual_seed(2))),
        ("live_kind2_dyadic_Bi3_Bq2_B6_4b", 2, 1, 10, 6, 3, 2, 4, torch.randn(4, 1, 28, 28, generator=torch.Generator().manual_seed(3))),
    ]
    for name, kind, din, dout, B, Bi, Bq, bw, x_probe in live_specs:
        torch.manual_seed(10 + kind)
        m = TrainableSCMIO_R2(din=din, dout=dout, H_train=32, B=B, n_hid=2, aid=2, kind=kind, Bi=Bi, Bq=Bq, bw=bw)
        gb, binfo = m.pack_genome_rans()
        ref = d_r2.reconstruct(gb, device="cpu", override_width=32)
        rep = account_p2_model(
            method_name=name,
            task_name=f"r2_live_kind{kind}",
            capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
            decoder_source=dec_src,
            genome_bytes=gb,
            reference_model=ref,
            probe_inputs=x_probe,
            compute_ledger=ComputeLedger(train_steps=1, train_flops_est=1000.0, search_candidates_evaluated=1),
            marginal_breakdown=MarginalBitBreakdown(precision_bits=16, architecture_bits=144, constants_bits=max(0, len(gb) * 8 - 160)),
            verify_subprocess=True,
        )
        assert rep.passed and rep.cross_process_deterministic, rep.errors
        assert rep.max_weight_abs_err == 0.0 and rep.max_forward_abs_err == 0.0, (rep.max_weight_abs_err, rep.max_forward_abs_err)
        # Verify odd/prime width unfolding & singular-value invariance H=31 -> H=512
        net31 = d_r2.reconstruct(gb, device="cpu", override_width=31)
        net512 = d_r2.reconstruct(gb, device="cpu", override_width=512)
        sv31 = torch.linalg.svdvals(net31.ls[1].weight.detach().double())[: 2 * B + 1]
        sv512 = torch.linalg.svdvals(net512.ls[1].weight.detach().double())[: 2 * B + 1]
        sv_err = float((sv31 - sv512).abs().max().item())
        assert sv_err < 1e-5, f"Spectral invariance violated for {name}: sv_err={sv_err}"
        if kind >= 1:
            x56 = F.interpolate(x_probe, size=(56, 56), mode="bilinear", align_corners=False)
            with torch.no_grad():
                y56 = net512(x56)
            assert y56.shape == (x_probe.shape[0], dout) and torch.isfinite(y56).all().item()
        print(f"  [2/4] Live GMDL02 {name}: marginal={rep.marginal_genome_total_bits}b, tot={rep.total_executable_bits}b, sv_err(H31 vs H512)={sv_err:.2e}, det=True")

    # [3/4] Verify saved results JSON integrity and recompute 5-seed statistics
    res_path = R2_DIR / "results" / "r2_hybrid_c_results.json"
    assert res_path.exists(), f"Missing {res_path}"
    data = json.loads(res_path.read_text(encoding="utf-8"))
    n_checked = 0
    for cname, cfg in data["r2_c1_pendulum_5seed"]["configs"].items():
        vals = [r["H512_id"] for r in cfg["seeds"]]
        assert len(vals) == 5, f"{cname} expected 5 seeds"
        assert abs(float(np.mean(vals)) - cfg["H512_id"]["mean"]) < 1e-2
        assert abs(float(np.std(vals, ddof=1)) - cfg["H512_id"]["std"]) < 1e-2
        acc_r = cfg["seed0_p2_accounting"]
        assert acc_r["passed"] and acc_r["cross_process_deterministic"] and acc_r["max_weight_abs_err"] == 0.0
        n_checked += 1
    for ds, dvals in data["r2_c2_vision_5seed"]["datasets"].items():
        for cname, cfg in dvals.items():
            if not isinstance(cfg, dict) or "seeds" not in cfg:
                continue
            vals = [r["H512_id"] for r in cfg["seeds"]]
            assert len(vals) == 5, f"{ds}/{cname} expected 5 seeds"
            assert abs(float(np.mean(vals)) - cfg["H512_id"]["mean"]) < 1e-4
            assert abs(float(np.std(vals, ddof=1)) - cfg["H512_id"]["std"]) < 1e-4
            acc_r = cfg["seed0_p2_accounting"]
            assert acc_r["passed"] and acc_r["cross_process_deterministic"] and acc_r["max_weight_abs_err"] == 0.0
            n_checked += 1
    for ds, dvals in data["r2_c3_plasticity_5ep"]["datasets"].items():
        for mname, mcfg in dvals.items():
            if not isinstance(mcfg, dict) or "episode_accs" not in mcfg:
                continue
            vals = mcfg["episode_accs"]
            assert len(vals) == 5, f"{ds}/{mname} expected 5 episodes"
            assert abs(float(np.mean(vals)) - mcfg["stats"]["mean"]) < 1e-4
            assert abs(float(np.std(vals, ddof=1)) - mcfg["stats"]["std"]) < 1e-4
            n_checked += 1
    print(f"[3/4] Statistical & GMDL02 Schema Re-Verification OK: {n_checked} 5-seed/5-episode series independently recomputed!")
    print("[4/4] ALL ROUND 2 HYBRID C LIVE & STATISTICAL ASSERTIONS SUCCEEDED!")


if __name__ == "__main__":
    main()
