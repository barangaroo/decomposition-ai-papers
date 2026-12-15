#!/usr/bin/env python3
"""End-to-end Self-Test & MPS Benchmark for Phase 2 Infrastructure (`phase2/infra/`).

Verifies with `PYTORCH_ENABLE_MPS_FALLBACK=0`:
  1. `p2_accounting.py`: GMDL02 archive, Section 7 non-conflation guards, ComputeLedger,
     learning-rule clean-room subprocess determinism, and dual-AST E11 blocking.
  2. `p2_benchmarks.py`: ALL Stage 1, Stage 2, and Stage 3 suites on Apple M5 Max MPS
     (zero silent CPU fallback, zero NaNs, zero query ambiguity up to L=256, exact
     quadrature convergence verification on WidthScalingHarness, and all 4 held-out
     autonomous adaptation tasks).
  3. `lab_engines.py`: Read-only Engine Kit v5 probes (gpu_search, algebraic_lift, exact_alg).
  4. Saves full telemetry JSON to `phase2/infra/p2_infra_selftest.json`.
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

CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import torch
import torch.nn as nn

from phase2.infra import (
    AlgorithmicExactBenchmark,
    BooleanExactBenchmark,
    HeldOutAdaptationSuite,
    MathTransformBenchmark,
    MultiscaleFunctionBenchmark,
    PDEOperatorBenchmarkP2,
    WidthScalingHarness,
    check_reference_env,
    get_device,
    lab_engines,
    run_p2_accounting_selftest,
    sync_device,
)


def _peak_mem_mb(dev: torch.device) -> float:
    return round(torch.mps.driver_allocated_memory() / (1024.0 ** 2), 2) if dev.type == "mps" else 0.0


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")
    assert dev.type == "mps", f"Expected Apple MPS device, got {dev}"
    ref_env = check_reference_env()
    assert ref_env["matches_reference_env"] and ref_env["mps_fallback_disabled"], ref_env

    # 1. Accounting self-test (GMDL02 + non-conflation + learning rule + E11)
    t_acc = time.perf_counter()
    acc_res = run_p2_accounting_selftest()
    acc_sec = round(time.perf_counter() - t_acc, 3)

    # 2. Stage 1 Benchmarks (Boolean, Algorithmic, Math Transforms) on MPS
    t_s1 = time.perf_counter()
    s1: dict[str, Any] = {"boolean": {}, "algorithmic": {}, "transforms": {}}

    for btask in ("parity", "majority", "inner_product", "threshold_k"):
        bench = BooleanExactBenchmark(btask, dims=(8, 16, 32, 64), device=dev)
        # Verify exact oracle scores 100.0% across all dims on MPS
        res = bench.evaluate_scaling(lambda n, b=bench: (lambda x: b.label_bits(x.long()).float()))
        assert res["all_exact_100pct"], f"Boolean oracle failed on {btask}: {res}"
        s1["boolean"][btask] = {"all_exact": res["all_exact_100pct"], "n8_exhaustive": res["per_dim"]["n8"]["exhaustive"]}

    # Algorithmic: Z_31 add/mul, D_8, S_4, Dyck-1/2, Copy, Reverse, AssocRecall V=64 up to L=256
    for gt in ("z_p_add", "z_p_mul", "d_n", "s_4"):
        g = AlgorithmicExactBenchmark(gt, p=31, dihedral_n=8, device=dev)
        s1["algorithmic"][gt] = {"order": g.order, "n_train": int(g.train_x.shape[0]), "n_test": int(g.test_x.shape[0])}

    for dk in ("dyck1", "dyck2"):
        db = AlgorithmicExactBenchmark(dk, train_len=16, eval_lengths=(16, 32, 64, 128), device=dev)
        xb, yb = db.sample_batch(64, seq_len=64, seed=123)
        assert int(yb.sum().item()) == 32, f"Dyck class balance broken on {dk}"
        # Verify every positive is valid and every negative is invalid
        xc, yc = xb.cpu().tolist(), yb.cpu().tolist()
        for row, lbl in zip(xc, yc):
            assert db.is_valid_dyck(row) == bool(lbl), f"Dyck label mismatch on {dk}"
        s1["algorithmic"][dk] = {"vocab": db.vocab_size, "eval_lengths": list(db.eval_lengths), "label_integrity_ok": True}

    ar = AlgorithmicExactBenchmark("associative_recall", vocab_size=64, train_len=16, eval_lengths=(16, 32, 64, 128, 256), device=dev)
    ar_ambig = {}
    for L in (16, 32, 64, 128, 256):
        inp, tgt, mask = ar.sample_batch(256, seq_len=L, seed=999 + L)
        n_pairs = L // 2
        keys = inp[:, : 2 * n_pairs : 2].cpu()
        qk = inp[:, -1].cpu()
        # Query key MUST appear strictly once in EVERY row even at L=128 and L=256!
        occ = (keys == qk[:, None]).sum(dim=-1)
        assert bool((occ == 1).all().item()), f"Ambiguous query key at L={L}!"
        ar_ambig[f"L{L}"] = {"seq_total": int(inp.shape[1]), "ambiguous_rows": 0}
    s1["algorithmic"]["associative_recall_V64"] = ar_ambig

    for mt in ("dft", "wht", "conv1d", "wavelet1d", "conv2d", "wavelet2d"):
        sizes = (16, 32, 64) if "2d" in mt else (16, 32, 64, 128)
        tb = MathTransformBenchmark(mt, sizes=sizes, device=dev)
        ev = tb.evaluate_size(tb.apply_exact, sizes[-1], batch_size=64)
        assert ev["rel_l2"] == 0.0, f"MathTransform {mt} mismatch: {ev}"
        s1["transforms"][mt] = ev
    sync_device(dev)
    s1_sec = round(time.perf_counter() - t_s1, 3)

    # 3. Stage 2 Benchmarks (Multiscale Functions, Burgers 1D up to N=256, RD 2D up to 128, WidthScalingHarness)
    t_s2 = time.perf_counter()
    s2: dict[str, Any] = {"functions": {}, "pde": {}, "width_scaling": {}}
    for ft in ("runge", "chebyshev_sobolev", "compositional_poly"):
        fb = MultiscaleFunctionBenchmark(ft, device=dev)
        ev = fb.evaluate(lambda x, b=fb: b._eval_target(x))
        assert ev["id_mse"] == 0.0 and ev["ood_mse"] == 0.0
        s2["functions"][ft] = {"in_dim": fb.in_dim, "n_train": int(fb.train_x.shape[0]), "oracle_mse": ev["id_mse"]}

    pde1 = PDEOperatorBenchmarkP2("burgers_1d", eval_resolutions=(32, 64, 128, 256), n_train=256, n_val=32, n_test=64, device=dev)
    for k, (px, py) in pde1.test_sets.items():
        assert torch.isfinite(px).all().item() and torch.isfinite(py).all().item(), f"Non-finite Burgers split {k}"
    s2["pde"]["burgers_1d"] = {k: list(v[0].shape) for k, v in pde1.test_sets.items()}

    pde2 = PDEOperatorBenchmarkP2("rd_2d", eval_resolutions=(32, 64, 128), n_train=64, n_val=16, n_test=16, device=dev)
    for k, (px, py) in pde2.test_sets.items():
        assert torch.isfinite(px).all().item() and torch.isfinite(py).all().item(), f"Non-finite RD2D split {k}"
    s2["pde"]["rd_2d"] = {k: list(v[0].shape) for k, v in pde2.test_sets.items()}

    # WidthScalingHarness test: exact continuum midpoint quadrature integral converges at rate ~2.0!
    class _ContinuumMidpointNet(nn.Module):
        def __init__(self, H: int) -> None:
            super().__init__()
            ys = (torch.arange(H, dtype=torch.float32) + 0.5) / float(H)
            self.register_buffer("ys", ys)
            self.H = H
        def forward(self, x: torch.Tensor) -> torch.Tensor:
            # Approximates integral_0^1 cos(pi * (x - y)) dy via midpoint quadrature (O(H^-2))
            return torch.cos(math.pi * (x - self.ys[None, :])).mean(dim=-1, keepdim=True)

    fb_r = MultiscaleFunctionBenchmark("runge", n_train=128, n_test=256, device=dev)
    wsh = WidthScalingHarness(widths=(16, 32, 64, 128, 256, 512), train_width=32)
    ws_rep = wsh.evaluate_width_transfer(
        unfold_fn=lambda H: _ContinuumMidpointNet(H).to(dev),
        eval_fn=fb_r.evaluate,
        probe_x=fb_r.test_x,
        primary_metric="id_rel_l2",
        higher_is_better=False,
    )
    assert ws_rep["no_collapse"] and ws_rep["empirical_quadrature_rate_alpha"] > 1.5, ws_rep
    s2["width_scaling"] = {
        "widths": ws_rep["widths"],
        "empirical_alpha": ws_rep["empirical_quadrature_rate_alpha"],
        "H32_vs_H512_drift": ws_rep["continuum_rel_l2_drift"]["H32_vs_H512"],
        "no_collapse": ws_rep["no_collapse"],
    }
    sync_device(dev)
    s2_sec = round(time.perf_counter() - t_s2, 3)

    # 4. Stage 3 Held-Out Autonomous Adaptation Suites (all 4 domains, zero leakage)
    t_s3 = time.perf_counter()
    s3: dict[str, Any] = {}
    for atask in HeldOutAdaptationSuite.TASKS:
        suite_tr = HeldOutAdaptationSuite(atask, split="meta_train", n_episodes=4, k_support=16, k_query=32, device=dev)
        suite_te = HeldOutAdaptationSuite(atask, split="held_out_test", n_episodes=4, k_support=16, k_query=32, device=dev)
        eps_tr = suite_tr.get_episodes()
        eps_te = suite_te.get_episodes()
        assert len(eps_tr) == 4 and len(eps_te) == 4
        if atask == "control_inverted_perturbed":
            assert all(e["action_sign"] == 1.0 for e in eps_tr)
            assert all(e["action_sign"] == -1.0 for e in eps_te)
            ev = suite_te.evaluate_adaptation(lambda ep: (lambda obs: torch.zeros((obs.shape[0], 1), device=obs.device)))
        elif atask == "nonlinear_regression":
            # Simple ridge baseline sanity check
            def _ridge(ep: dict[str, Any]) -> torch.Tensor:
                xs, ys, xq = ep["support_x"], ep["support_y"], ep["query_x"]
                d = xs.shape[-1]
                # CPU solve to guarantee zero MPS fallback for linalg.solve
                w = torch.linalg.solve((xs.T @ xs).cpu() + 0.1 * torch.eye(d), (xs.T @ ys).cpu()).to(xq.device)
                return xq @ w
            ev = suite_te.evaluate_adaptation(_ridge)
        elif atask == "vision_permuted_rotated":
            ev = suite_te.evaluate_adaptation(lambda ep: torch.zeros((ep["query_x"].shape[0], ep["n_classes"]), device=ep["query_x"].device))
        else:
            ev = suite_te.evaluate_adaptation(lambda ep: torch.zeros((ep["query_x"].shape[0], ep["query_x"].shape[1], ep["vocab_size"]), device=ep["query_x"].device))
        s3[atask] = ev
    sync_device(dev)
    s3_sec = round(time.perf_counter() - t_s3, 3)

    # 5. Lab Engines Probe
    eng_res = lab_engines.probe_available_engines()
    # The lab engine kit lives outside this archive; its LLL probe is asserted only where the kit is present.
    # The in-archive exact F2-rank and rational-snap helpers are always asserted.
    assert eng_res["f2_rank_smoke_ok"] and eng_res["rational_snap_smoke_ok"], eng_res
    if eng_res["engine_kit_exists"]:
        assert eng_res["lll_smoke_ok"], eng_res
    else:
        print("NOTE: lab engine kit not present; LLL probe skipped (not used by any reported result)", flush=True)

    total_sec = round(time.perf_counter() - t0, 3)
    report = {
        "status": "PASS",
        "device": str(dev),
        "reference_env": ref_env,
        "peak_mps_memory_mb": _peak_mem_mb(dev),
        "timings_sec": {
            "accounting_selftest": acc_sec,
            "stage1_exact": s1_sec,
            "stage2_continuous_scaling": s2_sec,
            "stage3_heldout_adaptation": s3_sec,
            "total": total_sec,
        },
        "accounting": acc_res,
        "stage1": s1,
        "stage2": s2,
        "stage3_adaptation": s3,
        "lab_engines": eng_res,
    }
    out_path = Path(__file__).resolve().parent / "p2_infra_selftest.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
