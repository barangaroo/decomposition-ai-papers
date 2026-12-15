#!/usr/bin/env python3
"""Phase 2 Stream 4 — Round 2 Live Independent Verification Script.

Independently re-verifies ALL Round 2 Cross-Pollination artifacts with strict non-vacuous
assertions behind every PASS line:
  1. Dual-AST + <=4,096 B + 0-magic-float + zero-PRNG checks on all Round 2 decoders
     (`decoder_h4_nyquist.py`, `decoder_sheaf_2unitary.py`) and Round 1 `decoder_operad_ca.py`.
  2. Exact P2AccountingReport record-count & schema integrity checks plus headline 5-seed
     mean/std recomputation assertions across all 5 Round 2 JSON logs.
  3. LIVE clean-room GMDL02 subprocess replay (`verify_subprocess=True`, PYTHONHASHSEED=0 vs 42)
     AND strict live accuracy / conservation / 2-unitarity / scrambling assertions across
     Hybrid 1, Hybrid 1B, Hybrid 1C, Hybrid 2, and Hybrid 3.
"""
from __future__ import annotations

import importlib.util
import itertools
import json
import os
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
import torch

from harness.bit_accounting import audit_decoder_source
from harness.tasks import get_device, load_group_task, sync_device
from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
    audit_decoder_ast,
)
from phase2.infra.p2_benchmarks import DyckLanguageBenchmark, LongRangeAssociativeRecallBenchmark


def _load_mod(path: Path, name: str):
    spec = importlib.util.spec_from_file_location(name, str(path))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _check_accounting_dict(obj: Any, path: str, found: list[str]) -> None:
    if isinstance(obj, dict):
        if "marginal_genome_coded_bits" in obj and "total_executable_bits" in obj and "cross_process_deterministic" in obj:
            found.append(path)
            assert obj.get("passed") is True, f"{path}: passed != True"
            assert obj.get("cross_process_deterministic") is True, f"{path}: cross_process_deterministic != True"
            assert obj.get("uses_prng_basis") is False, f"{path}: uses_prng_basis != False"
            assert obj.get("errors") == [], f"{path}: non-empty errors: {obj.get('errors')}"
            assert "capability_tag" in obj and "compute_ledger" in obj, f"{path}: missing capability_tag or compute_ledger"
        else:
            for k, v in obj.items():
                _check_accounting_dict(v, f"{path}.{k}", found)
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            _check_accounting_dict(v, f"{path}[{i}]", found)


def _check_2u_and_scrambling(Rs: np.ndarray) -> tuple[float, float]:
    """Verify exact 2-unitarity (all 3 cuts) and 1-hop basis-product stalk entropy on decoded Rs."""
    max_cut_err = 0.0
    min_stalk_ent = 10.0
    I16 = np.eye(16, dtype=np.float64)
    for ei in range(Rs.shape[0]):
        U = Rs[ei].astype(np.float64)
        e_std = float(np.max(np.abs(U @ U.T - I16)))
        U4 = U.reshape(4, 4, 4, 4)
        Ur = U4.transpose(0, 2, 1, 3).reshape(16, 16)
        Up = U4.transpose(0, 3, 1, 2).reshape(16, 16)
        e_re = float(np.max(np.abs(Ur @ Ur.T - I16)))
        e_pt = float(np.max(np.abs(Up @ Up.T - I16)))
        max_cut_err = max(max_cut_err, e_std, e_re, e_pt)
        for col in range(16):
            sv = np.linalg.svd(U[:, col].reshape(4, 4), compute_uv=False)
            p = sv * sv
            p /= p.sum()
            p = p[p > 1e-18]
            ent = float(-(p * np.log2(p)).sum())
            min_stalk_ent = min(min_stalk_ent, ent)
    return max_cut_err, min_stalk_ent


def main() -> None:
    t0 = time.perf_counter()
    dev = get_device("auto")
    print(f"=== Stream 4 Round 2 LIVE Independent Verification (device={dev}) ===", flush=True)

    # 1. Dual-AST & size checks on all decoders
    decoders = [
        ("decoder_h4_nyquist.py", R2_DIR / "decoder_h4_nyquist.py"),
        ("decoder_sheaf_2unitary.py", R2_DIR / "decoder_sheaf_2unitary.py"),
        ("../decoder_operad_ca.py", STREAM_DIR / "decoder_operad_ca.py"),
    ]
    for label, p in decoders:
        sz = p.stat().st_size
        src = p.read_text(encoding="utf-8")
        p1 = audit_decoder_source(src)
        p2 = audit_decoder_ast(src)
        assert sz <= 4096, f"{label} exceeds 4096 B: {sz}"
        assert p1["passed"] and not p1["smuggling_suspected"], f"{label} P1 audit failed: {p1}"
        assert p2.passed and p2.metrics["magic_float_count"] == 0, f"{label} P2 audit failed: {p2}"
        print(f"  [AST PASS] {label:28s}: {sz:4d} B <= 4096 B | magic_floats=0 | zlib={p2.metrics['decoder_zlib_bits']}b", flush=True)

    dec_h4 = _load_mod(R2_DIR / "decoder_h4_nyquist.py", "dec_h4_r2")
    dec_2u = _load_mod(R2_DIR / "decoder_sheaf_2unitary.py", "dec_2u_r2")
    dec_op = _load_mod(STREAM_DIR / "decoder_operad_ca.py", "dec_op_r1")

    h1 = json.loads((R2_DIR / "hybrid1_h4_nyquist_results.json").read_text(encoding="utf-8"))
    h1b = json.loads((R2_DIR / "hybrid1b_decoupled_nyquist_results.json").read_text(encoding="utf-8"))
    h1c = json.loads((R2_DIR / "hybrid1c_curriculum_cure_results.json").read_text(encoding="utf-8"))
    h2 = json.loads((R2_DIR / "hybrid2_2unitary_sheaf_results.json").read_text(encoding="utf-8"))
    h3 = json.loads((R2_DIR / "hybrid3_stasheff_s4_s5_results.json").read_text(encoding="utf-8"))

    # 2. Exact record-count schema & 5-seed stat recomputation checks across all 5 JSON logs
    expected_counts = [
        ("hybrid1_h4_nyquist_results.json", h1, 50),
        ("hybrid1b_decoupled_nyquist_results.json", h1b, 10),
        ("hybrid1c_curriculum_cure_results.json", h1c, 10),
        ("hybrid2_2unitary_sheaf_results.json", h2, 2),
        ("hybrid3_stasheff_s4_s5_results.json", h3, 15),
    ]
    for fname, obj, exp_n in expected_counts:
        found: list[str] = []
        _check_accounting_dict(obj, fname, found)
        assert len(found) == exp_n, f"{fname}: expected {exp_n} P2AccountingReport records, got {len(found)}"
        print(f"  [SCHEMA PASS] {fname:42s}: {len(found):2d}/{exp_n:2d} full P2AccountingReport records verified", flush=True)

    # Recompute headline 5-seed stats from raw per-seed arrays to catch any JSON tampering
    for cname in ("H4_Q4_ord1_NyquistPi_Curr_s2500", "H4_Q4_ord2_NyquistPi_Curr_s2500"):
        rows = h1c["configs"][cname]
        assert len(rows) == 5
        for L in (16, 32, 64, 128, 256):
            vals = np.array([r["eval"][f"L{L}"] for r in rows], dtype=np.float64)
            saved = h1c["summaries"][cname][f"L{L}"]
            assert abs(float(vals.mean()) - saved["mean"]) <= 2e-5, f"{cname} L{L} mean mismatch"
            assert abs(float(vals.std(ddof=1)) - saved["std"]) <= 2e-5, f"{cname} L{L} std mismatch"
    for fr in ("frac_0.5", "frac_0.1", "frac_0.075"):
        d_s5 = h3["part3b_group_s5_nonsolvable"]["matrix_operads"]["k4_ortho"]["by_frac"][fr]
        vals = np.array(d_s5["raw_seed_unseen"], dtype=np.float64)
        assert len(vals) == 5
        assert abs(float(vals.mean()) - d_s5["unseen_acc"]["mean"]) <= 2e-5
        assert abs(float(vals.std(ddof=1)) - d_s5["unseen_acc"]["std"]) <= 2e-5
    r_d1 = h3["part3c_dyck1_bicyclic_stasheff"]["regimes"]["stasheff_2.0_nowarmup_trap"]
    for mk in ("L16_lf", "L32_bal", "L64_bal", "L128_bal"):
        vals = np.array([r[mk] for r in r_d1["seeds"]], dtype=np.float64)
        assert len(vals) == 5
        assert abs(float(vals.mean()) - r_d1["summary"][mk]["mean"]) <= 2e-5
    print("  [STATS PASS] Recomputed 5-seed means/stds across Hybrid 1C, S_5, and Dyck-1 match saved JSONs", flush=True)

    # 3. LIVE Replay — Hybrid 1, Hybrid 1B, and Hybrid 1C with non-vacuous accuracy assertions!
    bench_ar = LongRangeAssociativeRecallBenchmark(vocab_size=64, train_len=16, eval_lengths=(16, 32, 64, 128, 256), device=dev, seed=42)
    eval_h1 = {L: bench_ar.sample_batch(512, seq_len=L, seed=77000 + L) for L in (16, 32, 64, 128, 256)}
    eval_h1bc = {L: bench_ar.sample_batch(512, seq_len=L, seed=7000 + L) for L in (16, 32, 64, 128, 256)}
    probe_ar = eval_h1bc[16][0][:8].cpu()
    h4_src = (R2_DIR / "decoder_h4_nyquist.py").read_text(encoding="utf-8")

    # (name, hex, eval_batches, logged_eval_dict, strict_floor_dict_or_None, max_ceiling_for_saddle_or_None)
    h1_checks = [
        (
            "H4_Q4_ord2_StdRoPE_s2500",
            h1["saved_winner_genomes_hex"]["H4_Q4_ord2_StdRoPE_s2500"],
            eval_h1,
            h1["records"]["H4_Q4_ord2_StdRoPE_s2500"][0]["eval"],
            {"L16": 0.89, "L32": 0.80, "L64": 0.60, "L128": 0.38, "L256": 0.18},
            None,
        ),
        (
            "H4_Q4_ord2_NyquistPi_s2500",
            h1["saved_winner_genomes_hex"]["H4_Q4_ord2_NyquistPi_s2500"],
            eval_h1,
            h1["records"]["H4_Q4_ord2_NyquistPi_s2500"][0]["eval"],
            None,
            {"L16": 0.25, "L256": 0.05},  # Explicit step-0 Block-0 pure-parity saddle witness!
        ),
        (
            "H4_Q4_DecoupledNyquistPi_s2500",
            h1b["saved_genomes_hex"]["H4_Q4_DecoupledNyquistPi_s2500"],
            eval_h1bc,
            max(h1b["configs"]["H4_Q4_DecoupledNyquistPi_s2500"], key=lambda r: r["eval"]["L256"])["eval"],
            {"L16": 0.96, "L32": 0.88, "L64": 0.78, "L128": 0.58, "L256": 0.40},
            None,
        ),
        (
            "H4_Q4_ord1_NyquistPi_Curr_s2500",
            h1c["saved_genomes_hex"]["H4_Q4_ord1_NyquistPi_Curr_s2500"],
            eval_h1bc,
            max(h1c["configs"]["H4_Q4_ord1_NyquistPi_Curr_s2500"], key=lambda r: r["eval"]["L256"])["eval"],
            {"L16": 0.97, "L32": 0.90, "L64": 0.82, "L128": 0.64, "L256": 0.44},
            None,
        ),
        (
            "H4_Q4_ord2_NyquistPi_Curr_s2500",
            h1c["saved_genomes_hex"]["H4_Q4_ord2_NyquistPi_Curr_s2500"],
            eval_h1bc,
            max(h1c["configs"]["H4_Q4_ord2_NyquistPi_Curr_s2500"], key=lambda r: r["eval"]["L256"])["eval"],
            {"L16": 0.97, "L32": 0.90, "L64": 0.76, "L128": 0.60, "L256": 0.39},
            None,
        ),
    ]
    for cname, hx, ev_map, logged_ev, floors, saddle_ceil in h1_checks:
        gb = bytes.fromhex(hx)
        m_cpu = dec_h4.reconstruct(gb, device="cpu")
        rep = account_p2_model(
            method_name=f"live_replay_{cname}",
            task_name="long_range_ar_V64_L16_to_256",
            capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
            decoder_source=h4_src,
            genome_bytes=gb,
            reference_model=m_cpu,
            probe_inputs=probe_ar,
            compute_ledger=ComputeLedger(train_steps=2500, train_flops_est=1.0, search_candidates_evaluated=1, train_wall_sec=1.0),
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=160, constants_bits=len(gb) * 8 - 160),
            device="cpu",
            verify_subprocess=True,
        )
        assert rep.passed and rep.cross_process_deterministic, f"Live H1 replay failed: {rep.errors}"
        m_dev = dec_h4.reconstruct(gb, device=dev)
        m_dev.eval()
        accs_frac: dict[str, float] = {}
        accs_pct: dict[str, float] = {}
        with torch.no_grad():
            for L, (inp, tgt, msk) in ev_map.items():
                val = float((m_dev(inp)[msk].argmax(-1) == tgt[msk]).float().mean().item())
                accs_frac[f"L{L}"] = val
                accs_pct[f"L{L}"] = round(val * 100.0, 1)
                # Exact match to recorded JSON accuracy (tiny fp32 MPS tol)
                assert abs(val - logged_ev[f"L{L}"]) <= 0.004, (
                    f"{cname} L{L}: live {val:.5f} != logged {logged_ev[f'L{L}']:.5f}"
                )
        if floors is not None:
            for lk, fl_val in floors.items():
                assert accs_frac[lk] >= fl_val, (
                    f"{cname} {lk} accuracy {accs_frac[lk]:.4f} below required floor {fl_val:.4f}"
                )
            tag = "LIVE H1 PASS"
        else:
            assert saddle_ceil is not None
            for lk, ceil_val in saddle_ceil.items():
                assert accs_frac[lk] <= ceil_val, (
                    f"{cname} saddle witness {lk}={accs_frac[lk]:.4f} unexpectedly above {ceil_val:.4f}"
                )
            tag = "LIVE H1 SADDLE-WITNESS PASS"
        print(f"  [{tag:27s}] {cname:32s}: cod={rep.marginal_genome_coded_bits}b tot={rep.total_executable_bits}b | {accs_pct}", flush=True)

    # 4. LIVE Replay — Hybrid 2 (W_{2,m} 2-Unitary Cayley-Dirac Sheaf)
    sh_src = (R2_DIR / "decoder_sheaf_2unitary.py").read_text(encoding="utf-8")
    g_p = torch.Generator(device="cpu").manual_seed(777)
    probe_sh = torch.randn((8, 8 * 16), generator=g_p, dtype=torch.float32)
    for mname in ("sheaf_2unitary_mobius_curved_T1024", "sheaf_2unitary_mobius_untwisted_T1024"):
        gb = bytes.fromhex(h2["gmdl02_clean_room_accounting"][mname]["genome_bytes_hex"])
        m_cpu = dec_2u.reconstruct(gb, device="cpu")
        rep = account_p2_model(
            method_name=f"live_replay_{mname}",
            task_name="curved_mobius_sheaf_2unitary_T1024",
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=sh_src,
            genome_bytes=gb,
            reference_model=m_cpu,
            probe_inputs=probe_sh,
            compute_ledger=ComputeLedger(),
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=128, constants_bits=len(gb) * 8 - 128),
            device="cpu",
            verify_subprocess=True,
        )
        assert rep.passed and rep.cross_process_deterministic
        # Verify decoded edge maps are strictly 2-unitary and achieve exact 2.0000 b 1-hop stalk scrambling
        max_2u_err, min_1hop_ent = _check_2u_and_scrambling(m_cpu.Rs.detach().numpy())
        assert max_2u_err < 1e-5, f"{mname}: decoded 2-unitary error {max_2u_err}"
        assert min_1hop_ent >= 1.9999, f"{mname}: decoded 1-hop stalk entropy {min_1hop_ent} < 2.0"
        with torch.no_grad():
            y_cpu = m_cpu(probe_sh)
            e0 = probe_sh.pow(2).sum(-1)
            cpu_err = float((y_cpu.pow(2).sum(-1) / e0 - 1.0).abs().max().item())
            m_mps = dec_2u.reconstruct(gb, device=dev)
            y_mps = m_mps(probe_sh.to(dev)).cpu()
            sync_device(dev)
            mps_err = float((y_mps.pow(2).sum(-1) / e0 - 1.0).abs().max().item())
            cpu_mps_diff = float((y_cpu - y_mps).abs().max().item())
        assert cpu_err < 1e-5 and mps_err < 1e-5 and cpu_mps_diff < 1e-4
        # Verify spectral frustration gap directly from decoded coboundary dl
        dl_np = m_cpu.dl.detach().numpy().astype(np.float64)
        ev = np.linalg.eigvalsh(dl_np.T @ dl_np)
        lam_min, h0 = float(ev[0]), int(np.sum(ev < 1e-6))
        if "curved" in mname:
            assert h0 == 0 and lam_min > 0.2
        else:
            assert h0 == 1 and lam_min < 1e-6
        print(
            f"  [LIVE H2 PASS] {mname:38s}: cod={rep.marginal_genome_coded_bits}b | 2U_err={max_2u_err:.1e} 1hop={min_1hop_ent:.4f}b "
            f"| CPU_err={cpu_err:.2e} MPS_err={mps_err:.2e} | lam_min={lam_min:.4f} h0={h0}",
            flush=True,
        )

    # 5. LIVE Replay — Hybrid 3 (S_4 qmax=7, Non-Solvable S_5 qmax=7, Dyck-1 Stasheff int16)
    op_src = (STREAM_DIR / "decoder_operad_ca.py").read_text(encoding="utf-8")

    # 5a. S_4 k=4 qmax=7
    gb_s4 = bytes.fromhex(h3["part3a_group_s4_pareto"]["gmdl02_subprocess_verified_frontier"]["s4_k4_qmax7_seed0"]["genome_bytes_hex"])
    grp_s4 = load_group_task("s4", device="cpu", seed=42)
    m_s4 = dec_op.reconstruct(gb_s4, device="cpu")
    ev_s4 = grp_s4.evaluate(m_s4, use_pairs=True)
    rep_s4 = account_p2_model(
        method_name="live_replay_s4_k4_qmax7",
        task_name="group_s4_70_15_15",
        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
        decoder_source=op_src,
        genome_bytes=gb_s4,
        reference_model=m_s4,
        probe_inputs=grp_s4.test_pairs[:16],
        compute_ledger=ComputeLedger(train_steps=1200, train_flops_est=1.0, search_candidates_evaluated=1, train_wall_sec=1.0),
        marginal_breakdown=MarginalBitBreakdown(precision_bits=64, architecture_bits=80, constants_bits=len(gb_s4) * 8 - 144),
        device="cpu",
        verify_subprocess=True,
    )
    assert rep_s4.passed and rep_s4.cross_process_deterministic and ev_s4["test_unseen_acc"] >= 0.98
    print(f"  [LIVE H3a PASS] trained_s4_k4_qmax7            : cod={rep_s4.marginal_genome_coded_bits}b | unseen={ev_s4['test_unseen_acc']*100:.2f}%", flush=True)

    # 5b. Non-solvable S_5 k=4 frac=0.50 qmax=7
    gb_s5 = bytes.fromhex(h3["part3b_group_s5_nonsolvable"]["gmdl02_verified_s5_k4"]["s5_k4_frac50_qmax7"]["genome_bytes_hex"])
    perms = list(itertools.permutations(range(5)))
    p2i = {p: i for i, p in enumerate(perms)}
    pairs_s5 = torch.tensor([(i, j) for i in range(120) for j in range(120)], dtype=torch.long)
    ys_s5 = torch.tensor([p2i[tuple(perms[i][perms[j][x]] for x in range(5))] for i in range(120) for j in range(120)], dtype=torch.long)
    idx_s5 = torch.randperm(14400, generator=torch.Generator().manual_seed(1000))
    te_p5, te_y5 = pairs_s5[idx_s5[7200:]], ys_s5[idx_s5[7200:]]
    m_s5 = dec_op.reconstruct(gb_s5, device="cpu")
    with torch.no_grad():
        acc_s5 = float((m_s5(te_p5).argmax(-1) == te_y5).float().mean().item())
    rep_s5 = account_p2_model(
        method_name="live_replay_s5_k4_frac50_qmax7",
        task_name="group_s5_frac0.5",
        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
        decoder_source=op_src,
        genome_bytes=gb_s5,
        reference_model=m_s5,
        probe_inputs=te_p5[:16],
        compute_ledger=ComputeLedger(train_steps=900, train_flops_est=1.0, search_candidates_evaluated=1, train_wall_sec=1.0),
        marginal_breakdown=MarginalBitBreakdown(precision_bits=64, architecture_bits=80, constants_bits=len(gb_s5) * 8 - 144),
        device="cpu",
        verify_subprocess=True,
    )
    assert rep_s5.passed and rep_s5.cross_process_deterministic and acc_s5 == 1.0
    print(f"  [LIVE H3b PASS] trained_s5_k4_frac50_qmax7     : cod={rep_s5.marginal_genome_coded_bits}b | unseen={acc_s5*100:.2f}% (7,200/7,200 exact!)", flush=True)

    # 5c. Trained Dyck-1 Stasheff operad Mode 0 (262 trainable + 8 zero padding = 270 serialized params)
    gb_d1 = bytes.fromhex(h3["part3c_dyck1_bicyclic_stasheff"]["gmdl02_verified_dyck1_operad"]["genome_bytes_hex"])
    bench_d1 = DyckLanguageBenchmark(k_types=1, train_len=16, eval_lengths=(16, 32, 64, 128), max_depth=8, device="cpu")
    m_d1 = dec_op.reconstruct(gb_d1, device="cpu")
    d1_accs = {}
    with torch.no_grad():
        for L in (16, 32, 64, 128):
            ex, ey = bench_d1.sample_batch(512, seq_len=L, seed=5000 + L)
            d1_accs[f"L{L}"] = round(float((m_d1(ex).argmax(-1) == ey).float().mean().item()) * 100.0, 2)
    rep_d1 = account_p2_model(
        method_name="live_replay_dyck1_stasheff_int16",
        task_name="dyck1_L4_8_16_to_L128",
        capability=CapabilityTag.GENERATES_TRAINED_PARAMS,
        decoder_source=op_src,
        genome_bytes=gb_d1,
        reference_model=m_d1,
        probe_inputs=bench_d1.sample_batch(16, seq_len=16, seed=5016)[0],
        compute_ledger=ComputeLedger(train_steps=2400, train_flops_est=1.0, search_candidates_evaluated=1, train_wall_sec=1.0),
        marginal_breakdown=MarginalBitBreakdown(precision_bits=8, architecture_bits=96, constants_bits=len(gb_d1) * 8 - 104),
        device="cpu",
        verify_subprocess=True,
    )
    assert rep_d1.passed and rep_d1.cross_process_deterministic
    assert rep_d1.reconstructed_param_count == 270 and all(v == 100.0 for v in d1_accs.values())
    print(f"  [LIVE H3c PASS] trained_dyck1_stasheff_int16   : cod={rep_d1.marginal_genome_coded_bits}b params={rep_d1.reconstructed_param_count} | {d1_accs}", flush=True)

    print(f"\nALL ROUND 2 STREAM 4 LIVE CHECKS PASSED in {time.perf_counter() - t0:.2f} s.", flush=True)


if __name__ == "__main__":
    main()
