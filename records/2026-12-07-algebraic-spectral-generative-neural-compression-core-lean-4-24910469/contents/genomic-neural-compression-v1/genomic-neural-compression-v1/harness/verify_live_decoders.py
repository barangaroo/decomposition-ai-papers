#!/usr/bin/env python3
"""Stage 5 Live Clean-Room Decoder Verification Suite.

Constructs fresh valid compact genomes for ALL FOUR standalone <= 4,096 B
zero-PRNG winning decoders and executes live clean-room subprocess round-trip
verification (`verify_subprocess=True`, `PYTHONHASHSEED=0` vs `42`,
`max_weight_abs_err == 0.0`, `max_forward_abs_err == 0.0`) directly against
the exact decoder files on disk:

  1. `experiments/spectral/decoder_trackc.py` (MLP, CNN2D, RoPE Transformer, 1D/2D PDE)
  2. `experiments/morpho/decoder_h4.py` (75,328-param RoPE Transformer `tf64`, L=16/32/64)
  3. `experiments/morpho/decoder_m4_pde.py` (1D Burgers 32/64/128 & 2D RD 32/64)
  4. `experiments/morpho/decoder.py` (H3 Quasicrystal on CNN2D & MLP)
"""
from __future__ import annotations

import hashlib
import os
import sys
import time
from pathlib import Path
from typing import Any

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

CAMPAIGN_DIR = Path(__file__).resolve().parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import torch

from experiments.morpho.mechanisms import (
    QuasiMorphoModel,
    TuringSpecOperatorModel,
    WolpertMorphoModel,
)
from experiments.spectral.spectral_engines import M2WeilSubspaceNet
from harness.bit_accounting import (
    account_model,
    audit_decoder_source,
    clean_room_reconstruct,
)
from verify.test_bit_accounting_tamper import audit_decoder_ast


def _verify_one(
    label: str,
    disk_decoder_path: Path,
    ref_model: torch.nn.Module,
    genome_bytes: bytes,
    exported_decoder_src: str,
    breakdown: dict[str, int],
    probe: torch.Tensor,
    extra_probes: list[tuple[str, torch.Tensor]] | None = None,
    expected_params: int | None = None,
) -> dict[str, Any]:
    disk_bytes = disk_decoder_path.read_bytes()
    disk_src = disk_bytes.decode("utf-8")
    assert len(disk_bytes) <= 4096, f"{disk_decoder_path.name} exceeds 4,096 B: {len(disk_bytes)}"
    assert exported_decoder_src == disk_src, (
        f"Exported decoder source diverged from disk file {disk_decoder_path}"
    )

    # Dual independent AST audit on the exact disk source
    ba_ast = audit_decoder_source(disk_src)
    tamper_ast = audit_decoder_ast(disk_src)
    assert ba_ast["passed"], f"bit_accounting AST failed on {disk_decoder_path.name}: {ba_ast['violations']}"
    assert tamper_ast.passed, f"tamper AST failed on {disk_decoder_path.name}: {tamper_ast.violations}"

    t0 = time.perf_counter()
    rep = account_model(
        method_name=label,
        task_name=f"live_replay_{label}",
        decoder_source=disk_src,
        genome_bytes=genome_bytes,
        reference_model=ref_model.cpu(),
        probe_inputs=probe.cpu(),
        n_search_trials=1,
        uses_prng_basis=False,
        parametric_breakdown=breakdown,
        device="cpu",
        atol=1e-6,
        weight_atol=1e-6,
        strict_decoder_audit=True,
        verify_subprocess=True,
    )
    dt_ms = (time.perf_counter() - t0) * 1000.0

    assert rep.passed, f"account_model FAILED on {label}: {rep.errors}"
    assert rep.cross_process_deterministic is True, f"Cross-process determinism FAILED on {label}"
    assert rep.max_weight_abs_err == 0.0, f"Non-zero weight err on {label}: {rep.max_weight_abs_err}"
    assert rep.max_forward_abs_err == 0.0, f"Non-zero forward err on {label}: {rep.max_forward_abs_err}"
    assert not rep.uses_prng_basis, f"Unexpected PRNG flag on {label}"
    if expected_params is not None:
        assert rep.reference_param_count == expected_params, (
            f"Param count mismatch on {label}: {rep.reference_param_count} != {expected_params}"
        )

    # Verify zero-shot multi-length / multi-resolution forward parity via fresh clean-room decode
    if extra_probes:
        cr_model, _ = clean_room_reconstruct(disk_src, genome_bytes, device="cpu", strict_audit=True)
        cr_model.eval()
        ref_cpu = ref_model.cpu().eval()
        with torch.no_grad():
            for pname, xp in extra_probes:
                y_ref = ref_cpu(xp.cpu())
                y_cr = cr_model(xp.cpu())
                assert torch.isfinite(y_cr).all().item(), f"Non-finite output on {label}/{pname}"
                diff = float((y_ref - y_cr).abs().max().item())
                assert diff == 0.0, f"Extra probe {label}/{pname} mismatch: {diff}"

    sha = hashlib.sha256(disk_bytes).hexdigest()[:12]
    print(
        f"  [PASS] {label:22s} | dec={disk_decoder_path.name:18s} ({len(disk_bytes):4d} B, sha={sha}) | "
        f"params={rep.reference_param_count:7d} | gen={rep.genome_coded_bits:5d}b | "
        f"dec_c={rep.decoder_code_bits:5d}b | w_err={rep.max_weight_abs_err:.1e} f_err={rep.max_forward_abs_err:.1e} | "
        f"det={rep.cross_process_deterministic} | {dt_ms:6.1f}ms",
        flush=True,
    )
    return {
        "label": label,
        "decoder_file": str(disk_decoder_path.relative_to(CAMPAIGN_DIR)),
        "decoder_raw_bytes": len(disk_bytes),
        "params": rep.reference_param_count,
        "genome_coded_bits": rep.genome_coded_bits,
        "decoder_code_bits": rep.decoder_code_bits,
        "total_executable_bits": rep.total_executable_bits,
        "max_weight_abs_err": rep.max_weight_abs_err,
        "max_forward_abs_err": rep.max_forward_abs_err,
        "cross_process_deterministic": rep.cross_process_deterministic,
    }


def _perturb_params(model: torch.nn.Module, seed: int) -> None:
    """Apply deterministic non-zero parameter perturbation so serialized genomes are non-trivial."""
    g = torch.Generator(device="cpu").manual_seed(seed)
    with torch.no_grad():
        for p in model.parameters():
            if p.requires_grad:
                p.add_(torch.randn(p.shape, generator=g, dtype=p.dtype) * 0.25)


def main() -> None:
    print("=== Stage 5: Live Clean-Room Subprocess Replay of All 4 Standalone Winning Decoders ===", flush=True)
    results: list[dict[str, Any]] = []

    p_trackc = CAMPAIGN_DIR / "experiments" / "spectral" / "decoder_trackc.py"
    p_h4 = CAMPAIGN_DIR / "experiments" / "morpho" / "decoder_h4.py"
    p_m4 = CAMPAIGN_DIR / "experiments" / "morpho" / "decoder_m4_pde.py"
    p_h3 = CAMPAIGN_DIR / "experiments" / "morpho" / "decoder.py"

    # 1. Single universal 4,094 B decoder: experiments/spectral/decoder_trackc.py across ALL 4 domains
    torch.manual_seed(101)
    m_tc_mlp = M2WeilSubspaceNet(
        {"kind": "mlp", "dims": [784, 128, 64, 10], "act": "relu", "flatten": True},
        subspace_dim=512, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4,
    )
    _perturb_params(m_tc_mlp, 101)
    ref, gb, dec, bd = m_tc_mlp.export_compressed(bit_width=3, trackc=True)
    results.append(_verify_one("trackc_mlp_vision", p_trackc, ref, gb, dec, bd, torch.randn(4, 1, 28, 28), expected_params=109386))

    torch.manual_seed(102)
    m_tc_cnn = M2WeilSubspaceNet(
        {"kind": "cnn2d", "in_ch": 1, "channels": [8, 16], "k": 3, "num_classes": 10, "pool_hw": 2},
        subspace_dim=512, cauchy_on=True, cauchy_n=256, init_on=True, layer_gains_on=True, gain_bw=4,
    )
    _perturb_params(m_tc_cnn, 102)
    ref, gb, dec, bd = m_tc_cnn.export_compressed(bit_width=3, trackc=True)
    results.append(_verify_one("trackc_cnn2d_vision", p_trackc, ref, gb, dec, bd, torch.randn(4, 1, 28, 28), expected_params=1898))

    torch.manual_seed(103)
    m_tc_tf = M2WeilSubspaceNet(
        {"kind": "transformer", "vocab": 64, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": True},
        subspace_dim=512, cauchy_on=True, cauchy_n=256, init_on=False, layer_gains_on=True, gain_bw=4,
    )
    _perturb_params(m_tc_tf, 103)
    ref, gb, dec, bd = m_tc_tf.export_compressed(bit_width=4, trackc=True)
    results.append(_verify_one(
        "trackc_tf32_seq", p_trackc, ref, gb, dec, bd,
        torch.randint(0, 64, (4, 16)),
        extra_probes=[("L32", torch.randint(0, 64, (4, 32))), ("L64", torch.randint(0, 64, (4, 64)))],
        expected_params=21312,
    ))

    torch.manual_seed(104)
    m_tc_pde1 = M2WeilSubspaceNet(
        {"kind": "pde_spec1d", "channels": [1, 8, 8, 1], "n_poles": 4},
        subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=True, gain_bw=3,
    )
    _perturb_params(m_tc_pde1, 104)
    ref, gb, dec, bd = m_tc_pde1.export_compressed(bit_width=5, trackc=True)
    results.append(_verify_one(
        "trackc_pde_spec1d", p_trackc, ref, gb, dec, bd,
        torch.randn(4, 1, 32),
        extra_probes=[("N64", torch.randn(4, 1, 64)), ("N128", torch.randn(4, 1, 128))],
    ))

    torch.manual_seed(105)
    m_tc_pde2 = M2WeilSubspaceNet(
        {"kind": "pde_spec2d", "channels": [2, 6, 6, 2], "n_poles": 3},
        subspace_dim=128, cauchy_on=True, cauchy_n=64, init_on=False, layer_gains_on=False,
    )
    _perturb_params(m_tc_pde2, 105)
    ref, gb, dec, bd = m_tc_pde2.export_compressed(bit_width=5, trackc=True)
    results.append(_verify_one(
        "trackc_pde_spec2d", p_trackc, ref, gb, dec, bd,
        torch.randn(2, 2, 32, 32),
        extra_probes=[("N64", torch.randn(2, 2, 64, 64))],
    ))

    # 2. H4 Symplectic-Legendre Kronecker RoPE-Commutant Decoder: experiments/morpho/decoder_h4.py
    torch.manual_seed(201)
    tf64_spec = {"kind": "transformer", "vocab": 64, "d_model": 64, "n_heads": 4, "n_layers": 2, "d_ff": 128, "causal": True}
    m_h4 = WolpertMorphoModel(tf64_spec, Q_blk=4, order=2)
    _perturb_params(m_h4, 201)
    ref, gb, dec, bd = m_h4.export_compressed(bw_shared=8, bw_layer=4)
    results.append(_verify_one(
        "h4_tf64_seq", p_h4, ref, gb, dec, bd,
        torch.randint(0, 64, (4, 16)),
        extra_probes=[("L32", torch.randint(0, 64, (4, 32))), ("L64", torch.randint(0, 64, (4, 64)))],
        expected_params=75328,
    ))

    # 3. M4 Autonomous Unfolded Turing-SpecNet PDE Decoder: experiments/morpho/decoder_m4_pde.py
    torch.manual_seed(301)
    m_m4_1d = TuringSpecOperatorModel(is_2d=False, n_layers=4, hidden_ch=8, n_pairs=2, n_phases=1, high_prec_T=True)
    _perturb_params(m_m4_1d, 301)
    ref, gb, dec, bd = m_m4_1d.export_compressed(bw_shared=6, bw_layer=6)
    results.append(_verify_one(
        "m4_pde_1d_unfolded", p_m4, ref, gb, dec, bd,
        torch.randn(4, 1, 32),
        extra_probes=[("N64", torch.randn(4, 1, 64)), ("N128", torch.randn(4, 1, 128))],
    ))

    torch.manual_seed(302)
    m_m4_2d = TuringSpecOperatorModel(is_2d=True, n_layers=2, hidden_ch=6, n_pairs=2, coupled_J=True)
    _perturb_params(m_m4_2d, 302)
    ref, gb, dec, bd = m_m4_2d.export_compressed(bw_shared=8, bw_layer=6)
    results.append(_verify_one(
        "m4_pde_2d_rd", p_m4, ref, gb, dec, bd,
        torch.randn(2, 2, 32, 32),
        extra_probes=[("N64", torch.randn(2, 2, 64, 64))],
    ))

    # 4. H3 Quasicrystal Universal Decoder: experiments/morpho/decoder.py
    torch.manual_seed(401)
    cnn_m = {"kind": "cnn2d", "in_ch": 1, "k": 3, "num_classes": 10, "pool_hw": 2, "channels": [16, 32]}
    m_h3_cnn = QuasiMorphoModel(cnn_m, K=128, Kb=8, global_shared=True, freeze_shared=True)
    _perturb_params(m_h3_cnn, 401)
    ref, gb, dec, bd = m_h3_cnn.export_compressed(bw_shared=8, bw_layer=4)
    results.append(_verify_one("h3_cnn2d_m", p_h3, ref, gb, dec, bd, torch.randn(4, 1, 28, 28), expected_params=6090))

    torch.manual_seed(402)
    mlp_m = {"kind": "mlp", "dims": [784, 128, 64, 10], "act": "relu", "flatten": True}
    m_h3_mlp = QuasiMorphoModel(mlp_m, K=128, Kb=8, global_shared=True, freeze_shared=True)
    _perturb_params(m_h3_mlp, 402)
    ref, gb, dec, bd = m_h3_mlp.export_compressed(bw_shared=8, bw_layer=4)
    results.append(_verify_one("h3_mlp_m", p_h3, ref, gb, dec, bd, torch.randn(4, 1, 28, 28), expected_params=109386))

    assert len(results) == 10
    print(f"\nALL {len(results)}/{len(results)} LIVE CLEAN-ROOM SUBPROCESS DECODER REPLAYS PASSED (4/4 standalone <=4 KiB decoders, max_w=0.0, max_f=0.0).", flush=True)


if __name__ == "__main__":
    main()
