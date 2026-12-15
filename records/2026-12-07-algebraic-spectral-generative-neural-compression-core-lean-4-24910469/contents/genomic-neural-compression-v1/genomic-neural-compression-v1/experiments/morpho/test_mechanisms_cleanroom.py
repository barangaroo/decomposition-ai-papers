#!/usr/bin/env python3
"""End-to-end MPS zero-fallback + Gate G0-G3 clean-room subprocess verification
across ALL 4 mechanisms (H1, M1, H3, M4) and ALL 4 domains.
"""
from __future__ import annotations

import os
import sys
import time
from pathlib import Path

os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"
CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(CAMPAIGN_DIR))

import torch
import torch.nn.functional as F

from experiments.morpho.codec import retarget_genome_arch
from experiments.morpho.mechanisms import (
    JsrRgMeraModel,
    MitoticTuringModel,
    QuasiMorphoModel,
    TuringSpecOperatorModel,
    TuringSpecWeightModel,
)
from harness.bit_accounting import account_model, clean_room_reconstruct


def check_one(name: str, model: torch.nn.Module, probe: torch.Tensor, bw_s: int, bw_l: int, verify_sub: bool = True):
    dev = torch.device("mps")
    model = model.to(dev)
    probe_mps = probe.to(dev)

    # 1. Verify native MPS forward + backward (FP32 and QAT STE!)
    model.set_qat(None, None)
    out = model(probe_mps)
    loss = out.pow(2).mean()
    loss.backward()
    for p in model.parameters():
        if p.requires_grad:
            assert p.grad is not None and torch.isfinite(p.grad).all().item(), f"Bad grad in {name}"
    model.zero_grad(set_to_none=True)

    model.set_qat(bw_s, bw_l)
    with torch.no_grad():
        out_qat = model(probe_mps).cpu()

    # 2. Export & measure decode latency
    t0 = time.perf_counter()
    ref, gb, dec, bd = model.export_compressed(bw_shared=bw_s, bw_layer=bw_l)
    dec_ms = (time.perf_counter() - t0) * 1000.0

    # Verify QAT parity against clean-room decode
    with torch.no_grad():
        out_ref = ref(probe.cpu())
    qat_err = float((out_qat - out_ref).abs().max().item())

    # 3. Full G0-G3 clean-room accounting + cross-process determinism
    rep = account_model(
        method_name=name,
        task_name="cleanroom_selftest",
        decoder_source=dec,
        genome_bytes=gb,
        reference_model=ref,
        probe_inputs=probe.cpu(),
        n_search_trials=1,
        uses_prng_basis=False,
        parametric_breakdown=bd,
        device="cpu",
        atol=1e-6,
        weight_atol=1e-6,
        strict_decoder_audit=True,
        verify_subprocess=verify_sub,
    )
    assert rep.passed, f"Accounting FAILED for {name}: {rep.errors}"
    assert rep.max_weight_abs_err <= 1e-6
    assert rep.max_forward_abs_err <= 1e-6
    assert qat_err < 1e-4, f"QAT parity mismatch for {name}: {qat_err}"
    print(
        f"PASS {name:24s} | raw={rep.genome_raw_bits:5d}b | cod={rep.genome_coded_bits:5d}b | "
        f"dec={rep.decoder_code_bits:5d}b | tot={rep.total_executable_bits:5d}b | "
        f"qat_err={qat_err:.2e} | rt_err={rep.max_forward_abs_err:.1e} | det={rep.cross_process_deterministic} | {dec_ms:.1f}ms"
    )
    return gb, dec


def main():
    torch.manual_seed(0)
    mlp_spec = {"kind": "mlp", "dims": [784, 64, 10], "act": "relu", "flatten": True}
    cnn_spec = {"kind": "cnn2d", "in_ch": 1, "channels": [8, 16], "k": 3, "num_classes": 10, "pool_hw": 2}
    tf_spec = {"kind": "transformer", "vocab": 32, "d_model": 32, "n_heads": 4, "n_layers": 2, "d_ff": 64, "causal": True}

    x_img = torch.randn(4, 1, 28, 28)
    x_seq = torch.randint(0, 32, (4, 16))
    x_p1 = torch.randn(4, 1, 32)
    x_p2 = torch.randn(4, 1, 32, 32)

    # H1 across MLP, CNN, Transformer, Unfold
    gb_h1, dec_h1 = check_one("H1_mlp_C4", MitoticTuringModel(mlp_spec, C=4), x_img, 6, 4, verify_sub=True)
    check_one("H1_mlp_unfold_C4", MitoticTuringModel(mlp_spec, C=4, unfold_layers=True), x_img, 6, 4, verify_sub=False)
    check_one("H1_cnn2d_C4", MitoticTuringModel(cnn_spec, C=4), x_img, 6, 4, verify_sub=True)
    check_one("H1_tf_C4", MitoticTuringModel(tf_spec, C=4), x_seq, 6, 4, verify_sub=True)

    # M1 across MLP, CNN, Transformer
    check_one("M1_mlp_C4", JsrRgMeraModel(mlp_spec, C=4), x_img, 6, 4, verify_sub=True)
    check_one("M1_cnn2d_C4", JsrRgMeraModel(cnn_spec, C=4), x_img, 6, 4, verify_sub=False)
    check_one("M1_tf_C4", JsrRgMeraModel(tf_spec, C=4), x_seq, 6, 4, verify_sub=False)

    # H3 across MLP (index + continuum + global_shared), CNN, Transformer
    gb_h3, dec_h3 = check_one("H3_mlp_cont_K32", QuasiMorphoModel(mlp_spec, K=32, Kb=8, continuum_coords=True, mean_field=True), x_img, 8, 4, verify_sub=True)
    check_one("H3_mlp_idx_K32_frz", QuasiMorphoModel(mlp_spec, K=32, Kb=8, freeze_shared=True), x_img, 8, 4, verify_sub=False)
    check_one("H3_cnn2d_K32", QuasiMorphoModel(cnn_spec, K=32, Kb=8), x_img, 8, 4, verify_sub=True)
    check_one("H3_tf_K32", QuasiMorphoModel(tf_spec, K=32, Kb=8), x_seq, 8, 4, verify_sub=True)

    # M4 PDE 1D + 2D + Weights
    gb_m4_1d, dec_m4_pde = check_one("M4_op1d_h8_P2", TuringSpecOperatorModel(is_2d=False, n_layers=3, hidden_ch=8, n_pairs=2), x_p1, 8, 6, verify_sub=True)
    gb_m4_2d, _ = check_one("M4_op2d_h8_P2", TuringSpecOperatorModel(is_2d=True, n_layers=2, hidden_ch=8, n_pairs=2), x_p2, 8, 6, verify_sub=True)
    check_one("M4_weights_cnn2d", TuringSpecWeightModel(cnn_spec, n_pairs=3), x_img, 8, 6, verify_sub=False)

    # Verify zero-shot width unfolding (H=64 -> H=128) on H1 and H3
    wide_spec = {"kind": "mlp", "dims": [784, 128, 10], "act": "relu", "flatten": True}
    m_h1_wide, _ = clean_room_reconstruct(dec_h1, retarget_genome_arch(gb_h1, wide_spec), device="cpu")
    m_h3_wide, _ = clean_room_reconstruct(dec_h3, retarget_genome_arch(gb_h3, wide_spec), device="cpu")
    assert m_h1_wide(x_img).shape == (4, 10) and m_h3_wide(x_img).shape == (4, 10)
    print("PASS Zero-shot width unfolding (H=64 -> H=128) verified on H1 and H3!")

    # Verify zero-shot resolution transfer on M4 1D (32 -> 64 -> 128) and M4 2D (32 -> 64)
    m_1d, _ = clean_room_reconstruct(dec_m4_pde, gb_m4_1d, device="cpu")
    m_2d, _ = clean_room_reconstruct(dec_m4_pde, gb_m4_2d, device="cpu")
    for r in (32, 64, 128):
        y = m_1d(torch.randn(2, 1, r))
        assert y.shape == (2, 1, r) and torch.isfinite(y).all().item()
    for r in (32, 64):
        y = m_2d(torch.randn(2, 1, r, r))
        assert y.shape == (2, 1, r, r) and torch.isfinite(y).all().item()
    print("PASS Zero-shot resolution transfer (32->64->128 1D, 32->64 2D) verified on M4!")
    print("\nALL CLEAN-ROOM & MPS VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
