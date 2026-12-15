"""Compact binary genome codec (MGN1) + STE Quantization-Aware Training (QAT).

Matches the minimal unpacker `_up` / `_hd` in experiments/morpho/decoders.py
bit-for-bit across CPU and Apple M5 Max MPS.
"""
from __future__ import annotations

import struct
from typing import Any

import numpy as np
import torch


ARCH_KINDS = {
    "mlp": 0,
    "cnn2d": 1,
    "transformer": 2,
    "pde_conv1d": 3,
    "pde_conv2d": 4,
    "turing_op1d": 5,
    "turing_op2d": 6,
}

ACT_IDS = {"relu": 0, "gelu": 1, "tanh": 2, "silu": 3}


def arch_spec_to_header(arch_spec: dict[str, Any]) -> tuple[int, list[int]]:
    """Convert canonical arch_spec dict into (arch_kind_u8, list_of_u16)."""
    kind = arch_spec["kind"]
    ak = ARCH_KINDS[kind]
    if kind == "mlp":
        act_id = ACT_IDS[arch_spec.get("act", "relu")]
        flat = 1 if arch_spec.get("flatten", False) else 0
        vals = [act_id, flat] + [int(d) for d in arch_spec["dims"]]
    elif kind == "cnn2d":
        vals = [
            int(arch_spec["in_ch"]),
            int(arch_spec["k"]),
            int(arch_spec["num_classes"]),
            int(arch_spec.get("pool_hw", 2)),
        ] + [int(c) for c in arch_spec["channels"]]
    elif kind == "transformer":
        vals = [
            int(arch_spec["vocab"]),
            int(arch_spec["d_model"]),
            int(arch_spec["n_heads"]),
            int(arch_spec["n_layers"]),
            int(arch_spec["d_ff"]),
            1 if arch_spec.get("causal", True) else 0,
        ]
    elif kind in ("pde_conv1d", "pde_conv2d"):
        vals = [int(arch_spec["k"])] + [int(c) for c in arch_spec["channels"]]
    elif kind in ("turing_op1d", "turing_op2d"):
        vals = [
            int(arch_spec["n_layers"]),
            int(arch_spec["hidden_ch"]),
            int(arch_spec["n_pairs"]),
            ACT_IDS[arch_spec.get("act", "gelu")],
        ]
    else:
        raise ValueError(f"Unknown arch kind: {kind}")
    return ak, vals


def ste_quant_sym(x: torch.Tensor, bw: int) -> torch.Tensor:
    """Exact straight-through symmetric quantization matching pack_group() FP16 scale."""
    if bw <= 0:
        # Raw FP16 STE
        xq = x.to(torch.float16).to(torch.float32)
        return x + (xq - x).detach()
    if bw == 1:
        s = x.detach().abs().mean().clamp(min=1e-6).to(torch.float16).to(torch.float32).clamp(min=1e-6)
        xq = torch.where(x >= 0.0, s, -s)
        return x + (xq - x).detach()
    qmax = float((1 << (bw - 1)) - 1)
    amax = x.detach().abs().max().clamp(min=1e-6)
    s = (amax / qmax).to(torch.float16).to(torch.float32).clamp(min=1e-6)
    xq = torch.clamp(torch.round(x / s), -qmax, qmax) * s
    return x + (xq - x).detach()


def pack_group(tensor: torch.Tensor, bw: int) -> tuple[bytes, np.ndarray, int]:
    """Pack a 1D FP32 tensor with exact FP16 scale and big-endian bit-packing."""
    arr = tensor.detach().cpu().to(torch.float32).numpy().ravel()
    n = int(arr.size)
    if n > 65535:
        raise ValueError(f"Group size {n} exceeds uint16 header limit 65535")
    if bw == 0:
        f16 = arr.astype("<f2")
        payload = struct.pack("<BH", 0, n) + f16.tobytes()
        return payload, f16.astype(np.float32), n * 16
    if not (1 <= bw <= 16):
        raise ValueError(f"Unsupported bit-width {bw}")
    if bw == 1:
        sc_f16 = np.float16(max(float(np.mean(np.abs(arr))) if n > 0 else 1e-6, 1e-6))
        sc = float(sc_f16)
        u = (arr >= 0.0).astype(np.uint64)
        deq = np.where(u > 0, 1.0, -1.0).astype(np.float32) * sc
    else:
        qmax = (1 << (bw - 1)) - 1
        amax = float(np.max(np.abs(arr))) if n > 0 else 0.0
        sc_f16 = np.float16(max(amax / float(qmax), 1e-6))
        sc = float(sc_f16)
        q = np.clip(np.rint(arr / sc), -qmax, qmax).astype(np.int64)
        u = (q + qmax).astype(np.uint64)
        deq = (q.astype(np.float32) * sc).astype(np.float32)

    shifts = np.arange(bw, dtype=np.uint64)
    bits = ((u[:, None] >> shifts[None, :]) & 1).astype(np.uint8).ravel()
    packed = np.packbits(bits, bitorder="big").tobytes()
    header = struct.pack("<BH", bw, n) + np.array([sc_f16], dtype="<f2").tobytes()
    return header + packed, deq, 16 + n * bw


def pack_genome(
    arch_spec: dict[str, Any],
    mech_id: int,
    mech_flags: int,
    meta_u8: list[int],
    groups: list[tuple[torch.Tensor, int]],
) -> tuple[bytes, dict[str, int]]:
    """Serialize complete MGN1 self-contained binary genome."""
    ak, arch_u16 = arch_spec_to_header(arch_spec)
    hdr = struct.pack("<4s6B", b"MGN1", ak, int(mech_id), int(mech_flags), len(arch_u16), len(meta_u8), len(groups))
    arch_bytes = struct.pack(f"<{len(arch_u16)}H", *arch_u16)
    meta_bytes = struct.pack(f"<{len(meta_u8)}B", *meta_u8) if meta_u8 else b""
    chunks = [hdr, arch_bytes, meta_bytes]
    breakdown: dict[str, int] = {
        "header_bits": (len(hdr) + len(arch_bytes) + len(meta_bytes)) * 8,
    }
    for idx, (t, bw) in enumerate(groups):
        gbytes, _deq, pbits = pack_group(t, bw)
        chunks.append(gbytes)
        breakdown[f"group{idx}_bits"] = pbits
        breakdown[f"group{idx}_params"] = int(t.numel())
    return b"".join(chunks), breakdown


def retarget_genome_arch(genome_bytes: bytes, new_arch_spec: dict[str, Any]) -> bytes:
    """Zero-shot width/architecture unfolding: swap ONLY the arch u16 header (0 extra payload bits!)."""
    b = bytes(genome_bytes)
    assert b[:4] == b"MGN1"
    ak_old, me, fl, na_old, nm, ng = struct.unpack("<6B", b[4:10])
    rest = b[10 + 2 * na_old :]
    ak_new, av_new = arch_spec_to_header(new_arch_spec)
    hdr = struct.pack("<4s6B", b"MGN1", ak_new, me, fl, len(av_new), nm, ng)
    arch_bytes = struct.pack(f"<{len(av_new)}H", *av_new)
    return hdr + arch_bytes + rest
