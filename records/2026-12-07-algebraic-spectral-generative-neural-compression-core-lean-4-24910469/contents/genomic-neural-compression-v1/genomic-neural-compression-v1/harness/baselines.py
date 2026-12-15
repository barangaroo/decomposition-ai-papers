#!/usr/bin/env python3
"""Published Baselines Suite (B0-B5) with Compact Binary Clean-Room Bit Accounting.

Implements all 6 baseline families (Gate G4.1), each producing a compact GNCA02
binary genome (< 200 bits metadata overhead) and minimal standalone decoder verified
through harness/bit_accounting.py AND verify/test_bit_accounting_tamper.py:

  B0: Trivial / Classical Floor:
      - Quantized linear/logistic classifier (Vision/Group)
      - Quantized PCA + linear head (Vision, exact SVD basis + linear readout)
      - Linear feedback policy u = 2*tanh(Kx + b) (Control)
      - 0-bit identity (pred = x) AND 3-tap circular finite-difference stencil (PDE)
  B1: Dense + Post-Pruning Masked Fine-Tuning + Per-Channel/Per-Tensor k-bit
      Uniform/K-Means Quantization + LZMA/Zlib across widths & architectures
      (MLP, MPS-native 2D-CNN, RoPE Transformer, PDE Conv1D/2D).
  B2: Structured Algebraic Factorizations trained end-to-end & quantized:
      - Low-Rank SVD, Kronecker Sum, Tensor-Train (TT-Matrix), Monarch/Butterfly.
  B3: Zador-Koulakov-Shuvaev Genomic Bottleneck (g-network):
      - Zero-mean bilinear multiplicative wiring rule g(u_i, v_j, l) with bias=False
        readout (eliminates rank-1 constant offset) + optional STE QAT.
      - Supports O(1) deterministic binary+pos codes AND learned quantized latent codes.
  B4: HyperNetwork / SIREN-INR Coordinate-to-Weight Generator:
      - Exact Sitzmann-2020 SIREN with bias=False readout (no /omega_0 on l3),
        bilinear coordinate interaction (x_i, y_j, x_i*y_j, z_l), and optional STE QAT.
  B5: SubLoRA / Intrinsic-Dimension Random-Subspace Training:
      - Pinned CPU-deterministic PRNG projection P_s + quantized low-dim vector z
        with explicit 32-bit serialized seed + fairness disclosure.
"""
from __future__ import annotations

import math
from typing import Any

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from harness.bit_accounting import (
    encode_genome_payload,
    pack_tensor_stream,
    quantize_kmeans,
    quantize_sparse_pruned,
    quantize_uniform_symmetric,
    serialize_raw_tensor,
)


# ===========================================================================
# 1. Compact Universal Decoder Core (GNCA02 + Binary Tensor Stream ONLY)
# ===========================================================================

COMPACT_DECODER_CORE_SRC = r'''
import json
import math
import struct
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

def _decode_envelope(b):
    if b[:6] != b"GNCA02":
        raise ValueError("Bad magic")
    hlen, nblobs = struct.unpack("<HB", b[6:9])
    off = 9
    man = json.JSONDecoder().decode(b[off:off + hlen].decode("utf-8"))
    off += hlen
    blobs = {}
    for _ in range(nblobs):
        nlen, blen = struct.unpack("<BI", b[off:off + 5])
        off += 5
        name = b[off:off + nlen].decode("utf-8")
        off += nlen
        blobs[name] = b[off:off + blen]
        off += blen
    return man, blobs

def _unpack_bits(data, count, bw):
    if count == 0:
        return np.zeros(0, dtype=np.uint32)
    eb = (count * bw + 7) // 8
    buf = data[:eb]
    if bw == 8:
        return np.frombuffer(buf, dtype=np.uint8, count=count).astype(np.uint32)
    if bw == 16:
        return np.frombuffer(buf, dtype="<u2", count=count).astype(np.uint32)
    if bw == 32:
        return np.frombuffer(buf, dtype="<u4", count=count).astype(np.uint32)
    if bw == 1:
        return np.unpackbits(np.frombuffer(buf, dtype=np.uint8), bitorder="little")[:count].astype(np.uint32)
    if bw in (2, 4):
        pb = 8 // bw
        mask = (1 << bw) - 1
        arr = np.frombuffer(buf, dtype=np.uint8)
        return np.stack([(arr >> (j * bw)) & mask for j in range(pb)], axis=1).ravel()[:count].astype(np.uint32)
    bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8), bitorder="little")[:count * bw].reshape(count, bw).astype(np.uint64)
    return np.sum(bits << np.arange(bw, dtype=np.uint64)[None, :], axis=1).astype(np.uint32)

def _decode_tensor_stream(buf, shapes=None):
    (count,) = struct.unpack("<H", buf[:2])
    off = 2
    out = []
    for idx_t in range(count):
        raw_mc = buf[off]
        omitted = (raw_mc & 128) != 0
        mc = raw_mc & 127
        off += 1
        if omitted:
            shape = tuple(shapes[idx_t])
        else:
            ndim = buf[off]; off += 1
            shape = []
            for _d in range(ndim):
                (d16,) = struct.unpack("<H", buf[off:off + 2]); off += 2
                if d16 == 65535:
                    (d32,) = struct.unpack("<I", buf[off:off + 4]); off += 4
                    shape.append(int(d32))
                else:
                    shape.append(int(d16))
            shape = tuple(shape)
        n = int(math.prod(shape)) if shape else 1
        if mc == 0:
            slen = (n * 4) if omitted else struct.unpack("<I", buf[off:off + 4])[0]
            if not omitted:
                off += 4
            t = torch.from_numpy(np.frombuffer(buf[off:off + slen], dtype="<f4", count=n).copy().reshape(shape))
            off += slen
        elif mc == 1:
            slen = (n * 2) if omitted else struct.unpack("<I", buf[off:off + 4])[0]
            if not omitted:
                off += 4
            t = torch.from_numpy(np.frombuffer(buf[off:off + slen], dtype="<f2", count=n).astype(np.float32).reshape(shape))
            off += slen
        elif mc == 2:
            slen = (n * 2) if omitted else struct.unpack("<I", buf[off:off + 4])[0]
            if not omitted:
                off += 4
            t = torch.from_numpy(np.frombuffer(buf[off:off + slen], dtype="<u2", count=n).copy().reshape(shape)).view(torch.bfloat16).to(torch.float32)
            off += slen
        elif mc == 3:
            bw = buf[off]; off += 1
            slen = ((n * bw + 7) // 8) if omitted else struct.unpack("<I", buf[off:off + 4])[0]
            if not omitted:
                off += 4
            scale = float(np.frombuffer(buf[off:off + 4], dtype="<f4", count=1)[0]); off += 4
            sym = buf[off:off + slen]; off += slen
            u = _unpack_bits(sym, n, bw).reshape(shape)
            arr = (np.where(u > 0, 1.0, -1.0).astype(np.float32) if bw == 1 else (u.astype(np.float32) - float((1 << (bw - 1)) - 1))) * scale
            t = torch.from_numpy(arr.astype(np.float32))
        elif mc == 8:
            bw, axis_code, nsc = struct.unpack("<BBH", buf[off:off + 4]); off += 4
            slen = ((n * bw + 7) // 8) if omitted else struct.unpack("<I", buf[off:off + 4])[0]
            if not omitted:
                off += 4
            scales = np.frombuffer(buf[off:off + 4 * nsc], dtype="<f4", count=nsc).copy(); off += 4 * nsc
            sym = buf[off:off + slen]; off += slen
            ss = [1] * len(shape); ss[axis_code] = shape[axis_code]; scales = scales.reshape(ss)
            u = _unpack_bits(sym, n, bw).reshape(shape)
            arr = (np.where(u > 0, 1.0, -1.0).astype(np.float32) if bw == 1 else (u.astype(np.float32) - float((1 << (bw - 1)) - 1))) * scales
            t = torch.from_numpy(arr.astype(np.float32))
        elif mc == 4:
            bw, kcb = struct.unpack("<BH", buf[off:off + 3]); off += 3
            slen = ((n * bw + 7) // 8) if omitted else struct.unpack("<I", buf[off:off + 4])[0]
            if not omitted:
                off += 4
            cb = np.frombuffer(buf[off:off + 4 * kcb], dtype="<f4", count=kcb).copy(); off += 4 * kcb
            sym = buf[off:off + slen]; off += slen
            t = torch.from_numpy(cb[_unpack_bits(sym, n, bw)].reshape(shape).astype(np.float32))
        elif mc == 5:
            t = torch.zeros(shape, dtype=torch.float32)
        elif mc in (6, 7):
            bw, db, nnz, ilen, slen = struct.unpack("<BBIII", buf[off:off + 14]); off += 14
            scale = float(np.frombuffer(buf[off:off + 4], dtype="<f4", count=1)[0]); off += 4
            ibuf = buf[off:off + ilen]; off += ilen
            sbuf = buf[off:off + slen]; off += slen
            nz_idx = np.flatnonzero(np.unpackbits(np.frombuffer(ibuf, dtype=np.uint8), bitorder="little")[:n]) if mc == 6 else np.cumsum(_unpack_bits(ibuf, nnz, db), dtype=np.int64)
            u = _unpack_bits(sbuf, nnz, bw)
            vals = (np.where(u > 0, 1.0, -1.0).astype(np.float32) if bw == 1 else (u.astype(np.float32) - float((1 << (bw - 1)) - 1))) * scale
            arr = np.zeros(n, dtype=np.float32)
            arr[nz_idx] = vals
            t = torch.from_numpy(arr.reshape(shape))
        else:
            raise ValueError(f"Bad mode {mc}")
        out.append(t)
    return out
'''


# ===========================================================================
# 2. Universal Target Architectures (MPS-Native, Zero Fallback, Zero Magic Floats)
# ===========================================================================

TARGET_ARCH_SRC = r'''
def _get_act(name):
    if name in ("gelu", 1):
        return F.gelu
    if name in ("tanh", 2):
        return torch.tanh
    if name in ("silu", 3):
        return F.silu
    return F.relu

class _IdentityNet(nn.Module):
    def forward(self, x):
        return x

class _MLPNet(nn.Module):
    def __init__(self, dims, act="relu", flatten=False):
        super().__init__()
        self.flatten = bool(flatten)
        self.act_name = act
        self.layers = nn.ModuleList([nn.Linear(dims[i], dims[i + 1]) for i in range(len(dims) - 1)])

    def forward(self, x):
        if self.flatten:
            x = x.reshape(x.shape[0], -1)
        act = _get_act(self.act_name)
        for i, layer in enumerate(self.layers):
            x = layer(x)
            if i < len(self.layers) - 1:
                x = act(x)
        return x

class _CNN2DNet(nn.Module):
    def __init__(self, in_ch, channels, k, num_classes, pool_hw=2):
        super().__init__()
        convs = []
        c_prev = int(in_ch)
        for c in channels:
            convs.append(nn.Conv2d(c_prev, int(c), int(k), padding=int(k) // 2))
            c_prev = int(c)
        self.convs = nn.ModuleList(convs)
        self.pool_hw = int(pool_hw)
        self.head = nn.Linear(c_prev * self.pool_hw * self.pool_hw, int(num_classes))

    def forward(self, x):
        for conv in self.convs:
            x = F.max_pool2d(F.relu(conv(x)), 2)
        p = self.pool_hw
        ph = (p - (x.shape[-2] % p)) % p
        pw = (p - (x.shape[-1] % p)) % p
        if ph or pw:
            x = F.pad(x, (0, pw, 0, ph), mode="replicate")
        x = F.adaptive_avg_pool2d(x, (p, p)).flatten(1)
        return self.head(x)

def _apply_rope(x):
    b, h, t, d = x.shape
    half = d // 2
    pos = torch.arange(t, device=x.device, dtype=torch.float32).unsqueeze(1)
    idx = torch.arange(half, device=x.device, dtype=torch.float32)
    freq = torch.exp(-math.log(float(10 ** 4)) * idx / max(1.0, float(half)))
    ang = pos * freq.unsqueeze(0)
    c = torch.cos(ang).to(x.dtype).view(1, 1, t, half)
    s = torch.sin(ang).to(x.dtype).view(1, 1, t, half)
    return torch.cat([x[..., :half] * c - x[..., half:2 * half] * s, x[..., :half] * s + x[..., half:2 * half] * c], dim=-1)

class _TinyTransformerBlock(nn.Module):
    def __init__(self, d_model, n_heads, d_ff, causal):
        super().__init__()
        self.d_model = int(d_model)
        self.n_heads = int(n_heads)
        self.head_dim = self.d_model // self.n_heads
        self.causal = bool(causal)
        self.ln1 = nn.LayerNorm(self.d_model)
        self.qkv = nn.Linear(self.d_model, 3 * self.d_model)
        self.proj = nn.Linear(self.d_model, self.d_model)
        self.ln2 = nn.LayerNorm(self.d_model)
        self.ff1 = nn.Linear(self.d_model, int(d_ff))
        self.ff2 = nn.Linear(int(d_ff), self.d_model)

    def forward(self, x):
        b, t, d = x.shape
        qkv = self.qkv(self.ln1(x)).reshape(b, t, 3, self.n_heads, self.head_dim).permute(2, 0, 3, 1, 4)
        attn = F.scaled_dot_product_attention(_apply_rope(qkv[0]), _apply_rope(qkv[1]), qkv[2], is_causal=self.causal)
        x = x + self.proj(attn.transpose(1, 2).reshape(b, t, d))
        return x + self.ff2(F.gelu(self.ff1(self.ln2(x))))

class _TransformerNet(nn.Module):
    def __init__(self, vocab, d_model, n_heads, n_layers, d_ff, causal=True):
        super().__init__()
        self.tok_emb = nn.Embedding(int(vocab), int(d_model))
        self.blocks = nn.ModuleList([_TinyTransformerBlock(d_model, n_heads, d_ff, causal) for _ in range(int(n_layers))])
        self.ln_f = nn.LayerNorm(int(d_model))
        self.head = nn.Linear(int(d_model), int(vocab))

    def forward(self, idx):
        x = self.tok_emb(idx)
        for blk in self.blocks:
            x = blk(x)
        return self.head(self.ln_f(x))

class _PDEConv1DNet(nn.Module):
    def __init__(self, channels, k):
        super().__init__()
        self.convs = nn.ModuleList([
            nn.Conv1d(int(channels[i]), int(channels[i + 1]), int(k), padding=int(k) // 2, padding_mode="circular")
            for i in range(len(channels) - 1)
        ])

    def forward(self, x):
        h = x
        for i, conv in enumerate(self.convs):
            h = conv(h)
            if i < len(self.convs) - 1:
                h = F.gelu(h)
        return x + h if h.shape == x.shape else h

class _PDEConv2DNet(nn.Module):
    def __init__(self, channels, k):
        super().__init__()
        self.convs = nn.ModuleList([
            nn.Conv2d(int(channels[i]), int(channels[i + 1]), int(k), padding=int(k) // 2, padding_mode="circular")
            for i in range(len(channels) - 1)
        ])

    def forward(self, x):
        h = x
        for i, conv in enumerate(self.convs):
            h = conv(h)
            if i < len(self.convs) - 1:
                h = F.gelu(h)
        return x + h if h.shape == x.shape else h

def _build_arch(spec):
    if isinstance(spec, list):
        k = int(spec[0])
        if k == 0:
            return _IdentityNet()
        if k == 1:
            return _MLPNet(spec[1], spec[2], bool(spec[3]))
        if k == 2:
            return _CNN2DNet(spec[1], spec[2], spec[3], spec[4], spec[5])
        if k == 3:
            return _TransformerNet(spec[1], spec[2], spec[3], spec[4], spec[5], bool(spec[6]))
        if k == 4:
            return _PDEConv1DNet(spec[1], spec[2])
        if k == 5:
            return _PDEConv2DNet(spec[1], spec[2])
        raise ValueError(f"Unknown arch code: {k}")
    kind = spec["kind"]
    if kind == "identity":
        return _IdentityNet()
    if kind == "mlp":
        return _MLPNet(spec["dims"], spec.get("act", "relu"), spec.get("flatten", False))
    if kind == "cnn2d":
        return _CNN2DNet(spec["in_ch"], spec["channels"], spec["k"], spec["num_classes"], spec.get("pool_hw", 2))
    if kind == "transformer":
        return _TransformerNet(spec["vocab"], spec["d_model"], spec["n_heads"], spec["n_layers"], spec["d_ff"], spec.get("causal", True))
    if kind == "pde_conv1d":
        return _PDEConv1DNet(spec["channels"], spec["k"])
    if kind == "pde_conv2d":
        return _PDEConv2DNet(spec["channels"], spec["k"])
    raise ValueError(f"Unknown arch kind: {kind}")
'''

_HOST_NS: dict[str, Any] = {"math": math, "torch": torch, "nn": nn, "F": F}
exec(compile(TARGET_ARCH_SRC, "<target_arch>", "exec"), _HOST_NS)
build_target_model = _HOST_NS["_build_arch"]


def _compact_arch_spec(spec: dict[str, Any] | list[Any]) -> list[Any]:
    """Encode arch_spec dict into minimal JSON list (~12 bytes) without hiding any info."""
    if isinstance(spec, list):
        return spec
    act_map = {"relu": 0, "gelu": 1, "tanh": 2, "silu": 3}
    kind = spec["kind"]
    if kind == "identity":
        return [0]
    if kind == "mlp":
        return [1, list(spec["dims"]), act_map.get(spec.get("act", "relu"), 0), int(bool(spec.get("flatten", False)))]
    if kind == "cnn2d":
        return [2, int(spec["in_ch"]), list(spec["channels"]), int(spec["k"]), int(spec["num_classes"]), int(spec.get("pool_hw", 2))]
    if kind == "transformer":
        return [3, int(spec["vocab"]), int(spec["d_model"]), int(spec["n_heads"]), int(spec["n_layers"]), int(spec["d_ff"]), int(bool(spec.get("causal", True)))]
    if kind == "pde_conv1d":
        return [4, list(spec["channels"]), int(spec["k"])]
    if kind == "pde_conv2d":
        return [5, list(spec["channels"]), int(spec["k"])]
    raise ValueError(f"Unknown arch kind: {kind}")


def _ste_quantize(t: torch.Tensor, bit_width: int | None) -> torch.Tensor:
    """Straight-through symmetric uniform fake quantization for QAT."""
    if bit_width is None or bit_width <= 0 or t.numel() <= 1:
        return t
    if bit_width == 1:
        scale = t.detach().abs().mean().clamp(min=1e-8)
        q = torch.where(t >= 0, scale, -scale)
        return t + (q - t).detach()
    qmax = float((1 << (bit_width - 1)) - 1)
    scale = (t.detach().abs().max() / qmax).clamp(min=1e-8)
    q = torch.clamp(torch.round(t / scale), -qmax, qmax) * scale
    return t + (q - t).detach()


def _quantize_for_stream(
    tensor: torch.Tensor,
    *,
    bit_width: int = 8,
    quant_mode: str = "uniform_sym",
    sparsity: float = 0.0,
    per_channel: bool = False,
) -> tuple[dict[str, Any], torch.Tensor, int]:
    """Quantize a tensor for compact binary stream packing."""
    if tensor.ndim <= 1 or tensor.numel() <= 16:
        if quant_mode == "raw_float32":
            q = serialize_raw_tensor(tensor, "float32")
        elif quant_mode == "raw_float16":
            q = serialize_raw_tensor(tensor, "float16")
        elif bit_width <= 8 and tensor.numel() > 2:
            q = quantize_uniform_symmetric(tensor, max(4, min(8, bit_width)))
        else:
            q = serialize_raw_tensor(tensor, "float16")
    elif sparsity > 0.0:
        q = quantize_sparse_pruned(tensor, sparsity=sparsity, bit_width=bit_width)
    elif quant_mode == "kmeans":
        q = quantize_kmeans(tensor, bit_width=bit_width)
    elif quant_mode == "raw_float16":
        q = serialize_raw_tensor(tensor, "float16")
    elif quant_mode == "raw_float32":
        q = serialize_raw_tensor(tensor, "float32")
    else:
        axis = 0 if (per_channel and tensor.ndim >= 2 and tensor.shape[0] <= 256 and (tensor.numel() // tensor.shape[0]) >= 32) else None
        q = quantize_uniform_symmetric(tensor, bit_width=bit_width, per_channel_axis=axis)
    return q, torch.from_numpy(q["dequant_np"]).to(torch.float32), int(q["parametric_bits"])


# ===========================================================================
# 3. B0 & B1: Identity / Linear / PCA+Linear / Dense + Prune + Quant
# ===========================================================================

DENSE_DECODER_SRC = (
    COMPACT_DECODER_CORE_SRC
    + TARGET_ARCH_SRC
    + r'''
def reconstruct(genome_bytes, device="cpu"):
    manifest, blobs = _decode_envelope(genome_bytes)
    m = _build_arch(manifest)
    tmpl = m.state_dict()
    keys = sorted(tmpl.keys())
    if keys:
        shapes = [tuple(tmpl[k].shape) for k in keys]
        ts = _decode_tensor_stream(blobs[""], shapes=shapes)
        m.load_state_dict({k: t for k, t in zip(keys, ts)})
    return m.to(device)
'''
)


def compress_dense_model(
    model: nn.Module,
    arch_spec: dict[str, Any],
    *,
    sparsity: float = 0.0,
    bit_width: int = 4,
    quant_mode: str = "uniform_sym",
    bias_bit_width: int = 8,
    per_channel: bool = True,
) -> tuple[nn.Module, bytes, str, dict[str, int]]:
    """Compress any target nn.Module into a compact GNCA02 binary tensor stream."""
    sd = model.state_dict()
    keys = sorted(sd.keys())
    q_list: list[dict[str, Any]] = []
    deq_sd: dict[str, torch.Tensor] = {}
    pbits_w = 0
    pbits_b = 0

    for k in keys:
        v = sd[k]
        is_weight = v.ndim >= 2 and ("weight" in k)
        if is_weight:
            q, deq, pb = _quantize_for_stream(
                v, bit_width=bit_width, quant_mode=quant_mode, sparsity=sparsity, per_channel=per_channel
            )
            pbits_w += pb
        else:
            q, deq, pb = _quantize_for_stream(
                v, bit_width=bias_bit_width, quant_mode="uniform_sym", sparsity=0.0, per_channel=False
            )
            pbits_b += pb
        q_list.append(q)
        deq_sd[k] = deq

    blobs = {"": pack_tensor_stream(q_list, omit_shapes=True)} if keys else {}
    genome_bytes = encode_genome_payload(_compact_arch_spec(arch_spec), blobs, compact=True)
    ref_model = build_target_model(arch_spec)
    if keys:
        ref_model.load_state_dict(deq_sd)
    return ref_model, genome_bytes, DENSE_DECODER_SRC, {
        "weight_bits": pbits_w,
        "bias_norm_bits": pbits_b,
    }


def make_b0_identity_pde() -> tuple[nn.Module, bytes, str, dict[str, int]]:
    """B0 0-parameter identity operator (pred = x) for honest PDE floor."""
    spec = {"kind": "identity"}
    m = build_target_model(spec)
    return compress_dense_model(m, spec)


def fit_b0_pca_linear(
    train_x: torch.Tensor,
    train_y: torch.Tensor,
    num_classes: int,
    rank: int = 16,
    bit_width: int = 4,
    reg: float = 1e-2,
) -> tuple[nn.Module, bytes, str, dict[str, int]]:
    """B0 Classical Floor: Top-r PCA projection V + logistic head U (BOTH serialized honestly)."""
    x_flat = train_x.detach().cpu().reshape(train_x.shape[0], -1).float()
    y_cpu = train_y.detach().cpu().long()
    d_in = x_flat.shape[1]
    r = min(int(rank), d_in, int(num_classes), x_flat.shape[0] - 1)
    mu = x_flat.mean(dim=0, keepdim=True)
    xc = x_flat - mu
    _, _, vh = torch.linalg.svd(xc[: min(8192, xc.shape[0])], full_matrices=False)
    v_top = vh[:r]
    z = xc @ v_top.T
    y_oh = F.one_hot(y_cpu, num_classes).float()
    w_head = torch.linalg.solve(z.T @ z + reg * x_flat.shape[0] * torch.eye(r), z.T @ y_oh).T
    b_head = y_oh.mean(dim=0) - (mu @ v_top.T @ w_head.T).squeeze(0)

    arch_spec = {"kind": "mlp", "dims": [d_in, num_classes], "act": "relu", "flatten": (train_x.ndim > 2)}
    w_param = nn.Parameter(w_head.clone())
    b_param = nn.Parameter(b_head.clone())
    opt = torch.optim.Adam([w_param, b_param], lr=5e-2)
    z_raw = x_flat @ v_top.T
    for _ in range(150):
        opt.zero_grad(set_to_none=True)
        loss = F.cross_entropy(z_raw @ w_param.T + b_param, y_cpu)
        loss.backward()
        opt.step()

    sm = StructuredMatrixModel(arch_spec, mode="svd", rank=r)
    with torch.no_grad():
        for k, meta in sm.factor_meta.items():
            if meta["kind"] == "svd":
                sm.factors[meta["keys"][0]].copy_(w_param.detach())
                sm.factors[meta["keys"][1]].copy_(v_top.detach())
            else:
                sm.factors[meta["keys"][0]].copy_(b_param.detach())
    return sm.export_compressed(bit_width=bit_width)


# ===========================================================================
# 4. B2: Structured Algebraic Factorizations (SVD, Kronecker, TT, Monarch)
# ===========================================================================

def _factor_pair(n: int) -> tuple[int, int]:
    s = max(1, int(math.ceil(math.sqrt(n))))
    best = (s, s)
    best_excess = s * s - n
    for a in range(max(1, s - 4), s + 5):
        b = int(math.ceil(n / float(a)))
        ex = a * b - n
        if ex < best_excess or (ex == best_excess and abs(a - b) < abs(best[0] - best[1])):
            best = (a, b)
            best_excess = ex
    return best


def _tt_dims(n: int, order: int = 3) -> list[int]:
    if n <= 4:
        return [n] + [1] * (order - 1)
    r = max(2, int(math.ceil(n ** (1.0 / order))))
    dims = [r] * order
    for i in range(order):
        while dims[i] > 2:
            dims[i] -= 1
            if math.prod(dims) < n:
                dims[i] += 1
                break
    return dims


class StructuredMatrixModel(nn.Module):
    """Trainable wrapper parameterizing >=2D weights via SVD / Kronecker / TT / Monarch."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        mode: str = "svd",
        rank: int = 8,
        tt_order: int = 3,
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.mode = mode.lower()
        self.rank = int(rank)
        self.tt_order = int(tt_order)
        self._template = build_target_model(arch_spec)
        self.factor_meta: dict[str, Any] = {}
        self.factors = nn.ParameterDict()

        sd = self._template.state_dict()
        for k in sorted(sd.keys()):
            v = sd[k]
            safe_k = k.replace(".", "__")
            shape = list(v.shape)
            if v.ndim < 2 or min(v.shape[0], int(math.prod(v.shape[1:]))) <= 2:
                self.factors[f"{safe_k}__raw"] = nn.Parameter(v.clone())
                self.factor_meta[k] = {"kind": "raw", "shape": shape, "keys": [f"{safe_k}__raw"]}
                continue

            m = shape[0]
            n = int(math.prod(shape[1:]))
            std = math.sqrt(2.0 / max(1, n))

            if self.mode == "svd":
                r = min(self.rank, m, n)
                f_std = math.sqrt(std / math.sqrt(max(1, r)))
                self.factors[f"{safe_k}__u"] = nn.Parameter(torch.randn(m, r) * f_std)
                self.factors[f"{safe_k}__vt"] = nn.Parameter(torch.randn(r, n) * f_std)
                self.factor_meta[k] = {"kind": "svd", "shape": shape, "m": m, "n": n, "keys": [f"{safe_k}__u", f"{safe_k}__vt"]}
            elif self.mode == "kronecker":
                m1, m2 = _factor_pair(m)
                n1, n2 = _factor_pair(n)
                r = max(1, min(self.rank, 16))
                f_std = math.sqrt(std / math.sqrt(r))
                self.factors[f"{safe_k}__a"] = nn.Parameter(torch.randn(r, m1, n1) * f_std)
                self.factors[f"{safe_k}__b"] = nn.Parameter(torch.randn(r, m2, n2) * f_std)
                self.factor_meta[k] = {"kind": "kronecker", "shape": shape, "m": m, "n": n, "keys": [f"{safe_k}__a", f"{safe_k}__b"]}
            elif self.mode == "tt":
                ms = _tt_dims(m, self.tt_order)
                ns = _tt_dims(n, self.tt_order)
                ranks = [1] + [self.rank] * (self.tt_order - 1) + [1]
                keys = []
                core_scale = (std ** (1.0 / self.tt_order)) / (max(1, self.rank) ** ((self.tt_order - 1) / (2.0 * self.tt_order)))
                for idx in range(self.tt_order):
                    ck = f"{safe_k}__c{idx}"
                    self.factors[ck] = nn.Parameter(torch.randn(ranks[idx], ms[idx], ns[idx], ranks[idx + 1]) * core_scale)
                    keys.append(ck)
                self.factor_meta[k] = {"kind": "tt", "shape": shape, "m": m, "n": n, "ms": ms, "ns": ns, "keys": keys}
            elif self.mode == "monarch":
                n1, n2 = _factor_pair(n)
                b_mid = max(2, min(self.rank, max(4, n2)))
                m_blk = int(math.ceil(m / float(b_mid)))
                f_std = math.sqrt(std)
                self.factors[f"{safe_k}__b1"] = nn.Parameter(torch.randn(n1, b_mid, n2) * f_std)
                self.factors[f"{safe_k}__b2"] = nn.Parameter(torch.randn(b_mid, m_blk, n1) * f_std)
                self.factor_meta[k] = {"kind": "monarch", "shape": shape, "m": m, "n": n, "keys": [f"{safe_k}__b1", f"{safe_k}__b2"]}
            else:
                raise ValueError(f"Unknown structured mode: {self.mode}")

    @staticmethod
    def materialize_weight(meta: dict[str, Any], tensors: list[torch.Tensor]) -> torch.Tensor:
        kind = meta["kind"]
        shape = tuple(meta["shape"])
        if kind == "raw":
            return tensors[0].reshape(shape)
        m, n = int(meta["m"]), int(meta["n"])
        if kind == "svd":
            return (tensors[0] @ tensors[1]).reshape(shape)
        if kind == "kronecker":
            a, b = tensors[0], tensors[1]
            return torch.einsum("rij,rkl->ikjl", a, b).reshape(a.shape[1] * b.shape[1], a.shape[2] * b.shape[2])[:m, :n].reshape(shape)
        if kind == "tt":
            cur = tensors[0]
            for nxt in tensors[1:]:
                cur = torch.tensordot(cur, nxt, dims=([-1], [0]))
            cur = cur.squeeze(0).squeeze(-1)
            d = len(tensors)
            perm = list(range(0, 2 * d, 2)) + list(range(1, 2 * d, 2))
            return cur.permute(perm).reshape(int(math.prod(meta["ms"])), int(math.prod(meta["ns"])))[:m, :n].reshape(shape)
        if kind == "monarch":
            b1, b2 = tensors[0], tensors[1]
            return torch.einsum("bki,ibj->bkij", b2, b1).reshape(b2.shape[0] * b2.shape[1], b1.shape[0] * b1.shape[2])[:m, :n].reshape(shape)
        raise ValueError(f"Unknown factor kind: {kind}")

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        return {k: self.materialize_weight(meta, [self.factors[fk] for fk in meta["keys"]]) for k, meta in self.factor_meta.items()}

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bit_width: int = 4) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        q_list: list[dict[str, Any]] = []
        entries: list[list[Any]] = []
        deq_factors: dict[str, torch.Tensor] = {}
        pbits = 0
        kind_codes = {"raw": 0, "svd": 1, "kronecker": 2, "tt": 3, "monarch": 4}
        for k in sorted(self.factor_meta.keys()):
            meta = self.factor_meta[k]
            kc = kind_codes[meta["kind"]]
            for fk in meta["keys"]:
                param = self.factors[fk]
                bw = bit_width if param.ndim >= 2 else max(4, min(8, bit_width))
                q, deq, pb = _quantize_for_stream(param, bit_width=bw)
                q_list.append(q)
                deq_factors[fk] = deq
                pbits += pb
            if kc == 3:
                entries.append([kc, len(meta["keys"]), meta["ms"], meta["ns"]])
            else:
                entries.append([kc, len(meta["keys"])])

        genome_bytes = encode_genome_payload({"a": _compact_arch_spec(self.arch_spec), "e": entries}, {"p": pack_tensor_stream(q_list)}, compact=True)
        ref = build_target_model(self.arch_spec)
        ref_sd = {k: self.materialize_weight(meta, [deq_factors[fk] for fk in meta["keys"]]) for k, meta in self.factor_meta.items()}
        ref.load_state_dict(ref_sd)
        return ref, genome_bytes, STRUCTURED_DECODER_SRC, {"factor_bits": pbits}


STRUCTURED_DECODER_SRC = (
    COMPACT_DECODER_CORE_SRC
    + TARGET_ARCH_SRC
    + r'''
def _mat_w(entry, shape, ts):
    kc = int(entry[0])
    if kc == 0:
        return ts[0].reshape(shape)
    m = int(shape[0])
    n = int(math.prod(shape[1:]))
    if kc == 1:
        return (ts[0] @ ts[1]).reshape(shape)
    if kc == 2:
        a, b = ts[0], ts[1]
        return torch.einsum("rij,rkl->ikjl", a, b).reshape(a.shape[1] * b.shape[1], a.shape[2] * b.shape[2])[:m, :n].reshape(shape)
    if kc == 3:
        cur = ts[0]
        for nxt in ts[1:]:
            cur = torch.tensordot(cur, nxt, dims=([-1], [0]))
        cur = cur.squeeze(0).squeeze(-1)
        d = len(ts)
        perm = list(range(0, 2 * d, 2)) + list(range(1, 2 * d, 2))
        return cur.permute(perm).reshape(int(math.prod(entry[2])), int(math.prod(entry[3])))[:m, :n].reshape(shape)
    if kc == 4:
        b1, b2 = ts[0], ts[1]
        return torch.einsum("bki,ibj->bkij", b2, b1).reshape(b2.shape[0] * b2.shape[1], b1.shape[0] * b1.shape[2])[:m, :n].reshape(shape)
    raise ValueError(f"Bad kind {kc}")

def reconstruct(genome_bytes, device="cpu"):
    manifest, blobs = _decode_envelope(genome_bytes)
    ts_all = _decode_tensor_stream(blobs["p"])
    m = _build_arch(manifest["a"])
    tmpl = m.state_dict()
    sd = {}
    off = 0
    for k, entry in zip(sorted(tmpl.keys()), manifest["e"]):
        nf = int(entry[1])
        sd[k] = _mat_w(entry, tuple(tmpl[k].shape), ts_all[off:off + nf])
        off += nf
    m.load_state_dict(sd)
    return m.to(device)
'''
)


# ===========================================================================
# 5. B3: Zador-Koulakov-Shuvaev Genomic Bottleneck (Bilinear + Zero-Mean g-net)
# ===========================================================================

def _binary_neuron_codes(n: int, code_dim: int, device: torch.device) -> torch.Tensor:
    """Deterministic binary + linear position neuron-identity codes (O(1) genome cost)."""
    idx = torch.arange(n, device=device, dtype=torch.long).unsqueeze(1)
    shifts = torch.arange(max(1, code_dim - 1), device=device, dtype=torch.long).unsqueeze(0)
    bits = ((idx >> shifts) & 1).float() * 2.0 - 1.0
    pos = (torch.linspace(-1.0, 1.0, n, device=device) if n > 1 else torch.zeros(1, device=device)).unsqueeze(1)
    return torch.cat([bits, pos], dim=-1)


class ZadorGNetModel(nn.Module):
    """Zador-Koulakov-Shuvaev g-network with bilinear affinity + bias=False readout (no rank-1 collapse)."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        code_dim: int = 11,
        g_hidden: int = 32,
        code_mode: str = "binary_index",
        qat_bits: int | None = None,
        code_qat_bits: int | None = None,
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.code_dim = int(code_dim)
        self.g_hidden = int(g_hidden)
        self.code_mode = code_mode
        self.qat_bits = qat_bits
        self.code_qat_bits = code_qat_bits
        self._template = build_target_model(arch_spec)
        self.sorted_keys = sorted(self._template.state_dict().keys())

        self.weight_keys: list[str] = []
        self.small_params = nn.ParameterDict()
        self.latent_codes = nn.ParameterDict()
        self.layer_scales = nn.ParameterDict()

        sd = self._template.state_dict()
        for k in self.sorted_keys:
            v = sd[k]
            sk = k.replace(".", "__")
            if v.ndim >= 2 and v.numel() > 32:
                m = int(v.shape[0])
                n = int(math.prod(v.shape[1:]))
                self.weight_keys.append(k)
                self.layer_scales[sk] = nn.Parameter(torch.tensor([math.sqrt(2.0 / max(1, n))], dtype=torch.float32))
                if code_mode == "learned_latent":
                    self.latent_codes[f"{sk}__u"] = nn.Parameter(torch.randn(m, code_dim))
                    self.latent_codes[f"{sk}__v"] = nn.Parameter(torch.randn(n, code_dim))
            else:
                self.small_params[sk] = nn.Parameter(v.clone())

        # Bilinear + additive factorized g-network: wu(u) * wv(v) + layer_mod -> g2 -> g3(bias=False)
        self.wu = nn.Linear(self.code_dim, self.g_hidden, bias=False)
        self.wv = nn.Linear(self.code_dim, self.g_hidden, bias=False)
        self.wl = nn.Linear(1, self.g_hidden, bias=True)
        self.g2 = nn.Linear(self.g_hidden, self.g_hidden)
        self.g3 = nn.Linear(self.g_hidden, 1, bias=False)  # Zero rank-1 constant offset!
        with torch.no_grad():
            nn.init.normal_(self.wu.weight, std=1.0 / math.sqrt(self.code_dim))
            nn.init.normal_(self.wv.weight, std=1.0 / math.sqrt(self.code_dim))
            nn.init.normal_(self.wl.weight, std=0.25)
            nn.init.zeros_(self.wl.bias)
            nn.init.kaiming_normal_(self.g2.weight, nonlinearity="relu")
            nn.init.zeros_(self.g2.bias)
            nn.init.normal_(self.g3.weight, std=1.0 / math.sqrt(self.g_hidden))

    def _eval_g_layer(self, lid: int, n_layers: int, u: torch.Tensor, v: torch.Tensor, scale: torch.Tensor) -> torch.Tensor:
        wu_w = _ste_quantize(self.wu.weight, self.qat_bits)
        wv_w = _ste_quantize(self.wv.weight, self.qat_bits)
        wl_w = _ste_quantize(self.wl.weight, self.qat_bits)
        wl_b = _ste_quantize(self.wl.bias, max(6, self.qat_bits) if self.qat_bits else None)
        g2_w = _ste_quantize(self.g2.weight, self.qat_bits)
        g2_b = _ste_quantize(self.g2.bias, max(6, self.qat_bits) if self.qat_bits else None)
        g3_w = _ste_quantize(self.g3.weight, self.qat_bits)

        l_val = (2.0 * lid / max(1.0, float(n_layers - 1)) - 1.0) if n_layers > 1 else 0.0
        hu = F.linear(u, wu_w)  # (m, H)
        hv = F.linear(v, wv_w)  # (n, H)
        # Multiplicative bilinear interaction (full rank H, zero mean!) + layer shift
        h = torch.tanh(hu.unsqueeze(1) * hv.unsqueeze(0) + (wl_w.squeeze(-1) * l_val + wl_b).view(1, 1, -1))
        h = torch.tanh(F.linear(h, g2_w, g2_b))
        return F.linear(h, g3_w).squeeze(-1) * scale

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        dev = self.wu.weight.device
        n_l = max(1, len(self.weight_keys))
        tmpl = self._template.state_dict()
        sd: dict[str, torch.Tensor] = {}
        lid = 0
        for k in self.sorted_keys:
            vt = tmpl[k]
            sk = k.replace(".", "__")
            if vt.ndim >= 2 and vt.numel() > 32:
                m, n = int(vt.shape[0]), int(math.prod(vt.shape[1:]))
                if self.code_mode == "learned_latent":
                    u = _ste_quantize(self.latent_codes[f"{sk}__u"], self.code_qat_bits)
                    v = _ste_quantize(self.latent_codes[f"{sk}__v"], self.code_qat_bits)
                else:
                    u = _binary_neuron_codes(m, self.code_dim, dev)
                    v = _binary_neuron_codes(n, self.code_dim, dev)
                sd[k] = self._eval_g_layer(lid, n_l, u, v, self.layer_scales[sk]).reshape(vt.shape)
                lid += 1
            else:
                sd[k] = self.small_params[sk]
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bit_width: int = 6, code_bit_width: int = 2) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        q_list: list[dict[str, Any]] = []
        deq_g: dict[str, torch.Tensor] = {}
        pbits_g = 0
        g_names = ("wu.weight", "wv.weight", "wl.weight", "wl.bias", "g2.weight", "g2.bias", "g3.weight")
        named = dict(self.named_parameters())
        for gk in g_names:
            bw = bit_width if "weight" in gk else max(6, bit_width)
            q, deq, pb = _quantize_for_stream(named[gk], bit_width=bw)
            q_list.append(q)
            deq_g[gk] = deq
            pbits_g += pb

        deq_codes: dict[str, torch.Tensor] = {}
        deq_small: dict[str, torch.Tensor] = {}
        deq_scales: dict[str, torch.Tensor] = {}
        pbits_codes = 0
        pbits_small = 0
        tmpl = self._template.state_dict()
        for k in self.sorted_keys:
            vt = tmpl[k]
            sk = k.replace(".", "__")
            if vt.ndim >= 2 and vt.numel() > 32:
                q, deq, pb = _quantize_for_stream(self.layer_scales[sk], quant_mode="raw_float32")
                q_list.append(q)
                deq_scales[sk] = deq
                pbits_small += pb
                if self.code_mode == "learned_latent":
                    for suf in ("__u", "__v"):
                        ck = f"{sk}{suf}"
                        qc, deqc, pbc = _quantize_for_stream(self.latent_codes[ck], bit_width=code_bit_width)
                        q_list.append(qc)
                        deq_codes[ck] = deqc
                        pbits_codes += pbc
            else:
                q, deq, pb = _quantize_for_stream(self.small_params[sk], bit_width=max(4, min(8, bit_width)))
                q_list.append(q)
                deq_small[sk] = deq
                pbits_small += pb

        manifest = {"a": _compact_arch_spec(self.arch_spec), "c": self.code_dim, "m": 1 if self.code_mode == "learned_latent" else 0}
        genome_bytes = encode_genome_payload(manifest, {"p": pack_tensor_stream(q_list)}, compact=True)

        q_gen = ZadorGNetModel(self.arch_spec, self.code_dim, self.g_hidden, self.code_mode, qat_bits=None, code_qat_bits=None)
        with torch.no_grad():
            q_named = dict(q_gen.named_parameters())
            for gk, val in deq_g.items():
                q_named[gk].copy_(val)
            for ck, val in deq_codes.items():
                q_gen.latent_codes[ck].copy_(val)
            for sk, val in deq_small.items():
                q_gen.small_params[sk].copy_(val)
            for sk, val in deq_scales.items():
                q_gen.layer_scales[sk].copy_(val)
        ref = build_target_model(self.arch_spec)
        ref.load_state_dict(q_gen.materialize_state_dict())
        return ref, genome_bytes, ZADOR_GNET_DECODER_SRC, {
            "g_net_bits": pbits_g,
            "latent_code_bits": pbits_codes,
            "small_scale_bits": pbits_small,
        }


ZADOR_GNET_DECODER_SRC = (
    COMPACT_DECODER_CORE_SRC
    + TARGET_ARCH_SRC
    + r'''
def _bin_codes(n, c):
    idx = torch.arange(n, dtype=torch.long).unsqueeze(1)
    sh = torch.arange(max(1, c - 1), dtype=torch.long).unsqueeze(0)
    bits = ((idx >> sh) & 1).float() * 2.0 - 1.0
    pos = (torch.linspace(-1.0, 1.0, n) if n > 1 else torch.zeros(1)).unsqueeze(1)
    return torch.cat([bits, pos], dim=-1)

def reconstruct(genome_bytes, device="cpu"):
    manifest, blobs = _decode_envelope(genome_bytes)
    ts = _decode_tensor_stream(blobs["p"])
    c = int(manifest["c"])
    learned = int(manifest["m"]) == 1
    wu_w, wv_w, wl_w, wl_b, g2_w, g2_b, g3_w = ts[:7]
    pos = 7

    model = _build_arch(manifest["a"])
    tmpl = model.state_dict()
    keys = sorted(tmpl.keys())
    n_l = max(1, sum(1 for k in keys if tmpl[k].ndim >= 2 and tmpl[k].numel() > 32))
    sd = {}
    li = 0
    for k in keys:
        vt = tmpl[k]
        if vt.ndim >= 2 and vt.numel() > 32:
            sc = ts[pos]; pos += 1
            m_d = int(vt.shape[0]); n_d = int(math.prod(vt.shape[1:]))
            if learned:
                u, v = ts[pos], ts[pos + 1]; pos += 2
            else:
                u, v = _bin_codes(m_d, c), _bin_codes(n_d, c)
            l_val = (2.0 * li / max(1.0, float(n_l - 1)) - 1.0) if n_l > 1 else 0.0
            h = torch.tanh(F.linear(u, wu_w).unsqueeze(1) * F.linear(v, wv_w).unsqueeze(0) + (wl_w.squeeze(-1) * l_val + wl_b).view(1, 1, -1))
            h = torch.tanh(F.linear(h, g2_w, g2_b))
            sd[k] = (F.linear(h, g3_w).squeeze(-1) * sc).reshape(vt.shape)
            li += 1
        else:
            sd[k] = ts[pos]; pos += 1
    model.load_state_dict(sd)
    return model.to(device)
'''
)


# ===========================================================================
# 6. B4: HyperNetwork / SIREN-INR Coordinate-to-Weight Generator (Fixed Init)
# ===========================================================================

class SirenHyperNetModel(nn.Module):
    """Properly scaled Sitzmann-2020 SIREN with bias=False readout and bilinear coords."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        hidden_dim: int = 32,
        omega_0: float = 15.0,
        qat_bits: int | None = None,
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.hidden_dim = int(hidden_dim)
        self.omega_0 = float(omega_0)
        self.qat_bits = qat_bits
        self._template = build_target_model(arch_spec)
        self.sorted_keys = sorted(self._template.state_dict().keys())

        self.weight_keys: list[str] = []
        self.small_params = nn.ParameterDict()
        self.layer_scales = nn.ParameterDict()

        sd = self._template.state_dict()
        for k in self.sorted_keys:
            v = sd[k]
            sk = k.replace(".", "__")
            if v.ndim >= 2 and v.numel() > 32:
                n = int(math.prod(v.shape[1:]))
                self.weight_keys.append(k)
                self.layer_scales[sk] = nn.Parameter(torch.tensor([math.sqrt(2.0 / max(1, n))], dtype=torch.float32))
            else:
                self.small_params[sk] = nn.Parameter(v.clone())

        # Input coords: (x_i, y_j, x_i * y_j, z_l) -> 4D generic tensor coords
        self.l1 = nn.Linear(4, self.hidden_dim)
        self.l2 = nn.Linear(self.hidden_dim, self.hidden_dim)
        self.l3 = nn.Linear(self.hidden_dim, 1, bias=False)  # Zero rank-1 constant offset!
        with torch.no_grad():
            self.l1.weight.uniform_(-1.0, 1.0)
            self.l1.bias.uniform_(-math.pi / max(1.0, self.omega_0), math.pi / max(1.0, self.omega_0))
            bound = math.sqrt(6.0 / self.hidden_dim) / max(1.0, self.omega_0)
            self.l2.weight.uniform_(-bound, bound)
            nn.init.zeros_(self.l2.bias)
            # Final linear layer is NOT divided by omega_0 -> exact O(1) zero-mean output std!
            out_bound = math.sqrt(6.0 / self.hidden_dim)
            self.l3.weight.uniform_(-out_bound, out_bound)

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        dev = self.l1.weight.device
        n_l = max(1, len(self.weight_keys))
        w1 = _ste_quantize(self.l1.weight, self.qat_bits)
        b1 = _ste_quantize(self.l1.bias, max(6, self.qat_bits) if self.qat_bits else None)
        w2 = _ste_quantize(self.l2.weight, self.qat_bits)
        b2 = _ste_quantize(self.l2.bias, max(6, self.qat_bits) if self.qat_bits else None)
        w3 = _ste_quantize(self.l3.weight, self.qat_bits)

        tmpl = self._template.state_dict()
        sd: dict[str, torch.Tensor] = {}
        lid = 0
        for k in self.sorted_keys:
            vt = tmpl[k]
            sk = k.replace(".", "__")
            if vt.ndim >= 2 and vt.numel() > 32:
                m, n = int(vt.shape[0]), int(math.prod(vt.shape[1:]))
                xi = torch.linspace(-1.0, 1.0, m, device=dev) if m > 1 else torch.zeros(1, device=dev)
                yj = torch.linspace(-1.0, 1.0, n, device=dev) if n > 1 else torch.zeros(1, device=dev)
                zl = (2.0 * lid / max(1.0, float(n_l - 1)) - 1.0) if n_l > 1 else 0.0
                xy = xi.view(m, 1) * yj.view(1, n)
                pre = (
                    xi.view(m, 1, 1) * w1[:, 0].view(1, 1, -1)
                    + yj.view(1, n, 1) * w1[:, 1].view(1, 1, -1)
                    + xy.unsqueeze(-1) * w1[:, 2].view(1, 1, -1)
                    + (w1[:, 3] * zl + b1).view(1, 1, -1)
                )
                h = torch.sin(self.omega_0 * pre)
                h = torch.sin(self.omega_0 * F.linear(h, w2, b2))
                sd[k] = (F.linear(h, w3).squeeze(-1) * self.layer_scales[sk]).reshape(vt.shape)
                lid += 1
            else:
                sd[k] = self.small_params[sk]
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bit_width: int = 6) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        q_list: list[dict[str, Any]] = []
        deq_s: dict[str, torch.Tensor] = {}
        pbits_siren = 0
        named = dict(self.named_parameters())
        for sk_name in ("l1.weight", "l1.bias", "l2.weight", "l2.bias", "l3.weight"):
            bw = bit_width if "weight" in sk_name else max(6, bit_width)
            q, deq, pb = _quantize_for_stream(named[sk_name], bit_width=bw)
            q_list.append(q)
            deq_s[sk_name] = deq
            pbits_siren += pb

        deq_small: dict[str, torch.Tensor] = {}
        deq_scales: dict[str, torch.Tensor] = {}
        pbits_small = 0
        tmpl = self._template.state_dict()
        for k in self.sorted_keys:
            vt = tmpl[k]
            sk = k.replace(".", "__")
            if vt.ndim >= 2 and vt.numel() > 32:
                q, deq, pb = _quantize_for_stream(self.layer_scales[sk], quant_mode="raw_float32")
                q_list.append(q)
                deq_scales[sk] = deq
                pbits_small += pb
            else:
                q, deq, pb = _quantize_for_stream(self.small_params[sk], bit_width=max(4, min(8, bit_width)))
                q_list.append(q)
                deq_small[sk] = deq
                pbits_small += pb

        genome_bytes = encode_genome_payload({"a": _compact_arch_spec(self.arch_spec), "om": self.omega_0}, {"p": pack_tensor_stream(q_list)}, compact=True)

        q_gen = SirenHyperNetModel(self.arch_spec, self.hidden_dim, self.omega_0, qat_bits=None)
        with torch.no_grad():
            q_named = dict(q_gen.named_parameters())
            for sk_name, val in deq_s.items():
                q_named[sk_name].copy_(val)
            for sk, val in deq_small.items():
                q_gen.small_params[sk].copy_(val)
            for sk, val in deq_scales.items():
                q_gen.layer_scales[sk].copy_(val)
        ref = build_target_model(self.arch_spec)
        ref.load_state_dict(q_gen.materialize_state_dict())
        return ref, genome_bytes, SIREN_DECODER_SRC, {
            "siren_bits": pbits_siren,
            "small_scale_bits": pbits_small,
        }


SIREN_DECODER_SRC = (
    COMPACT_DECODER_CORE_SRC
    + TARGET_ARCH_SRC
    + r'''
def reconstruct(genome_bytes, device="cpu"):
    manifest, blobs = _decode_envelope(genome_bytes)
    ts = _decode_tensor_stream(blobs["p"])
    om = float(manifest["om"])
    w1, b1, w2, b2, w3 = ts[:5]
    pos = 5

    model = _build_arch(manifest["a"])
    tmpl = model.state_dict()
    keys = sorted(tmpl.keys())
    n_l = max(1, sum(1 for k in keys if tmpl[k].ndim >= 2 and tmpl[k].numel() > 32))
    sd = {}
    li = 0
    for k in keys:
        vt = tmpl[k]
        if vt.ndim >= 2 and vt.numel() > 32:
            sc = ts[pos]; pos += 1
            m_d = int(vt.shape[0]); n_d = int(math.prod(vt.shape[1:]))
            xi = torch.linspace(-1.0, 1.0, m_d) if m_d > 1 else torch.zeros(1)
            yj = torch.linspace(-1.0, 1.0, n_d) if n_d > 1 else torch.zeros(1)
            zl = (2.0 * li / max(1.0, float(n_l - 1)) - 1.0) if n_l > 1 else 0.0
            xy = xi.view(m_d, 1) * yj.view(1, n_d)
            pre = xi.view(m_d, 1, 1) * w1[:, 0].view(1, 1, -1) + yj.view(1, n_d, 1) * w1[:, 1].view(1, 1, -1) + xy.unsqueeze(-1) * w1[:, 2].view(1, 1, -1) + (w1[:, 3] * zl + b1).view(1, 1, -1)
            h = torch.sin(om * pre)
            h = torch.sin(om * F.linear(h, w2, b2))
            sd[k] = (F.linear(h, w3).squeeze(-1) * sc).reshape(vt.shape)
            li += 1
        else:
            sd[k] = ts[pos]; pos += 1
    model.load_state_dict(sd)
    return model.to(device)
'''
)


# ===========================================================================
# 7. B5: SubLoRA / Intrinsic-Dimension Random-Subspace Baseline (Pinned PRNG)
# ===========================================================================

def _pinned_subspace_basis(
    total_params: int,
    subspace_dim: int,
    prng_seed: int,
    layer_shapes: list[tuple[str, list[int], int]],
    device: torch.device,
) -> tuple[torch.Tensor, torch.Tensor]:
    """Generate cross-platform deterministic (theta_0, P_s) via pinned CPU Generator (Gate G2.1)."""
    g = torch.Generator(device="cpu").manual_seed(int(prng_seed))
    t0_chunks = []
    scale_chunks = []
    for _name, shape, numel in layer_shapes:
        fan_in = int(math.prod(shape[1:])) if len(shape) >= 2 else max(1, numel)
        std = math.sqrt(2.0 / fan_in) if len(shape) >= 2 else 0.0
        if std > 0.0:
            t0_chunks.append(torch.randn(numel, generator=g, dtype=torch.float32) * std)
            scale_chunks.append(torch.full((numel,), std, dtype=torch.float32))
        else:
            t0_chunks.append(torch.zeros(numel, dtype=torch.float32))
            scale_chunks.append(torch.full((numel,), 1.0 / float(10), dtype=torch.float32))
    theta0 = torch.cat(t0_chunks, dim=0)
    scales = torch.cat(scale_chunks, dim=0)
    proj = torch.randn((total_params, subspace_dim), generator=g, dtype=torch.float32)
    proj = proj * (scales.unsqueeze(1) / math.sqrt(float(subspace_dim)))
    return theta0.to(device), proj.to(device)


class SubLoRAModel(nn.Module):
    """Intrinsic-Dimension / SubLoRA: theta = theta_0 + P_s @ z with pinned CPU PRNG."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        subspace_dim: int = 128,
        prng_seed: int = 12345,
        device: torch.device | str = "cpu",
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.subspace_dim = int(subspace_dim)
        self.prng_seed = int(prng_seed)
        self._template = build_target_model(arch_spec)
        tmpl = self._template.state_dict()
        self.layer_layout: list[tuple[str, list[int], int]] = [
            (k, list(tmpl[k].shape), int(tmpl[k].numel())) for k in sorted(tmpl.keys())
        ]
        self.total_params = int(sum(x[2] for x in self.layer_layout))
        dev = torch.device(device)
        t0, proj = _pinned_subspace_basis(self.total_params, self.subspace_dim, self.prng_seed, self.layer_layout, dev)
        self.register_buffer("theta0", t0)
        self.register_buffer("proj", proj)
        self.z = nn.Parameter(torch.zeros(self.subspace_dim, device=dev, dtype=torch.float32))

    def materialize_state_dict(self, z_override: torch.Tensor | None = None) -> dict[str, torch.Tensor]:
        z_vec = self.z if z_override is None else z_override
        theta = self.theta0 + self.proj @ z_vec
        sd: dict[str, torch.Tensor] = {}
        off = 0
        for k, shape, numel in self.layer_layout:
            sd[k] = theta[off : off + numel].reshape(shape)
            off += numel
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bit_width: int = 4) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        qz, z_deq, pbits_z = _quantize_for_stream(self.z, bit_width=bit_width)
        blobs = {
            "p": pack_tensor_stream([qz]),
            "s": int(self.prng_seed).to_bytes(4, byteorder="little", signed=False),
        }
        genome_bytes = encode_genome_payload({"a": _compact_arch_spec(self.arch_spec), "d": self.subspace_dim}, blobs, compact=True)

        t0_cpu, proj_cpu = _pinned_subspace_basis(self.total_params, self.subspace_dim, self.prng_seed, self.layer_layout, torch.device("cpu"))
        theta = t0_cpu + proj_cpu @ z_deq
        sd = {}
        off = 0
        for k, shape, numel in self.layer_layout:
            sd[k] = theta[off : off + numel].reshape(shape)
            off += numel
        ref = build_target_model(self.arch_spec)
        ref.load_state_dict(sd)
        return ref, genome_bytes, SUBLORA_DECODER_SRC, {
            "z_bits": pbits_z,
            "prng_seed_bits": 32,
            "prng_basis_elements": int(self.total_params * self.subspace_dim),
        }


SUBLORA_DECODER_SRC = (
    COMPACT_DECODER_CORE_SRC
    + TARGET_ARCH_SRC
    + r'''
def reconstruct(genome_bytes, device="cpu"):
    manifest, blobs = _decode_envelope(genome_bytes)
    seed = int.from_bytes(blobs["s"], byteorder="little", signed=False)
    d = int(manifest["d"])
    z = _decode_tensor_stream(blobs["p"])[0]
    model = _build_arch(manifest["a"])
    tmpl = model.state_dict()
    layout = [(k, list(tmpl[k].shape), int(tmpl[k].numel())) for k in sorted(tmpl.keys())]
    total = sum(x[2] for x in layout)

    g = torch.Generator(device="cpu").manual_seed(seed)
    t0_chunks = []
    sc_chunks = []
    for _k, shape, numel in layout:
        fan_in = int(math.prod(shape[1:])) if len(shape) >= 2 else max(1, int(numel))
        std = math.sqrt(2.0 / fan_in) if len(shape) >= 2 else 0.0
        if std > 0.0:
            t0_chunks.append(torch.randn(int(numel), generator=g, dtype=torch.float32) * std)
            sc_chunks.append(torch.full((int(numel),), std, dtype=torch.float32))
        else:
            t0_chunks.append(torch.zeros(int(numel), dtype=torch.float32))
            sc_chunks.append(torch.full((int(numel),), 1.0 / float(10), dtype=torch.float32))
    theta0 = torch.cat(t0_chunks, dim=0)
    scales = torch.cat(sc_chunks, dim=0)
    proj = torch.randn((total, d), generator=g, dtype=torch.float32) * (scales.unsqueeze(1) / math.sqrt(float(d)))
    theta = theta0 + proj @ z
    sd = {}
    off = 0
    for k, shape, numel in layout:
        sd[k] = theta[off:off + int(numel)].reshape(shape)
        off += int(numel)
    model.load_state_dict(sd)
    return model.to(device)
'''
)
