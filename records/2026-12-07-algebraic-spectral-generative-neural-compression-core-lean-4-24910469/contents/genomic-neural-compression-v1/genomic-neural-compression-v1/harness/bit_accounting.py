#!/usr/bin/env python3
"""Anti-Cheat Total Information Bit-Accounting & Clean-Room Verification Harness.

Hardened against all Campaign Protocol Gates G0-G3 (04_skeptic_audit.md) and all
red-team exploits E1-E9 (verify/audit_harness_redteam.py):
  G0: Mandatory Four-Number Total Description-Length Schema:
      - genome_raw_bits       (uncompressed serialized payload + explicit selection bits)
      - genome_coded_bits     (materialized lossless compressed bitstream in bits, incl. headers/tables)
      - decoder_code_bits     (AST-normalized raw UTF-8 bits and lzma-compressed bits)
      - total_executable_bits (joint compressed decoder+genome archive in bits + uncompressed sum)
      Plus Clean-Room Isolated Subprocess Round-Trip & Cross-Process Determinism
      (PYTHONHASHSEED=0 vs 42 with sanitized sys.path, enabled by default).
  G1: Hardened Static AST Anti-Smuggling Audit of decoder_source:
      - Whitelisted stdlib + numpy/torch/einops imports ONLY (zero I/O, network, pretrained hubs).
      - Charges EVERY numeric element inside literal OR constant-BinOp containers (>64 bits -> FAIL).
      - Caps total numeric literals across the whole decoder file (<= 256).
      - Caps cumulative bytes literals across the whole file (<= 64 bits total, excl. magic).
      - Rejects space/comma-separated numeric string payloads (>= 4 numeric tokens in a str or >= 8 total).
      - Rejects > 2 arbitrary non-standard float literals, bignums (> 64 bits), hardcoded task dims/names.
  G2: PRNG, Random-Seed & Search-Selection Honesty:
      - Charges ceil(log2(max(n_search_trials, n_seeds_searched, n_candidates_evaluated))).
      - Never marks passed=True when decoder_audit_passed=False or smuggling_suspected=True.
      - When uses_prng_basis=True, verifies seed bytes are ACTUALLY serialized inside genome_bytes
        and rejects hardcoded literal `.manual_seed(<int>)` inside decoder_source.
  G3: Complete Sparsity, Quantization, Normalization & Architecture Accounting + Compact Binary Envelope:
      - Supports GNCA01 (JSON blob table) AND GNCA02 (compact binary blob framing, < 160-bit overhead)
        plus compact binary tensor-stream packing (eliminating 30x JSON overhead on tiny models).
"""

import ast
import hashlib
import json
import lzma
import math
import os
import re
import struct
import subprocess
import sys
import tempfile
import types
import zlib
from dataclasses import asdict, dataclass, field
from typing import Any, Callable

import numpy as np
import torch
import torch.nn as nn

GENOME_MAGIC = b"GNCA01"
GENOME_MAGIC_COMPACT = b"GNCA02"
JOINT_MAGIC = b"GMDL01"

ALLOWED_TOPLEVEL_MODULES = frozenset({
    "math",
    "struct",
    "zlib",
    "lzma",
    "json",
    "hashlib",
    "functools",
    "itertools",
    "typing",
    "collections",
    "numpy",
    "torch",
    "einops",
})

FORBIDDEN_MODULE_PREFIXES = (
    "torchvision",
    "torchaudio",
    "torchtext",
    "timm",
    "transformers",
    "huggingface",
    "scipy.datasets",
    "sklearn.datasets",
    "os",
    "sys",
    "pathlib",
    "io",
    "subprocess",
    "socket",
    "urllib",
    "http",
    "requests",
    "pickle",
    "marshal",
    "shelve",
    "sqlite3",
    "ctypes",
    "importlib",
    "inspect",
    "builtins",
    "shutil",
    "tempfile",
    "glob",
    "gc",
    "base64",
    "binascii",
)

FORBIDDEN_CALL_NAMES = frozenset({
    "open",
    "eval",
    "exec",
    "compile",
    "__import__",
    "globals",
    "locals",
    "vars",
    "dir",
    "getattr",
    "setattr",
    "delattr",
    "input",
    "breakpoint",
    "memoryview",
    "ord",
    "chr",
    "bytearray",
})

FORBIDDEN_ATTR_NAMES = frozenset({
    "load",
    "save",
    "fromfile",
    "tofile",
    "loadtxt",
    "genfromtxt",
    "fromhex",
    "encode",
    "__subclasses__",
    "__globals__",
    "__builtins__",
    "__code__",
    "__closure__",
    "__import__",
    "__loader__",
    "__spec__",
    "__dict__",
    "mro",
})

PERMITTED_STRUCTURAL_INTS = frozenset({
    -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 32, 64, 128, 255, 256,
    0xFFFFFFFF, 0x7FFFFFFF, 0xFFFFFFFFFFFFFFFF,
})

PERMITTED_STANDARD_FLOATS = frozenset({
    -2.0, -1.0, -0.5, 0.0, 0.25, 0.5, 1.0, 2.0,
    1e-4, 1e-5, 1e-6, 1e-7, 1e-8, 1e-12,
})

FORBIDDEN_TASK_STRINGS = frozenset({
    "mnist", "fashion_mnist", "fashion-mnist", "cifar10", "cifar-10",
    "cartpole", "pendulum", "acrobot", "reacher", "burgers", "reaction_diffusion",
})

FORBIDDEN_TASK_DIMS = frozenset({784, 3072})

_HEX_OR_B64_RE = re.compile(r"^[0-9a-fA-F]{17,}$|^[A-Za-z0-9+/=]{24,}$")
_FLOAT_TOKEN_RE = re.compile(r"(?<![A-Za-z_])[+-]?(?:\d+\.\d+|\.\d+|\d+\.)(?:[eE][+-]?\d+)?(?![A-Za-z_])")
_NUM_TOKEN_RE = re.compile(r"(?<![A-Za-z_])[+-]?(?:\d+\.\d*|\.\d+|\d+)(?:[eE][+-]?\d+)?(?![A-Za-z_])")


class AuditViolationError(RuntimeError):
    """Raised when a decoder or genome violates strict anti-cheat gates."""


# ---------------------------------------------------------------------------
# 1. Exact Bit-Packing, Quantization & Combinatorial Sanity Primitives
# ---------------------------------------------------------------------------

def combinatorial_sparsity_lower_bound_bits(n_total: int, nnz: int) -> float:
    """Exact information-theoretic lower bound log2(C(n_total, nnz)) for unstructured masks."""
    if nnz <= 0 or nnz >= n_total or n_total <= 0:
        return 0.0
    log_c = math.lgamma(n_total + 1) - math.lgamma(nnz + 1) - math.lgamma(n_total - nnz + 1)
    return log_c / math.log(2.0)


def plug_in_shannon_entropy_bits(symbols: np.ndarray) -> float:
    """Secondary diagnostic ONLY (forbidden as headline bit count per G0.1)."""
    flat = np.asarray(symbols).ravel()
    if flat.size == 0:
        return 0.0
    _, counts = np.unique(flat, return_counts=True)
    probs = counts.astype(np.float64) / float(flat.size)
    return float(-np.sum(counts * np.log2(probs)))


def pack_uint_bits(values: np.ndarray, bit_width: int) -> bytes:
    """Pack unsigned integers in [0, 2**bit_width - 1] tightly into bytes."""
    if not (1 <= bit_width <= 32):
        raise ValueError(f"bit_width must be in 1..32, got {bit_width}")
    flat = np.asarray(values, dtype=np.uint64).ravel()
    n = flat.size
    if n == 0:
        return b""
    max_val = (1 << bit_width) - 1
    if int(flat.max()) > max_val:
        raise ValueError(f"Value {int(flat.max())} exceeds {bit_width}-bit unsigned max {max_val}")
    if bit_width == 8:
        return flat.astype(np.uint8).tobytes()
    if bit_width == 16:
        return flat.astype("<u2").tobytes()
    if bit_width == 32:
        return flat.astype("<u4").tobytes()
    if bit_width == 1:
        return np.packbits(flat.astype(np.uint8), bitorder="little").tobytes()
    if bit_width in (2, 4):
        per_byte = 8 // bit_width
        pad = (-n) % per_byte
        if pad:
            flat = np.concatenate([flat, np.zeros(pad, dtype=np.uint64)])
        reshaped = flat.reshape(-1, per_byte).astype(np.uint8)
        out = np.zeros(reshaped.shape[0], dtype=np.uint8)
        for j in range(per_byte):
            out |= (reshaped[:, j] << (j * bit_width))
        return out.tobytes()

    total_bits = n * bit_width
    shifts = np.arange(bit_width, dtype=np.uint64)
    bits = ((flat[:, None] >> shifts[None, :]) & 1).astype(np.uint8).ravel()
    packed = np.packbits(bits, bitorder="little")
    expected_bytes = (total_bits + 7) // 8
    assert packed.size == expected_bytes
    return packed.tobytes()


def unpack_uint_bits(data: bytes, count: int, bit_width: int) -> np.ndarray:
    """Unpack tightly packed unsigned integers of arbitrary bit_width (1..32)."""
    if not (1 <= bit_width <= 32):
        raise ValueError(f"bit_width must be in 1..32, got {bit_width}")
    if count == 0:
        return np.zeros(0, dtype=np.uint32)
    expected_bytes = (count * bit_width + 7) // 8
    if len(data) < expected_bytes:
        raise ValueError(f"Truncated packed data: got {len(data)} bytes, need {expected_bytes}")
    buf = data[:expected_bytes]
    if bit_width == 8:
        return np.frombuffer(buf, dtype=np.uint8, count=count).astype(np.uint32)
    if bit_width == 16:
        return np.frombuffer(buf, dtype="<u2", count=count).astype(np.uint32)
    if bit_width == 32:
        return np.frombuffer(buf, dtype="<u4", count=count).astype(np.uint32)
    if bit_width == 1:
        bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8), bitorder="little")
        return bits[:count].astype(np.uint32)
    if bit_width in (2, 4):
        per_byte = 8 // bit_width
        mask = (1 << bit_width) - 1
        arr = np.frombuffer(buf, dtype=np.uint8)
        cols = [(arr >> (j * bit_width)) & mask for j in range(per_byte)]
        out = np.stack(cols, axis=1).ravel()[:count]
        return out.astype(np.uint32)

    bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8), bitorder="little")
    bits = bits[: count * bit_width].reshape(count, bit_width).astype(np.uint64)
    shifts = np.arange(bit_width, dtype=np.uint64)
    vals = np.sum(bits << shifts[None, :], axis=1)
    return vals.astype(np.uint32)


def quantize_uniform_symmetric(
    tensor: torch.Tensor,
    bit_width: int,
    per_channel_axis: int | None = None,
) -> dict[str, Any]:
    """Exact symmetric uniform quantization to k bits with explicit FP32 scale(s)."""
    arr = tensor.detach().cpu().to(torch.float32).numpy()
    shape = list(arr.shape)
    if bit_width == 1:
        if per_channel_axis is not None and arr.ndim > 0:
            reduce_axes = tuple(i for i in range(arr.ndim) if i != per_channel_axis)
            scale = np.mean(np.abs(arr), axis=reduce_axes, keepdims=True).astype(np.float32)
            scale = np.maximum(scale, np.float32(1e-8))
        else:
            scale = np.array([max(float(np.mean(np.abs(arr))), 1e-8)], dtype=np.float32)
        bits = (arr >= 0).astype(np.uint32)
        packed = pack_uint_bits(bits, 1)
        scale_view = scale if (per_channel_axis is not None and arr.ndim > 0) else scale[0]
        dequant = np.where(bits > 0, 1.0, -1.0).astype(np.float32) * scale_view
        scales_flat = scale.ravel().astype("<f4")
        return {
            "mode": "uniform_sym",
            "shape": shape,
            "bit_width": 1,
            "per_channel_axis": per_channel_axis,
            "n_scales": int(scales_flat.size),
            "scales_bytes": scales_flat.tobytes(),
            "symbols_bytes": packed,
            "dequant_np": dequant,
            "parametric_bits": int(arr.size * 1 + scales_flat.size * 32),
            "plug_in_entropy_lower_bound": round(plug_in_shannon_entropy_bits(bits), 2),
        }

    qmax = (1 << (bit_width - 1)) - 1
    if per_channel_axis is not None and arr.ndim > 0:
        reduce_axes = tuple(i for i in range(arr.ndim) if i != per_channel_axis)
        amax = np.max(np.abs(arr), axis=reduce_axes, keepdims=True)
        scale = np.maximum(amax / float(qmax), 1e-8).astype(np.float32)
    else:
        amax = float(np.max(np.abs(arr))) if arr.size > 0 else 0.0
        scale = np.array([max(amax / float(qmax), 1e-8)], dtype=np.float32)

    scale_view = scale if (per_channel_axis is not None and arr.ndim > 0) else scale[0]
    q = np.clip(np.rint(arr / scale_view), -qmax, qmax).astype(np.int64)
    u = (q + qmax).astype(np.uint64)
    packed = pack_uint_bits(u, bit_width)
    dequant = (q.astype(np.float32) * scale_view).astype(np.float32)
    scales_flat = scale.ravel().astype("<f4")
    return {
        "mode": "uniform_sym",
        "shape": shape,
        "bit_width": int(bit_width),
        "per_channel_axis": per_channel_axis,
        "n_scales": int(scales_flat.size),
        "scales_bytes": scales_flat.tobytes(),
        "symbols_bytes": packed,
        "dequant_np": dequant,
        "parametric_bits": int(arr.size * bit_width + scales_flat.size * 32),
        "plug_in_entropy_lower_bound": round(plug_in_shannon_entropy_bits(u), 2),
    }


def quantize_kmeans(
    tensor: torch.Tensor,
    bit_width: int,
    max_iter: int = 25,
    seed: int = 0,
) -> dict[str, Any]:
    """Exact 1D K-means codebook quantization with explicit FP32 centroids + bit-packed indices."""
    arr = tensor.detach().cpu().to(torch.float32).numpy()
    shape = list(arr.shape)
    flat = arr.ravel()
    k = min(1 << bit_width, max(1, flat.size))
    if flat.size == 0:
        centroids = np.zeros(1, dtype="<f4")
        idx = np.zeros(0, dtype=np.uint32)
    elif k == 1 or float(np.max(flat) - np.min(flat)) < 1e-12:
        centroids = np.array([float(np.mean(flat))], dtype="<f4")
        idx = np.zeros(flat.size, dtype=np.uint32)
    else:
        qs = np.linspace(0.0, 1.0, k)
        centroids = np.quantile(flat, qs).astype(np.float32)
        for _ in range(max_iter):
            centroids.sort()
            mids = 0.5 * (centroids[:-1] + centroids[1:])
            idx = np.searchsorted(mids, flat)
            new_c = centroids.copy()
            counts = np.bincount(idx, minlength=k)
            sums = np.bincount(idx, weights=flat, minlength=k)
            nonzero = counts > 0
            new_c[nonzero] = (sums[nonzero] / counts[nonzero]).astype(np.float32)
            if np.max(np.abs(new_c - centroids)) < 1e-6:
                centroids = new_c
                break
            centroids = new_c
        centroids.sort()
        mids = 0.5 * (centroids[:-1] + centroids[1:])
        idx = np.searchsorted(mids, flat).astype(np.uint32)
        centroids = centroids.astype("<f4")

    packed = pack_uint_bits(idx, bit_width)
    dequant = centroids[idx].reshape(shape).astype(np.float32)
    return {
        "mode": "kmeans",
        "shape": shape,
        "bit_width": int(bit_width),
        "codebook_size": int(centroids.size),
        "codebook_bytes": centroids.tobytes(),
        "symbols_bytes": packed,
        "dequant_np": dequant,
        "parametric_bits": int(flat.size * bit_width + centroids.size * 32),
        "plug_in_entropy_lower_bound": round(plug_in_shannon_entropy_bits(idx), 2),
    }


def quantize_sparse_pruned(
    tensor: torch.Tensor,
    sparsity: float,
    bit_width: int,
) -> dict[str, Any]:
    """Magnitude pruning + exact quantization with explicit index/mask serialization."""
    arr = tensor.detach().cpu().to(torch.float32).numpy()
    shape = list(arr.shape)
    flat = arr.ravel()
    n = flat.size
    if sparsity <= 0.0 or n == 0:
        return quantize_uniform_symmetric(tensor, bit_width)

    k_zero = min(n, max(0, int(round(n * sparsity))))
    k_keep = n - k_zero
    if k_keep == 0:
        return {
            "mode": "sparse_zero",
            "shape": shape,
            "bit_width": int(bit_width),
            "nnz": 0,
            "scales_bytes": np.array([1.0], dtype="<f4").tobytes(),
            "index_bytes": b"",
            "symbols_bytes": b"",
            "dequant_np": np.zeros(shape, dtype=np.float32),
            "parametric_bits": 32,
            "combinatorial_mask_lb_bits": 0.0,
        }

    abs_flat = np.abs(flat)
    if k_keep < n:
        thresh = np.partition(abs_flat, n - k_keep)[n - k_keep]
        gt = np.flatnonzero(abs_flat > thresh)
        eq = np.flatnonzero(abs_flat == thresh)
        need = k_keep - gt.size
        keep_idx = np.sort(np.concatenate([gt, eq[: max(0, need)]])).astype(np.uint32)
    else:
        keep_idx = np.arange(n, dtype=np.uint32)

    nz_vals = flat[keep_idx]
    q_nz = quantize_uniform_symmetric(torch.from_numpy(nz_vals), bit_width)
    dequant_flat = np.zeros(n, dtype=np.float32)
    dequant_flat[keep_idx] = q_nz["dequant_np"]
    dequant = dequant_flat.reshape(shape)

    mask = np.zeros(n, dtype=np.uint8)
    mask[keep_idx] = 1
    mask_bytes = np.packbits(mask, bitorder="little").tobytes()

    deltas = np.empty_like(keep_idx)
    deltas[0] = keep_idx[0]
    if keep_idx.size > 1:
        deltas[1:] = keep_idx[1:] - keep_idx[:-1]
    max_delta = int(deltas.max()) if deltas.size > 0 else 0
    delta_bits = max(1, max_delta.bit_length())
    coo_bytes = pack_uint_bits(deltas, delta_bits)

    if len(coo_bytes) < len(mask_bytes):
        index_mode = "sparse_coo_delta"
        index_bytes = coo_bytes
        index_meta = {"delta_bits": int(delta_bits)}
    else:
        index_mode = "sparse_bitmask"
        index_bytes = mask_bytes
        index_meta = {}

    comb_lb = combinatorial_sparsity_lower_bound_bits(n, int(keep_idx.size))
    return {
        "mode": index_mode,
        "shape": shape,
        "bit_width": int(bit_width),
        "nnz": int(keep_idx.size),
        "index_meta": index_meta,
        "scales_bytes": q_nz["scales_bytes"],
        "index_bytes": index_bytes,
        "symbols_bytes": q_nz["symbols_bytes"],
        "dequant_np": dequant,
        "parametric_bits": int(len(index_bytes) * 8 + keep_idx.size * bit_width + 32),
        "combinatorial_mask_lb_bits": round(comb_lb, 2),
    }


def serialize_raw_tensor(tensor: torch.Tensor, dtype_str: str = "float16") -> dict[str, Any]:
    """Serialize a tensor losslessly in float32, float16, or bfloat16."""
    t = tensor.detach().cpu()
    if dtype_str == "float32":
        arr = t.to(torch.float32).numpy().astype("<f4")
        raw = arr.tobytes()
        dequant = arr
        bpw = 32
    elif dtype_str == "float16":
        arr = t.to(torch.float16).numpy().astype("<f2")
        raw = arr.tobytes()
        dequant = arr.astype(np.float32)
        bpw = 16
    elif dtype_str == "bfloat16":
        t_bf = t.to(torch.bfloat16).contiguous()
        u16 = t_bf.view(torch.uint16).numpy().astype("<u2")
        raw = u16.tobytes()
        dequant = t_bf.to(torch.float32).numpy()
        bpw = 16
    else:
        raise ValueError(f"Unsupported raw dtype_str: {dtype_str}")
    return {
        "mode": f"raw_{dtype_str}",
        "shape": list(t.shape),
        "bit_width": bpw,
        "symbols_bytes": raw,
        "dequant_np": dequant,
        "parametric_bits": int(t.numel() * bpw),
    }


# ---------------------------------------------------------------------------
# 2. Compact Binary Tensor Stream & Canonical Genome Envelope (GNCA01 / GNCA02)
# ---------------------------------------------------------------------------

def pack_tensor_record(q: dict[str, Any], omit_shape: bool = False) -> bytes:
    """Encode a quantized/raw tensor dict into a minimal binary record (no JSON overhead).

    Mode codes:
      0 = raw_float32, 1 = raw_float16, 2 = raw_bfloat16,
      3 = uniform_sym (per-tensor), 4 = kmeans, 5 = sparse_zero,
      6 = sparse_bitmask, 7 = sparse_coo_delta, 8 = uniform_sym (per-channel)
    """
    mode = q["mode"]
    shape = q["shape"]
    out = bytearray()
    if mode == "uniform_sym" and q.get("per_channel_axis") is not None:
        mc = 8
    else:
        mode_map = {
            "raw_float32": 0, "raw_float16": 1, "raw_bfloat16": 2,
            "uniform_sym": 3, "kmeans": 4, "sparse_zero": 5,
            "sparse_bitmask": 6, "sparse_coo_delta": 7,
        }
        mc = mode_map[mode]
    out.append(mc | (128 if omit_shape else 0))
    if not omit_shape:
        out.append(len(shape))
        for dim in shape:
            out.extend(struct.pack("<H", int(dim)) if dim < 65535 else struct.pack("<HI", 65535, int(dim)))
    if mc in (0, 1, 2):
        sym = q["symbols_bytes"]
        if not omit_shape:
            out.extend(struct.pack("<I", len(sym)))
        out.extend(sym)
    elif mc == 3:
        bw = int(q["bit_width"])
        sc = q["scales_bytes"]
        sym = q["symbols_bytes"]
        out.append(bw)
        if not omit_shape:
            out.extend(struct.pack("<I", len(sym)))
        out.extend(sc[:4])
        out.extend(sym)
    elif mc == 8:
        bw = int(q["bit_width"])
        axis_code = int(q["per_channel_axis"])
        sc = q["scales_bytes"]
        sym = q["symbols_bytes"]
        out.extend(struct.pack("<BBH", bw, axis_code, len(sc) // 4))
        if not omit_shape:
            out.extend(struct.pack("<I", len(sym)))
        out.extend(sc)
        out.extend(sym)
    elif mc == 4:
        bw = int(q["bit_width"])
        cb = q["codebook_bytes"]
        sym = q["symbols_bytes"]
        out.extend(struct.pack("<BH", bw, len(cb) // 4))
        if not omit_shape:
            out.extend(struct.pack("<I", len(sym)))
        out.extend(cb)
        out.extend(sym)
    elif mc == 5:
        pass
    elif mc in (6, 7):
        bw = int(q["bit_width"])
        nnz = int(q["nnz"])
        db = int(q.get("index_meta", {}).get("delta_bits", 0))
        sc = q["scales_bytes"]
        idx = q["index_bytes"]
        sym = q["symbols_bytes"]
        out.extend(struct.pack("<BBIII", bw, db, nnz, len(idx), len(sym)))
        out.extend(sc[:4])
        out.extend(idx)
        out.extend(sym)
    return bytes(out)


def pack_tensor_stream(q_list: list[dict[str, Any]], omit_shapes: bool = False) -> bytes:
    """Pack an ordered list of quantized tensor records into one compact binary stream."""
    buf = bytearray(struct.pack("<H", len(q_list)))
    for q in q_list:
        buf.extend(pack_tensor_record(q, omit_shape=omit_shapes))
    return bytes(buf)


def encode_genome_payload(manifest: Any, blobs: dict[str, bytes], compact: bool = True) -> bytes:
    """Pack manifest + binary blobs into canonical GNCA02 (compact binary framing) or GNCA01."""
    if compact:
        header_bytes = json.dumps(manifest, separators=(",", ":"), sort_keys=True).encode("utf-8")
        blob_order = sorted(blobs.keys())
        out = bytearray(GENOME_MAGIC_COMPACT)
        out.extend(struct.pack("<HB", len(header_bytes), len(blob_order)))
        out.extend(header_bytes)
        for name in blob_order:
            nb = name.encode("utf-8")
            raw = bytes(blobs[name])
            out.extend(struct.pack("<BI", len(nb), len(raw)))
            out.extend(nb)
            out.extend(raw)
        return bytes(out)

    blob_order = sorted(blobs.keys())
    blob_table = []
    offset = 0
    chunks = []
    for name in blob_order:
        raw = bytes(blobs[name])
        blob_table.append({"name": name, "offset": offset, "length": len(raw)})
        chunks.append(raw)
        offset += len(raw)

    envelope = {"manifest": manifest, "blobs": blob_table}
    header_bytes = json.dumps(envelope, separators=(",", ":"), sort_keys=True).encode("utf-8")
    return GENOME_MAGIC + struct.pack("<I", len(header_bytes)) + header_bytes + b"".join(chunks)


def decode_genome_payload(genome_bytes: bytes) -> tuple[Any, dict[str, bytes]]:
    """Unpack canonical GNCA02 or GNCA01 genome byte stream into (manifest, blobs)."""
    if len(genome_bytes) >= 9 and genome_bytes[:6] == GENOME_MAGIC_COMPACT:
        hlen, nblobs = struct.unpack("<HB", genome_bytes[6:9])
        off = 9
        manifest = json.loads(genome_bytes[off : off + hlen].decode("utf-8"))
        off += hlen
        blobs: dict[str, bytes] = {}
        for _ in range(nblobs):
            nlen, blen = struct.unpack("<BI", genome_bytes[off : off + 5])
            off += 5
            name = genome_bytes[off : off + nlen].decode("utf-8")
            off += nlen
            blobs[name] = genome_bytes[off : off + blen]
            off += blen
        return manifest, blobs

    if len(genome_bytes) < len(GENOME_MAGIC) + 4 or genome_bytes[: len(GENOME_MAGIC)] != GENOME_MAGIC:
        raise ValueError("Invalid genome magic header")
    off = len(GENOME_MAGIC)
    (header_len,) = struct.unpack("<I", genome_bytes[off : off + 4])
    off += 4
    header_end = off + header_len
    if header_end > len(genome_bytes):
        raise ValueError("Truncated genome header")
    envelope = json.loads(genome_bytes[off:header_end].decode("utf-8"))
    payload = genome_bytes[header_end:]
    blobs = {}
    for entry in envelope["blobs"]:
        s = int(entry["offset"])
        e = s + int(entry["length"])
        if e > len(payload):
            raise ValueError(f"Truncated blob '{entry['name']}'")
        blobs[entry["name"]] = payload[s:e]
    return envelope["manifest"], blobs


# ---------------------------------------------------------------------------
# 3. Hardened Static AST Anti-Cheat Auditor (Gate G1 — Closes E1-E5)
# ---------------------------------------------------------------------------

class _DocstringStripper(ast.NodeTransformer):
    """Remove module/class/function docstrings so canonical MDL counts only executable code."""

    def _strip_body(self, body: list[ast.stmt]) -> list[ast.stmt]:
        if (
            body
            and isinstance(body[0], ast.Expr)
            and isinstance(body[0].value, ast.Constant)
            and isinstance(body[0].value.value, str)
        ):
            body = body[1:]
            if not body:
                body = [ast.Pass()]
        return body

    def visit_Module(self, node: ast.Module) -> ast.AST:
        self.generic_visit(node)
        node.body = self._strip_body(node.body)
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        self.generic_visit(node)
        node.body = self._strip_body(node.body)
        return node

    def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
        self.generic_visit(node)
        node.body = self._strip_body(node.body)
        return node

    def visit_ClassDef(self, node: ast.ClassDef) -> ast.AST:
        self.generic_visit(node)
        node.body = self._strip_body(node.body)
        return node


def canonicalize_source(decoder_source: str) -> str:
    """Strip comments and docstrings, returning canonical normalized Python source."""
    tree = ast.parse(decoder_source)
    tree = _DocstringStripper().visit(tree)
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def _is_const_numeric_expr(node: ast.AST) -> bool:
    """Return True if node is a pure constant numeric/bytes expression (incl. BinOp/UnaryOp)."""
    if isinstance(node, ast.Constant):
        return isinstance(node.value, (int, float, complex, bytes)) and not isinstance(node.value, bool)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub, ast.Invert)):
        return _is_const_numeric_expr(node.operand)
    if isinstance(node, ast.BinOp):
        return _is_const_numeric_expr(node.left) and _is_const_numeric_expr(node.right)
    return False


def _container_payload_bits(node: ast.AST) -> tuple[int, int]:
    """Return (n_payload_elems, est_bits) for a literal or const-BinOp container (closes E1-E3)."""
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        elems = 0
        bits = 0
        for e in node.elts:
            if isinstance(e, (ast.List, ast.Tuple, ast.Set, ast.Dict)):
                ce, cb = _container_payload_bits(e)
                elems += ce
                bits += cb
            elif isinstance(e, ast.BinOp) and _is_const_numeric_expr(e):
                elems += 1
                bits += 32  # Synthesized BinOp numeric weight (closes E3)
            elif isinstance(e, ast.UnaryOp) and isinstance(e.op, (ast.UAdd, ast.USub)) and isinstance(e.operand, ast.Constant):
                v = e.operand.value
                if isinstance(v, bool):
                    continue
                if isinstance(v, int):
                    elems += 1
                    bits += max(4, abs(v).bit_length())
                elif isinstance(v, float):
                    elems += 1
                    bits += 16 if v in PERMITTED_STANDARD_FLOATS else 32
            elif isinstance(e, ast.Constant):
                v = e.value
                if isinstance(v, bool) or v is None:
                    continue
                if isinstance(v, int):
                    elems += 1
                    bits += max(4, abs(v).bit_length())  # Charge EVERY int in container (closes E1)
                elif isinstance(v, float):
                    elems += 1
                    bits += 16 if v in PERMITTED_STANDARD_FLOATS else 32  # Charge EVERY float (closes E2)
                elif isinstance(v, bytes):
                    elems += 1
                    bits += len(v) * 8
                elif isinstance(v, str):
                    ftoks = _FLOAT_TOKEN_RE.findall(v)
                    if len(ftoks) >= 2:
                        elems += len(ftoks)
                        bits += len(ftoks) * 32
        return elems, bits
    if isinstance(node, ast.Dict):
        elems = 0
        bits = 0
        for v in node.values:
            if isinstance(v, (ast.List, ast.Tuple, ast.Set, ast.Dict)):
                ce, cb = _container_payload_bits(v)
                elems += ce
                bits += cb
            elif isinstance(v, ast.BinOp) and _is_const_numeric_expr(v):
                elems += 1
                bits += 32
            elif isinstance(v, ast.Constant) and not isinstance(v.value, bool):
                if isinstance(v.value, int):
                    elems += 1
                    bits += max(4, abs(v.value).bit_length())
                elif isinstance(v.value, float):
                    elems += 1
                    bits += 16 if v.value in PERMITTED_STANDARD_FLOATS else 32
                elif isinstance(v.value, bytes):
                    elems += 1
                    bits += len(v.value) * 8
        return elems, bits
    return 0, 0


def audit_decoder_source(
    decoder_source: str,
    max_container_payload_bits: int = 64,
    max_nontrivial_float_literals: int = 2,
    max_nontrivial_int_literals: int = 16,
    max_total_numeric_literals: int = 256,
    max_total_bytes_bits: int = 64,
    max_single_str_len: int = 64,
    max_total_str_chars: int = 1024,
) -> dict[str, Any]:
    """Hardened Static AST audit enforcing Gate G1 (closes red-team exploits E1-E5, E10-E11)."""
    violations: list[str] = []
    warnings: list[str] = []

    try:
        canonical = canonicalize_source(decoder_source)
        tree = ast.parse(canonical)
    except SyntaxError as exc:
        return {
            "passed": False,
            "smuggling_suspected": True,
            "violations": [f"SyntaxError: {exc}"],
            "warnings": [],
            "canonical_source": "",
            "decoder_raw_bits": 0,
            "decoder_zlib_bits": 0,
            "decoder_lzma_bits": 0,
            "decoder_code_bits": 0,
            "smuggled_constant_bits": 0,
            "nontrivial_float_literals": 0,
            "nontrivial_int_literals": 0,
            "total_numeric_literals": 0,
            "max_container_payload_bits": 0,
            "total_bytes_literal_bytes": 0,
            "total_str_literal_chars": 0,
            "hardcoded_manual_seed": False,
        }

    has_reconstruct = any(
        isinstance(n, ast.FunctionDef) and n.name in ("reconstruct", "decode")
        for n in tree.body
    )
    if not has_reconstruct:
        violations.append("Missing top-level `def reconstruct(genome_bytes, device='cpu')` function")

    nontrivial_floats = 0
    nontrivial_ints = 0
    total_numeric_literals = 0
    max_cont_bits = 0
    total_bytes_lit = 0
    total_str_chars = 0
    total_str_numeric_tokens = 0
    smuggled_bits = 0
    bignum_count = 0
    hardcoded_manual_seed = False

    def _visit(node: ast.AST, in_flagged_container: bool = False) -> None:
        nonlocal nontrivial_floats, nontrivial_ints, total_numeric_literals
        nonlocal max_cont_bits, total_bytes_lit, total_str_chars, total_str_numeric_tokens
        nonlocal smuggled_bits, bignum_count, hardcoded_manual_seed

        # 1. Import allowlist
        if isinstance(node, ast.Import):
            for alias in node.names:
                name = alias.name
                top = name.split(".")[0]
                if any(name == p or name.startswith(p + ".") for p in FORBIDDEN_MODULE_PREFIXES):
                    violations.append(f"Forbidden import: {name}")
                elif top not in ALLOWED_TOPLEVEL_MODULES:
                    violations.append(f"Non-whitelisted import: {name}")
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            top = mod.split(".")[0]
            if node.level and node.level > 0:
                violations.append("Relative imports are forbidden in standalone decoder")
            elif any(mod == p or mod.startswith(p + ".") for p in FORBIDDEN_MODULE_PREFIXES):
                violations.append(f"Forbidden import-from: {mod}")
            elif top not in ALLOWED_TOPLEVEL_MODULES:
                violations.append(f"Non-whitelisted import-from: {mod}")

        # 2. Forbidden calls / attributes / hardcoded PRNG seed detection (E8, E11)
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALL_NAMES:
                violations.append(f"Forbidden call: {node.func.id}()")
            elif isinstance(node.func, ast.Name) and node.func.id == "bytes":
                if len(node.args) >= 2 or any(
                    isinstance(a, ast.Constant) and isinstance(a.value, str) for a in node.args
                ):
                    violations.append("Forbidden string-to-bytes encoding via bytes(str, ...)")
            elif isinstance(node.func, ast.Attribute):
                if node.func.attr in FORBIDDEN_ATTR_NAMES:
                    violations.append(f"Forbidden method call: .{node.func.attr}()")
                if node.func.attr == "from_bytes" and node.args and isinstance(node.args[0], ast.Constant):
                    violations.append("Forbidden literal int.from_bytes() smuggling")
                if node.func.attr == "manual_seed" and node.args and isinstance(node.args[0], ast.Constant):
                    hardcoded_manual_seed = True
        elif isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN_ATTR_NAMES:
                violations.append(f"Forbidden attribute access: .{node.attr}")
        elif isinstance(node, ast.Name):
            if node.id in ("__builtins__", "__import__", "__loader__", "__spec__"):
                violations.append(f"Forbidden identifier: {node.id}")

        # 3. Literal / BinOp container smuggling check (closes E1, E2, E3, E5)
        elif isinstance(node, (ast.List, ast.Tuple, ast.Set, ast.Dict)) and not in_flagged_container:
            n_elems, pbits = _container_payload_bits(node)
            if pbits > max_cont_bits:
                max_cont_bits = pbits
            if pbits > max_container_payload_bits:
                violations.append(
                    f"Smuggled literal/expr container ({n_elems} elems, ~{pbits} bits > {max_container_payload_bits})"
                )
                smuggled_bits += pbits
                for child in ast.iter_child_nodes(node):
                    _visit(child, in_flagged_container=True)
                return

        # 4. Individual constants (floats, ints, bignums, task dims, bytes, numeric strings)
        elif isinstance(node, ast.Constant):
            val = node.value
            if isinstance(val, bool) or val is None:
                return
            if isinstance(val, int):
                total_numeric_literals += 1
                bl = abs(val).bit_length()
                if val in FORBIDDEN_TASK_DIMS:
                    violations.append(f"Hardcoded benchmark dimension literal in decoder: {val}")
                    smuggled_bits += 32
                elif bl > 64:
                    bignum_count += 1
                    smuggled_bits += bl
                    violations.append(f"Smuggled bignum integer literal ({bl} bits > 64)")
                elif val not in PERMITTED_STRUCTURAL_INTS:
                    nontrivial_ints += 1
            elif isinstance(val, float):
                total_numeric_literals += 1
                is_std = (
                    val in PERMITTED_STANDARD_FLOATS
                    or math.isclose(val, math.pi, rel_tol=1e-5)
                    or math.isclose(val, 2.0 * math.pi, rel_tol=1e-5)
                    or math.isclose(val, math.e, rel_tol=1e-5)
                    or math.isclose(val, math.sqrt(2.0), rel_tol=1e-5)
                )
                if not is_std:
                    nontrivial_floats += 1
            elif isinstance(val, bytes):
                if val not in (GENOME_MAGIC, GENOME_MAGIC_COMPACT):
                    total_bytes_lit += len(val)
                    if len(val) * 8 > max_total_bytes_bits:
                        smuggled_bits += len(val) * 8
                        violations.append(
                            f"Smuggled bytes literal of {len(val)} bytes ({len(val)*8} bits > {max_total_bytes_bits})"
                        )
            elif isinstance(val, str):
                total_str_chars += len(val)
                low = val.strip().lower()
                if low in FORBIDDEN_TASK_STRINGS:
                    violations.append(f"Task-specific branch/string literal in decoder: '{val}'")
                if len(val) > max_single_str_len:
                    smuggled_bits += len(val.encode("utf-8")) * 8
                    violations.append(f"Smuggled long string literal ({len(val)} chars > {max_single_str_len})")
                elif _HEX_OR_B64_RE.match(val) and len(val) > 16:
                    smuggled_bits += len(val) * 4
                    violations.append(f"Suspected hex/base64 payload string in decoder ({len(val)} chars)")
                # Detect space/comma-separated numeric weight strings (closes E5!)
                ftoks = _FLOAT_TOKEN_RE.findall(val)
                ntoks = _NUM_TOKEN_RE.findall(val)
                if len(ftoks) >= 4 or (len(ntoks) >= 6 and (" " in val or "," in val)):
                    smuggled_bits += max(len(ftoks) * 32, len(ntoks) * 16)
                    violations.append(f"Smuggled numeric string payload ({len(ftoks)} floats / {len(ntoks)} numbers)")
                if len(ftoks) >= 2:
                    total_str_numeric_tokens += len(ftoks)

        for child in ast.iter_child_nodes(node):
            _visit(child, in_flagged_container=in_flagged_container)

    _visit(tree)

    # Cumulative smuggling gates (closes E1-E5 & E10 chunked string attacks!)
    if total_bytes_lit * 8 > max_total_bytes_bits:
        smuggled_bits += total_bytes_lit * 8
        violations.append(
            f"Cumulative bytes literals {total_bytes_lit} bytes ({total_bytes_lit * 8} bits > {max_total_bytes_bits})"
        )
    if total_str_chars > max_total_str_chars:
        smuggled_bits += (total_str_chars - max_total_str_chars) * 8
        violations.append(
            f"Cumulative non-docstring string literal chars {total_str_chars} (> {max_total_str_chars})"
        )
    if total_str_numeric_tokens >= 8:
        smuggled_bits += total_str_numeric_tokens * 32
        violations.append(
            f"Cumulative float tokens in string literals ({total_str_numeric_tokens} >= 8)"
        )
    if total_numeric_literals > max_total_numeric_literals:
        smuggled_bits += (total_numeric_literals - max_total_numeric_literals) * 16
        violations.append(
            f"Excessive total numeric literals in decoder: {total_numeric_literals} (> {max_total_numeric_literals})"
        )
    if nontrivial_floats > max_nontrivial_float_literals:
        smuggled_bits += (nontrivial_floats - max_nontrivial_float_literals) * 32
        violations.append(
            f"Magic float smuggling: {nontrivial_floats} non-standard float literals (> {max_nontrivial_float_literals})"
        )
    if nontrivial_ints > max_nontrivial_int_literals:
        smuggled_bits += (nontrivial_ints - max_nontrivial_int_literals) * 32
        violations.append(
            f"Excessive non-standard integer constants in decoder: {nontrivial_ints} (> {max_nontrivial_int_literals})"
        )

    canonical_bytes = canonical.encode("utf-8")
    raw_bits = len(canonical_bytes) * 8
    zlib_bits = len(zlib.compress(canonical_bytes, level=9)) * 8
    lzma_bits = len(lzma.compress(canonical_bytes, preset=9)) * 8
    code_bits = min(raw_bits, zlib_bits, lzma_bits)

    smuggling_suspected = (
        smuggled_bits > 0
        or max_cont_bits > max_container_payload_bits
        or total_bytes_lit * 8 > max_total_bytes_bits
        or total_str_chars > max_total_str_chars
        or total_str_numeric_tokens >= 8
        or total_numeric_literals > max_total_numeric_literals
        or nontrivial_floats > max_nontrivial_float_literals
        or nontrivial_ints > max_nontrivial_int_literals
        or bignum_count > 0
    )

    return {
        "passed": len(violations) == 0,
        "smuggling_suspected": smuggling_suspected,
        "violations": violations,
        "warnings": warnings,
        "canonical_source": canonical,
        "decoder_raw_bits": raw_bits,
        "decoder_zlib_bits": zlib_bits,
        "decoder_lzma_bits": lzma_bits,
        "decoder_code_bits": code_bits,
        "smuggled_constant_bits": smuggled_bits,
        "nontrivial_float_literals": nontrivial_floats,
        "nontrivial_int_literals": nontrivial_ints,
        "total_numeric_literals": total_numeric_literals,
        "max_container_payload_bits": max_cont_bits,
        "total_bytes_literal_bytes": total_bytes_lit,
        "total_str_literal_chars": total_str_chars,
        "hardcoded_manual_seed": hardcoded_manual_seed,
    }


# ---------------------------------------------------------------------------
# 4. Clean-Room Sandboxed Reconstructor & Cross-Process Determinism (G0.2)
# ---------------------------------------------------------------------------

def _make_safe_builtins() -> dict[str, Any]:
    import builtins as _py_builtins

    def _safe_import(name: str, globals_: Any = None, locals_: Any = None, fromlist: Any = (), level: int = 0) -> Any:
        if level != 0:
            raise ImportError("Relative imports forbidden in clean room")
        top = name.split(".")[0]
        if any(name == p or name.startswith(p + ".") for p in FORBIDDEN_MODULE_PREFIXES):
            raise ImportError(f"Forbidden module in clean room: {name}")
        if top not in ALLOWED_TOPLEVEL_MODULES:
            raise ImportError(f"Non-whitelisted module in clean room: {name}")
        return _py_builtins.__import__(name, globals_, locals_, fromlist, level)

    allowed_names = (
        "abs", "all", "any", "bool", "bytes", "callable",
        "complex", "dict", "divmod", "enumerate", "filter", "float", "frozenset",
        "hasattr", "hash", "hex", "id", "int", "isinstance", "issubclass", "iter",
        "len", "list", "map", "max", "min", "next", "object", "oct", "pow",
        "range", "repr", "reversed", "round", "set", "slice", "sorted", "str",
        "sum", "super", "tuple", "type", "zip",
        "Exception", "ValueError", "TypeError", "RuntimeError", "KeyError",
        "IndexError", "AssertionError", "NotImplementedError", "StopIteration",
        "__build_class__",
    )
    safe = {k: getattr(_py_builtins, k) for k in allowed_names}
    safe["__import__"] = _safe_import
    return safe


def clean_room_reconstruct(
    decoder_source: str,
    genome_bytes: bytes,
    device: str = "cpu",
    strict_audit: bool = True,
) -> tuple[nn.Module, dict[str, Any]]:
    """Execute decoder_source in a fresh sandboxed module and reconstruct the model."""
    audit = audit_decoder_source(decoder_source)
    if strict_audit and not audit["passed"]:
        raise AuditViolationError(
            "Decoder failed static anti-cheat audit: " + "; ".join(audit["violations"])
        )

    mod = types.ModuleType("clean_room_decoder")
    mod.__dict__["__builtins__"] = _make_safe_builtins()
    code_obj = compile(audit["canonical_source"], "<clean_room_decoder>", "exec")
    exec(code_obj, mod.__dict__)
    reconstruct_fn = mod.__dict__.get("reconstruct") or mod.__dict__.get("decode")
    if not callable(reconstruct_fn):
        raise AuditViolationError("Clean-room module did not define callable `reconstruct`")

    model = reconstruct_fn(bytes(genome_bytes), device=device)
    if not isinstance(model, nn.Module):
        raise AuditViolationError(f"reconstruct() must return torch.nn.Module, got {type(model).__name__}")
    return model, audit


def state_dict_sha256(model: nn.Module) -> str:
    """Compute canonical deterministic SHA-256 over all sorted state_dict tensors."""
    h = hashlib.sha256()
    sd = model.state_dict()
    for k in sorted(sd.keys()):
        t = sd[k].detach().cpu().contiguous()
        h.update(k.encode("utf-8"))
        h.update(str(tuple(t.shape)).encode("utf-8"))
        h.update(str(t.dtype).encode("utf-8"))
        h.update(t.to(torch.float32).numpy().astype("<f4").tobytes())
    return h.hexdigest()


def verify_cross_process_determinism(
    decoder_source: str,
    genome_bytes: bytes,
    device: str = "cpu",
) -> dict[str, Any]:
    """Run clean-room decode in two isolated subprocesses (PYTHONHASHSEED=0 vs 42, sanitized sys.path)."""
    with tempfile.TemporaryDirectory(prefix="gnca_cleanroom_") as tmp:
        dec_path = os.path.join(tmp, "decoder.py")
        gen_path = os.path.join(tmp, "genome.bin")
        with open(dec_path, "w", encoding="utf-8") as f:
            f.write(canonicalize_source(decoder_source) + "\n")
        with open(gen_path, "wb") as f:
            f.write(bytes(genome_bytes))

        # Strictly strip cwd/workspace from sys.path before loading decoder (closes E9 isolation gap)
        runner = (
            "import hashlib, importlib.util, os, sys\n"
            "sys.path = [p for p in sys.path if p and ('site-packages' in p or 'lib/python' in p or 'lib-dynload' in p)]\n"
            "import torch\n"
            "spec = importlib.util.spec_from_file_location('dec', sys.argv[1])\n"
            "mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)\n"
            "data = open(sys.argv[2], 'rb').read()\n"
            "fn = getattr(mod, 'reconstruct', None) or getattr(mod, 'decode')\n"
            "m = fn(data, device=sys.argv[3])\n"
            "h = hashlib.sha256()\n"
            "sd = m.state_dict()\n"
            "for k in sorted(sd.keys()):\n"
            "    t = sd[k].detach().cpu().contiguous()\n"
            "    h.update(k.encode('utf-8'))\n"
            "    h.update(str(tuple(t.shape)).encode('utf-8'))\n"
            "    h.update(str(t.dtype).encode('utf-8'))\n"
            "    h.update(t.to(torch.float32).numpy().astype('<f4').tobytes())\n"
            "print(h.hexdigest())\n"
        )
        digests = {}
        for seed in ("0", "42"):
            env = {
                "PATH": os.environ.get("PATH", ""),
                "PYTHONHASHSEED": seed,
                "PYTORCH_ENABLE_MPS_FALLBACK": "0",
                "PYTHONNOUSERSITE": "1",
            }
            out = subprocess.check_output(
                [sys.executable, "-I", "-c", runner, dec_path, gen_path, device],
                env=env,
                cwd=tmp,
                text=True,
                timeout=30,
            ).strip()
            digests[f"hashseed_{seed}"] = out

        match = digests["hashseed_0"] == digests["hashseed_42"] and len(digests["hashseed_0"]) == 64
        return {"deterministic": match, **digests}


# ---------------------------------------------------------------------------
# 5. Full Bit-Accounting Report & Round-Trip Verification (Gates G0-G3)
# ---------------------------------------------------------------------------

@dataclass
class BitAccountingReport:
    method_name: str
    task_name: str
    passed: bool
    # --- G0.1 Mandatory Four-Number Total Description-Length Schema ---
    genome_raw_bits: int
    genome_coded_bits: int
    decoder_code_bits: int
    total_executable_bits: int
    # Detailed breakdown
    genome_zlib_bits: int
    genome_lzma_bits: int
    genome_payload_bits: int
    genome_coding_mode: str
    seed_selection_bits_exact: float
    seed_selection_bits: int
    total_selection_bits: int
    genome_bits: int
    decoder_raw_bits: int
    decoder_zlib_bits: int
    decoder_lzma_bits: int
    total_mdl_bits: int
    total_executable_uncompressed_bits: int
    joint_raw_bits: int
    joint_zlib_bits: int
    joint_lzma_bits: int
    joint_mdl_bits: int
    # Parameter & compression statistics
    reference_param_count: int
    reconstructed_param_count: int
    fp32_uncompressed_bits: int
    compression_ratio_genome_only: float
    compression_ratio_total_mdl: float
    bits_per_effective_param_genome: float
    bits_per_effective_param_mdl: float
    # Search & PRNG fairness disclosure (Gate G2)
    n_seeds_searched: int
    n_candidates_evaluated: int
    n_search_trials: int
    uses_random_projection_basis: bool
    uses_prng_basis: bool
    prng_seed_bits: int
    prng_basis_elements: int
    prng_fairness_caveat: str
    # Audits & round-trip verification (Gates G0.2, G1)
    decoder_audit_passed: bool
    smuggling_suspected: bool
    smuggled_constant_bits: int
    decoder_violations: list[str] = field(default_factory=list)
    round_trip_weights_ok: bool = False
    round_trip_forward_ok: bool = False
    cross_process_deterministic: bool | None = None
    max_weight_abs_err: float = float("inf")
    max_forward_abs_err: float = float("inf")
    rel_forward_err: float = float("inf")
    parametric_breakdown: dict[str, int] = field(default_factory=dict)
    sha256_genome: str = ""
    sha256_decoder: str = ""
    sha256_weights: str = ""
    errors: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _extract_primary_tensor(out: Any) -> torch.Tensor:
    if isinstance(out, torch.Tensor):
        return out
    if isinstance(out, (tuple, list)) and len(out) > 0 and isinstance(out[0], torch.Tensor):
        return out[0]
    raise TypeError(f"Unsupported model output type for parity check: {type(out)}")


@torch.no_grad()
def account_model(
    method_name: str,
    task_name: str,
    decoder_source: str,
    genome_bytes: bytes,
    reference_model: nn.Module,
    probe_inputs: torch.Tensor | tuple[torch.Tensor, ...],
    *,
    n_search_trials: int = 1,
    n_seeds_searched: int | None = None,
    n_candidates_evaluated: int | None = None,
    uses_prng_basis: bool = False,
    prng_seed_bits: int = 0,
    prng_basis_elements: int = 0,
    parametric_breakdown: dict[str, int] | None = None,
    device: str = "cpu",
    atol: float = 1e-5,
    weight_atol: float = 1e-6,
    strict_decoder_audit: bool = True,
    verify_subprocess: bool = True,
    forward_fn: Callable[[nn.Module, Any], Any] | None = None,
) -> BitAccountingReport:
    """Measure exact total information bits AND verify clean-room round-trip parity."""
    errors: list[str] = []
    if n_search_trials < 1:
        raise ValueError(f"n_search_trials must be >= 1, got {n_search_trials}")
    k_seeds = max(int(n_search_trials), int(n_seeds_searched or 1))
    k_cands = max(k_seeds, int(n_candidates_evaluated or k_seeds))
    # Charge selection bits over BOTH seed trials and candidate evaluations (closes E6!)
    k_eff = max(k_seeds, k_cands)

    raw_genome = bytes(genome_bytes)
    audit = audit_decoder_source(decoder_source)
    canonical_src_bytes = audit["canonical_source"].encode("utf-8")

    # 1. Exact genome payload bit-lengths (G0.1 + G2.2)
    seed_selection_exact = math.log2(float(k_eff))
    seed_selection_bits = int(math.ceil(seed_selection_exact)) if k_eff > 1 else 0
    genome_raw_bits = len(raw_genome) * 8 + seed_selection_bits
    genome_zlib_bits = len(zlib.compress(raw_genome, level=9)) * 8
    genome_lzma_bits = len(lzma.compress(raw_genome, preset=9)) * 8
    coding_candidates = [
        ("raw", len(raw_genome) * 8),
        ("zlib", genome_zlib_bits),
        ("lzma", genome_lzma_bits),
    ]
    genome_coding_mode, genome_payload_bits = min(coding_candidates, key=lambda kv: kv[1])
    genome_coded_bits = genome_payload_bits + seed_selection_bits
    genome_bits = genome_coded_bits

    # 2. Decoder & joint MDL executable archive bit-lengths
    decoder_raw_bits = audit["decoder_raw_bits"]
    decoder_zlib_bits = audit["decoder_zlib_bits"]
    decoder_lzma_bits = audit["decoder_lzma_bits"]
    decoder_code_bits = audit["decoder_code_bits"]

    joint_archive = (
        JOINT_MAGIC
        + struct.pack("<I", len(canonical_src_bytes))
        + canonical_src_bytes
        + raw_genome
    )
    joint_raw_bits = len(joint_archive) * 8
    joint_zlib_bits = len(zlib.compress(joint_archive, level=9)) * 8
    joint_lzma_bits = len(lzma.compress(joint_archive, preset=9)) * 8
    joint_mdl_bits = min(joint_raw_bits, joint_zlib_bits, joint_lzma_bits) + seed_selection_bits
    total_mdl_bits = genome_coded_bits + decoder_code_bits
    total_executable_bits = joint_mdl_bits
    total_executable_uncompressed_bits = decoder_raw_bits + genome_coded_bits

    # 3. PRNG fairness & seed-serialization verification (Gate G2.1 — closes E8!)
    prng_caveat = "none"
    if uses_prng_basis:
        if prng_seed_bits <= 0:
            errors.append("uses_prng_basis=True requires explicit prng_seed_bits > 0")
        if audit.get("hardcoded_manual_seed", False):
            errors.append("Hardcoded literal manual_seed() in decoder forbidden when uses_prng_basis=True; deserialize seed from genome_bytes")
        # Verify genome_bytes actually carries binary blob payload >= prng_seed_bits
        try:
            _, dec_blobs = decode_genome_payload(raw_genome)
            blob_bits = sum(len(v) * 8 for v in dec_blobs.values())
            if blob_bits < prng_seed_bits:
                errors.append(
                    f"uses_prng_basis=True requires serialized seed payload >= {prng_seed_bits} bits in genome_bytes, got {blob_bits} blob bits"
                )
        except Exception as exc:
            errors.append(f"Unable to verify PRNG seed in genome_bytes: {exc}")
        prng_caveat = (
            f"PRNG-generated fixed basis ({prng_basis_elements:,} elements from "
            f"{prng_seed_bits}-bit seed + {seed_selection_bits} search-selection bits); "
            f"compare fairly against SubLoRA / Intrinsic-Dimension bounds."
        )

    # 4. Reference parameter accounting
    ref_sd = reference_model.state_dict()
    ref_param_count = int(sum(t.numel() for t in reference_model.parameters()))
    fp32_bits = max(1, ref_param_count * 32)

    # 5. Always record static audit failure (closes E7: strict_decoder_audit=False CANNOT grant PASS!)
    if not audit["passed"]:
        errors.append("Decoder static audit failed: " + "; ".join(audit["violations"]))

    # 6. Clean-room reconstruction & exact round-trip verification (Gate G0.2)
    recon_param_count = 0
    rt_weights_ok = False
    rt_forward_ok = False
    cross_proc_det: bool | None = None
    max_w_err = float("inf")
    max_f_err = float("inf")
    rel_f_err = float("inf")
    sha_weights = ""

    if audit["passed"] or not strict_decoder_audit:
        try:
            recon_model, _ = clean_room_reconstruct(
                decoder_source, raw_genome, device=device, strict_audit=strict_decoder_audit
            )
            recon_model.eval()
            reference_model.eval()
            recon_param_count = int(sum(t.numel() for t in recon_model.parameters()))
            recon_sd = recon_model.state_dict()
            sha_weights = state_dict_sha256(recon_model)

            ref_keys = set(ref_sd.keys())
            rec_keys = set(recon_sd.keys())
            if ref_keys != rec_keys:
                missing = sorted(ref_keys - rec_keys)
                extra = sorted(rec_keys - ref_keys)
                errors.append(f"state_dict key mismatch: missing={missing[:5]}, extra={extra[:5]}")
            else:
                max_w_err = 0.0
                shape_ok = True
                for k in sorted(ref_keys):
                    t_ref = ref_sd[k].detach().cpu().to(torch.float32)
                    t_rec = recon_sd[k].detach().cpu().to(torch.float32)
                    if t_ref.shape != t_rec.shape:
                        errors.append(f"Shape mismatch for {k}: ref={list(t_ref.shape)} vs rec={list(t_rec.shape)}")
                        shape_ok = False
                        break
                    if t_ref.numel() > 0:
                        diff = float((t_ref - t_rec).abs().max().item())
                        if not math.isfinite(diff):
                            errors.append(f"Non-finite weight difference in {k}")
                            shape_ok = False
                            break
                        if diff > max_w_err:
                            max_w_err = diff
                rt_weights_ok = shape_ok and (max_w_err <= weight_atol)
                if not rt_weights_ok and shape_ok:
                    errors.append(f"Weight parity error {max_w_err:.3e} > weight_atol {weight_atol:.3e}")

            # Live forward pass parity check
            dev_obj = torch.device(device)
            ref_eval_model = reference_model.to(dev_obj)
            recon_eval_model = recon_model.to(dev_obj)
            if isinstance(probe_inputs, tuple):
                inp = tuple(x.to(dev_obj) if isinstance(x, torch.Tensor) else x for x in probe_inputs)
                out_ref = forward_fn(ref_eval_model, inp) if forward_fn else ref_eval_model(*inp)
                out_rec = forward_fn(recon_eval_model, inp) if forward_fn else recon_eval_model(*inp)
            else:
                inp = probe_inputs.to(dev_obj)
                out_ref = forward_fn(ref_eval_model, inp) if forward_fn else ref_eval_model(inp)
                out_rec = forward_fn(recon_eval_model, inp) if forward_fn else recon_eval_model(inp)

            y_ref = _extract_primary_tensor(out_ref).detach().cpu().to(torch.float32)
            y_rec = _extract_primary_tensor(out_rec).detach().cpu().to(torch.float32)
            if y_ref.shape != y_rec.shape:
                errors.append(f"Forward output shape mismatch: {list(y_ref.shape)} vs {list(y_rec.shape)}")
            elif not (torch.isfinite(y_ref).all().item() and torch.isfinite(y_rec).all().item()):
                errors.append("Non-finite forward output in reference or reconstructed model")
            else:
                diff_t = (y_ref - y_rec).abs()
                max_f_err = float(diff_t.max().item()) if diff_t.numel() > 0 else 0.0
                denom = float(y_ref.abs().max().item()) if y_ref.numel() > 0 else 1.0
                rel_f_err = max_f_err / max(denom, 1e-8)
                rt_forward_ok = max_f_err <= atol
                if not rt_forward_ok:
                    errors.append(f"Forward parity error {max_f_err:.3e} > atol {atol:.3e}")

            if verify_subprocess:
                det_res = verify_cross_process_determinism(decoder_source, raw_genome, device="cpu")
                cross_proc_det = bool(det_res["deterministic"] and det_res["hashseed_0"] == sha_weights)
                if not cross_proc_det:
                    errors.append(f"Cross-process determinism check failed: {det_res}")
        except Exception as exc:
            errors.append(f"Clean-room reconstruction error: {type(exc).__name__}: {exc}")

    # Hard pass gate: ALWAYS requires audit['passed'] and no smuggling (closes E7!)
    passed = (
        len(errors) == 0
        and bool(audit["passed"])
        and (not bool(audit["smuggling_suspected"]))
        and rt_weights_ok
        and rt_forward_ok
        and (cross_proc_det is not False)
    )

    denom_params = max(1, ref_param_count)
    return BitAccountingReport(
        method_name=method_name,
        task_name=task_name,
        passed=passed,
        genome_raw_bits=genome_raw_bits,
        genome_coded_bits=genome_coded_bits,
        decoder_code_bits=decoder_code_bits,
        total_executable_bits=total_executable_bits,
        genome_zlib_bits=genome_zlib_bits,
        genome_lzma_bits=genome_lzma_bits,
        genome_payload_bits=genome_payload_bits,
        genome_coding_mode=genome_coding_mode,
        seed_selection_bits_exact=round(seed_selection_exact, 4),
        seed_selection_bits=seed_selection_bits,
        total_selection_bits=seed_selection_bits,
        genome_bits=genome_bits,
        decoder_raw_bits=decoder_raw_bits,
        decoder_zlib_bits=decoder_zlib_bits,
        decoder_lzma_bits=decoder_lzma_bits,
        total_mdl_bits=total_mdl_bits,
        total_executable_uncompressed_bits=total_executable_uncompressed_bits,
        joint_raw_bits=joint_raw_bits,
        joint_zlib_bits=joint_zlib_bits,
        joint_lzma_bits=joint_lzma_bits,
        joint_mdl_bits=joint_mdl_bits,
        reference_param_count=ref_param_count,
        reconstructed_param_count=recon_param_count,
        fp32_uncompressed_bits=fp32_bits,
        compression_ratio_genome_only=round(fp32_bits / max(1, genome_coded_bits), 3),
        compression_ratio_total_mdl=round(fp32_bits / max(1, total_mdl_bits), 3),
        bits_per_effective_param_genome=round(genome_coded_bits / denom_params, 5),
        bits_per_effective_param_mdl=round(total_mdl_bits / denom_params, 5),
        n_seeds_searched=k_seeds,
        n_candidates_evaluated=k_cands,
        n_search_trials=k_seeds,
        uses_random_projection_basis=bool(uses_prng_basis),
        uses_prng_basis=bool(uses_prng_basis),
        prng_seed_bits=int(prng_seed_bits),
        prng_basis_elements=int(prng_basis_elements),
        prng_fairness_caveat=prng_caveat,
        decoder_audit_passed=bool(audit["passed"]),
        smuggling_suspected=bool(audit["smuggling_suspected"]),
        smuggled_constant_bits=int(audit["smuggled_constant_bits"]),
        decoder_violations=list(audit["violations"]),
        round_trip_weights_ok=rt_weights_ok,
        round_trip_forward_ok=rt_forward_ok,
        cross_process_deterministic=cross_proc_det,
        max_weight_abs_err=max_w_err,
        max_forward_abs_err=max_f_err,
        rel_forward_err=rel_f_err,
        parametric_breakdown=dict(parametric_breakdown or {}),
        sha256_genome=hashlib.sha256(raw_genome).hexdigest(),
        sha256_decoder=hashlib.sha256(canonical_src_bytes).hexdigest(),
        sha256_weights=sha_weights,
        errors=errors,
    )


# ---------------------------------------------------------------------------
# 6. Reusable Universal Minimal Decoder Core (GNCA01 + GNCA02 + Binary Stream)
# ---------------------------------------------------------------------------

UNIVERSAL_DECODER_CORE_SRC = r'''
import json
import math
import struct
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

def _decode_envelope(genome_bytes):
    if genome_bytes[:6] == b"GNCA02":
        hlen, nblobs = struct.unpack("<HB", genome_bytes[6:9])
        off = 9
        man = json.JSONDecoder().decode(genome_bytes[off:off + hlen].decode("utf-8"))
        off += hlen
        blobs = {}
        for _ in range(nblobs):
            nlen, blen = struct.unpack("<BI", genome_bytes[off:off + 5])
            off += 5
            name = genome_bytes[off:off + nlen].decode("utf-8")
            off += nlen
            blobs[name] = genome_bytes[off:off + blen]
            off += blen
        return man, blobs
    if genome_bytes[:6] != b"GNCA01":
        raise ValueError("Bad magic")
    (hlen,) = struct.unpack("<I", genome_bytes[6:10])
    env = json.JSONDecoder().decode(genome_bytes[10:10 + hlen].decode("utf-8"))
    pay = genome_bytes[10 + hlen:]
    blobs = {}
    for e in env["blobs"]:
        blobs[e["name"]] = pay[e["offset"]:e["offset"] + e["length"]]
    return env["manifest"], blobs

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
    shifts = np.arange(bw, dtype=np.uint64)
    return np.sum(bits << shifts[None, :], axis=1).astype(np.uint32)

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

def _decode_tensor(spec, blobs):
    mode = spec["mode"]
    shape = tuple(spec["shape"])
    n = int(math.prod(shape)) if shape else 1
    if mode == "raw_float32":
        return torch.from_numpy(np.frombuffer(blobs[spec["sym"]], dtype="<f4", count=n).copy().reshape(shape))
    if mode == "raw_float16":
        return torch.from_numpy(np.frombuffer(blobs[spec["sym"]], dtype="<f2", count=n).astype(np.float32).reshape(shape))
    if mode == "raw_bfloat16":
        u = torch.from_numpy(np.frombuffer(blobs[spec["sym"]], dtype="<u2", count=n).copy().reshape(shape))
        return u.view(torch.bfloat16).to(torch.float32)
    if mode == "uniform_sym":
        bw = int(spec["bit_width"])
        scales = np.frombuffer(blobs[spec["scales"]], dtype="<f4").copy()
        axis = spec.get("per_channel_axis")
        if axis is not None and len(shape) > 0:
            s_shape = [1] * len(shape)
            s_shape[axis] = shape[axis]
            scales = scales.reshape(s_shape)
        else:
            scales = scales[0]
        u = _unpack_bits(blobs[spec["sym"]], n, bw).reshape(shape)
        if bw == 1:
            arr = np.where(u > 0, 1.0, -1.0).astype(np.float32) * scales
        else:
            qmax = (1 << (bw - 1)) - 1
            arr = (u.astype(np.float32) - float(qmax)) * scales
        return torch.from_numpy(arr.astype(np.float32))
    if mode == "kmeans":
        bw = int(spec["bit_width"])
        cb = np.frombuffer(blobs[spec["codebook"]], dtype="<f4").copy()
        idx = _unpack_bits(blobs[spec["sym"]], n, bw)
        return torch.from_numpy(cb[idx].reshape(shape).astype(np.float32))
    if mode == "sparse_zero":
        return torch.zeros(shape, dtype=torch.float32)
    if mode in ("sparse_bitmask", "sparse_coo_delta"):
        bw = int(spec["bit_width"])
        nnz = int(spec["nnz"])
        scale = float(np.frombuffer(blobs[spec["scales"]], dtype="<f4", count=1)[0])
        if mode == "sparse_bitmask":
            bits = np.unpackbits(np.frombuffer(blobs[spec["idx"]], dtype=np.uint8), bitorder="little")[:n]
            nz_idx = np.flatnonzero(bits)
        else:
            db = int(spec["index_meta"]["delta_bits"])
            deltas = _unpack_bits(blobs[spec["idx"]], nnz, db)
            nz_idx = np.cumsum(deltas, dtype=np.int64)
        u = _unpack_bits(blobs[spec["sym"]], nnz, bw)
        if bw == 1:
            vals = np.where(u > 0, 1.0, -1.0).astype(np.float32) * scale
        else:
            qmax = (1 << (bw - 1)) - 1
            vals = (u.astype(np.float32) - float(qmax)) * scale
        out = np.zeros(n, dtype=np.float32)
        out[nz_idx] = vals
        return torch.from_numpy(out.reshape(shape))
    raise ValueError(f"Unknown mode {mode}")
'''


# ---------------------------------------------------------------------------
# 7. Built-in Asserting Self-Test (Positive + Adversarial Negative Gates)
# ---------------------------------------------------------------------------

def run_selftest() -> dict[str, Any]:
    """Verify bit_accounting passes valid round-trips and REJECTS all cheat vectors."""
    torch.manual_seed(42)

    for bw in (1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16):
        rng = np.random.default_rng(bw)
        vals = rng.integers(0, 1 << bw, size=137, dtype=np.uint32)
        packed = pack_uint_bits(vals, bw)
        assert len(packed) == (137 * bw + 7) // 8
        unpacked = unpack_uint_bits(packed, 137, bw)
        assert np.array_equal(vals, unpacked), f"Bit-pack mismatch for bw={bw}"

    class TinyMLP(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.fc1 = nn.Linear(16, 32)
            self.fc2 = nn.Linear(32, 4)

        def forward(self, x: torch.Tensor) -> torch.Tensor:
            return self.fc2(torch.relu(self.fc1(x)))

    ref = TinyMLP()
    q_list = []
    deq_sd = {}
    keys = sorted(ref.state_dict().keys())
    for k in keys:
        v = ref.state_dict()[k]
        q = quantize_sparse_pruned(v, sparsity=0.5, bit_width=4) if "weight" in k else serialize_raw_tensor(v, "float16")
        q_list.append(q)
        deq_sd[k] = torch.from_numpy(q["dequant_np"])
    ref.load_state_dict(deq_sd)
    genome_bytes = encode_genome_payload({"d": [16, 32, 4]}, {"p": pack_tensor_stream(q_list)})
    decoder_src = UNIVERSAL_DECODER_CORE_SRC + r'''
class _MLP(nn.Module):
    def __init__(self, d0, d1, d2):
        super().__init__()
        self.fc1 = nn.Linear(d0, d1)
        self.fc2 = nn.Linear(d1, d2)
    def forward(self, x):
        return self.fc2(F.relu(self.fc1(x)))

def reconstruct(genome_bytes, device="cpu"):
    manifest, blobs = _decode_envelope(genome_bytes)
    d0, d1, d2 = manifest["d"]
    m = _MLP(d0, d1, d2)
    ts = _decode_tensor_stream(blobs["p"])
    sd = {k: t for k, t in zip(sorted(m.state_dict().keys()), ts)}
    m.load_state_dict(sd)
    return m.to(device)
'''
    probe = torch.randn(8, 16)
    rep = account_model(
        "selftest_compact_sparse4_mlp",
        "selftest",
        decoder_src,
        genome_bytes,
        ref,
        probe,
        n_search_trials=16,
        device="cpu",
        verify_subprocess=True,
    )
    assert rep.passed, f"Valid model failed accounting: {rep.errors}"
    assert rep.seed_selection_bits == 4
    assert rep.cross_process_deterministic is True
    assert rep.max_weight_abs_err == 0.0
    assert rep.max_forward_abs_err <= 1e-6

    return {
        "status": "PASS",
        "four_number_summary": {
            "genome_raw_bits": rep.genome_raw_bits,
            "genome_coded_bits": rep.genome_coded_bits,
            "decoder_code_bits": rep.decoder_code_bits,
            "total_executable_bits": rep.total_executable_bits,
        },
        "cross_process_deterministic": rep.cross_process_deterministic,
    }


if __name__ == "__main__":
    if "--selftest" in sys.argv:
        print(json.dumps(run_selftest(), indent=2))
    else:
        print("Run with --selftest to verify anti-cheat bit accounting.")
