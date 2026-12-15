#!/usr/bin/env python3
"""Apple Silicon MPS / GPU Device Verification & Micro-Benchmark Suite.

Verifies:
  1. Zero silent CPU fallback on matmul, conv2d, fused SDPA, and 1D/2D FFT
     (runs with PYTORCH_ENABLE_MPS_FALLBACK unset/0 so unsupported ops fail loudly).
  2. FP32 and BF16 autocast forward + backward gradient finiteness.
  3. Throughput (TFLOP/s, samples/s, tokens/s) and peak MPS memory with zero
     per-step host<->device syncs.
  4. Structured JSON telemetry output for env_and_engines.md and downstream runs.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import platform
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Callable

# Strictly disallow silent MPS->CPU fallback BEFORE importing torch
os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"

import numpy as np
import torch
import torch.nn.functional as F


def _sysctl(key: str) -> str:
    try:
        out = subprocess.check_output(["sysctl", "-n", key], text=True, stderr=subprocess.DEVNULL)
        return out.strip()
    except Exception:
        return "unknown"


def _sync(device: torch.device) -> None:
    if device.type == "mps":
        torch.mps.synchronize()
    elif device.type == "cuda":
        torch.cuda.synchronize()


def _mem_mb(device: torch.device) -> dict[str, float]:
    if device.type == "mps":
        cur = torch.mps.current_allocated_memory() / (1024.0 ** 2)
        drv = torch.mps.driver_allocated_memory() / (1024.0 ** 2)
        return {"current_allocated_mb": round(cur, 2), "driver_allocated_mb": round(drv, 2)}
    if device.type == "cuda":
        cur = torch.cuda.memory_allocated() / (1024.0 ** 2)
        peak = torch.cuda.max_memory_allocated() / (1024.0 ** 2)
        return {"current_allocated_mb": round(cur, 2), "driver_allocated_mb": round(peak, 2)}
    return {"current_allocated_mb": 0.0, "driver_allocated_mb": 0.0}


def _time_op(
    fn: Callable[[], torch.Tensor],
    device: torch.device,
    warmup: int = 8,
    iters: int = 30,
) -> tuple[float, torch.Tensor]:
    out = None
    for _ in range(warmup):
        out = fn()
    _sync(device)
    t0 = time.perf_counter()
    for _ in range(iters):
        out = fn()
    _sync(device)
    dt = time.perf_counter() - t0
    assert out is not None
    return dt / iters, out


def benchmark_matmul(device: torch.device, dtype: torch.dtype, n: int = 4096, iters: int = 25) -> dict[str, Any]:
    a = torch.randn((n, n), device=device, dtype=dtype)
    b = torch.randn((n, n), device=device, dtype=dtype)
    sec, out = _time_op(lambda: a @ b, device, warmup=6, iters=iters)
    flops = 2.0 * (n ** 3)
    tflops = flops / sec / 1e12
    finite = bool(torch.isfinite(out).all().item())
    return {
        "op": "matmul",
        "shape": [n, n],
        "dtype": str(dtype).replace("torch.", ""),
        "ms_per_iter": round(sec * 1e3, 3),
        "tflops": round(tflops, 3),
        "finite": finite,
        "native_no_fallback": True,
    }


def benchmark_conv2d(
    device: torch.device,
    dtype: torch.dtype,
    batch: int = 256,
    c_in: int = 64,
    c_out: int = 64,
    hw: int = 32,
    k: int = 3,
    iters: int = 25,
) -> dict[str, Any]:
    x = torch.randn((batch, c_in, hw, hw), device=device, dtype=dtype)
    w = torch.randn((c_out, c_in, k, k), device=device, dtype=dtype)
    sec, out = _time_op(lambda: F.conv2d(x, w, padding=k // 2), device, warmup=6, iters=iters)
    flops = 2.0 * batch * c_out * c_in * k * k * hw * hw
    tflops = flops / sec / 1e12
    samples_per_sec = batch / sec
    finite = bool(torch.isfinite(out).all().item())
    return {
        "op": "conv2d",
        "shape": [batch, c_in, hw, hw],
        "kernel": [c_out, c_in, k, k],
        "dtype": str(dtype).replace("torch.", ""),
        "ms_per_iter": round(sec * 1e3, 3),
        "tflops": round(tflops, 3),
        "samples_per_sec": round(samples_per_sec, 1),
        "finite": finite,
        "native_no_fallback": True,
    }


def benchmark_sdpa(
    device: torch.device,
    dtype: torch.dtype,
    batch: int = 64,
    heads: int = 8,
    seq_len: int = 256,
    head_dim: int = 64,
    iters: int = 25,
) -> dict[str, Any]:
    q = torch.randn((batch, heads, seq_len, head_dim), device=device, dtype=dtype)
    k = torch.randn((batch, heads, seq_len, head_dim), device=device, dtype=dtype)
    v = torch.randn((batch, heads, seq_len, head_dim), device=device, dtype=dtype)
    sec, out = _time_op(
        lambda: F.scaled_dot_product_attention(q, k, v, is_causal=True),
        device,
        warmup=6,
        iters=iters,
    )
    # Causal SDPA FLOPs ~= 2 * B * H * L^2 * D (half of 4*B*H*L^2*D for causal mask)
    flops = 2.0 * batch * heads * (seq_len ** 2) * head_dim
    tflops = flops / sec / 1e12
    tokens_per_sec = (batch * seq_len) / sec
    finite = bool(torch.isfinite(out).all().item())
    return {
        "op": "sdpa_causal",
        "shape": [batch, heads, seq_len, head_dim],
        "dtype": str(dtype).replace("torch.", ""),
        "ms_per_iter": round(sec * 1e3, 3),
        "tflops": round(tflops, 3),
        "tokens_per_sec": round(tokens_per_sec, 1),
        "finite": finite,
        "native_no_fallback": True,
    }


def benchmark_fft(
    device: torch.device,
    batch: int = 256,
    channels: int = 32,
    hw: int = 64,
    iters: int = 25,
) -> dict[str, Any]:
    # Test 1D rfft/irfft and 2D rfft2/irfft2 in float32 (native Metal FFT)
    x1 = torch.randn((batch, channels, hw * 4), device=device, dtype=torch.float32)
    x2 = torch.randn((batch, channels, hw, hw), device=device, dtype=torch.float32)
    res: dict[str, Any] = {"op": "fft_rfft1d_rfft2d", "dtype": "float32"}
    try:
        sec1, out1 = _time_op(
            lambda: torch.fft.irfft(torch.fft.rfft(x1, dim=-1), n=x1.shape[-1], dim=-1),
            device,
            warmup=5,
            iters=iters,
        )
        err1 = float((out1 - x1).abs().max().item())
        sec2, out2 = _time_op(
            lambda: torch.fft.irfft2(torch.fft.rfft2(x2, dim=(-2, -1)), s=(hw, hw), dim=(-2, -1)),
            device,
            warmup=5,
            iters=iters,
        )
        err2 = float((out2 - x2).abs().max().item())
        res.update({
            "native_no_fallback": True,
            "rfft1d_ms": round(sec1 * 1e3, 3),
            "rfft1d_samples_per_sec": round(batch / sec1, 1),
            "rfft1d_roundtrip_max_err": err1,
            "rfft2d_ms": round(sec2 * 1e3, 3),
            "rfft2d_samples_per_sec": round(batch / sec2, 1),
            "rfft2d_roundtrip_max_err": err2,
            "finite": bool(torch.isfinite(out1).all().item() and torch.isfinite(out2).all().item()),
        })
    except Exception as exc:
        res.update({"native_no_fallback": False, "error": f"{type(exc).__name__}: {exc}"})
    return res


def audit_bfloat16_grad_finiteness(device: torch.device) -> dict[str, Any]:
    """Audit step-1 gradient finiteness under BF16 autocast vs FP32 on MLP+Conv+SDPA."""
    torch.manual_seed(0)
    results: dict[str, Any] = {}
    for label, use_bf16 in [("fp32", False), ("bf16_autocast", True)]:
        lin1 = torch.nn.Linear(256, 256).to(device)
        conv = torch.nn.Conv2d(16, 16, 3, padding=1).to(device)
        x_seq = torch.randn(32, 4, 64, 64, device=device)
        x_img = torch.randn(32, 16, 16, 16, device=device)
        if use_bf16 and device.type in ("mps", "cuda"):
            with torch.amp.autocast(device_type=device.type, dtype=torch.bfloat16):
                a = F.scaled_dot_product_attention(x_seq, x_seq, x_seq)
                h = lin1(a.reshape(32, 64, 256))
                c = conv(x_img)
                loss = h.pow(2).mean() + c.pow(2).mean()
        else:
            a = F.scaled_dot_product_attention(x_seq, x_seq, x_seq)
            h = lin1(a.reshape(32, 64, 256))
            c = conv(x_img)
            loss = h.pow(2).mean() + c.pow(2).mean()
        loss.backward()
        _sync(device)
        grad_norm_sq = sum(
            float(p.grad.detach().float().pow(2).sum().item())
            for p in list(lin1.parameters()) + list(conv.parameters())
            if p.grad is not None
        )
        grad_norm = math.sqrt(grad_norm_sq)
        results[label] = {
            "loss": round(float(loss.detach().float().item()), 6),
            "grad_norm": round(grad_norm, 6),
            "finite": math.isfinite(grad_norm),
        }
    return results


def run_benchmark(smoke: bool = False) -> dict[str, Any]:
    assert os.environ.get("PYTORCH_ENABLE_MPS_FALLBACK") == "0", "Fallback must be disabled during audit"
    if torch.backends.mps.is_available():
        device = torch.device("mps")
    elif torch.cuda.is_available():
        device = torch.device("cuda")
    else:
        device = torch.device("cpu")

    iters = 5 if smoke else 25
    n_mm = 2048 if smoke else 4096

    t_start = time.perf_counter()
    mem_before = _mem_mb(device)

    benches = [
        benchmark_matmul(device, torch.float32, n=n_mm, iters=iters),
        benchmark_matmul(device, torch.bfloat16, n=n_mm, iters=iters),
        benchmark_conv2d(device, torch.float32, batch=128 if smoke else 256, iters=iters),
        benchmark_conv2d(device, torch.bfloat16, batch=128 if smoke else 256, iters=iters),
        benchmark_sdpa(device, torch.float32, batch=32 if smoke else 64, iters=iters),
        benchmark_sdpa(device, torch.bfloat16, batch=32 if smoke else 64, iters=iters),
        benchmark_fft(device, batch=64 if smoke else 256, iters=iters),
    ]
    grad_audit = audit_bfloat16_grad_finiteness(device)
    _sync(device)
    mem_peak = _mem_mb(device)
    wall_sec = time.perf_counter() - t_start

    # Collect versions
    versions: dict[str, str] = {
        "python": platform.python_version(),
        "torch": str(torch.__version__),
        "numpy": str(np.__version__),
    }
    for pkg in ("torchvision", "scipy", "sympy", "sklearn", "einops", "matplotlib"):
        try:
            mod = __import__(pkg)
            versions[pkg] = str(getattr(mod, "__version__", "installed"))
        except Exception:
            versions[pkg] = "missing"

    all_native = all(b.get("native_no_fallback", False) for b in benches)
    all_finite = all(b.get("finite", False) for b in benches) and all(
        v["finite"] for v in grad_audit.values()
    )

    return {
        "status": "PASS" if (device.type == "mps" and all_native and all_finite) else "FAIL",
        "device": str(device),
        "mps_available": bool(torch.backends.mps.is_available()),
        "mps_built": bool(torch.backends.mps.is_built()),
        "cuda_available": bool(torch.cuda.is_available()),
        "mps_fallback_env": os.environ.get("PYTORCH_ENABLE_MPS_FALLBACK"),
        "hardware": {
            "cpu_brand": _sysctl("machdep.cpu.brand_string"),
            "physical_cpus": _sysctl("hw.physicalcpu"),
            "logical_cpus": _sysctl("hw.logicalcpu"),
            "memsize_gb": round(int(_sysctl("hw.memsize")) / (1024.0 ** 3), 1)
            if _sysctl("hw.memsize").isdigit()
            else "unknown",
            "pagesize_bytes": _sysctl("hw.pagesize"),
            "platform": platform.platform(),
        },
        "versions": versions,
        "benchmarks": benches,
        "grad_audit": grad_audit,
        "memory_before_mb": mem_before,
        "peak_memory_mb": mem_peak,
        "wall_time_sec": round(wall_sec, 3),
        "all_native_no_fallback": all_native,
        "all_finite": all_finite,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="MPS PyTorch device verification & micro-benchmark")
    parser.add_argument("--smoke", action="store_true", help="Fast smoke mode")
    parser.add_argument("--json-out", type=str, default="", help="Optional path to write JSON telemetry")
    args = parser.parse_args()

    report = run_benchmark(smoke=args.smoke)
    text = json.dumps(report, indent=2)
    print(text)
    if args.json_out:
        out_path = Path(args.json_out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text + "\n")
    if report["status"] != "PASS":
        sys.exit(1)


if __name__ == "__main__":
    main()
