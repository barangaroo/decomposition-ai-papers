#!/usr/bin/env python3
"""Phase 2 Multi-Stage GPU-Native Benchmark Suite (`PYTORCH_ENABLE_MPS_FALLBACK=0`).

Reuses Phase 1 `harness/tasks.py` by read-only import (keeping all Phase 1 files
immutable) and adds the full 3-stage Phase 2 scientific progression:

  Stage 1 (Exact Verifiable):
    - `BooleanExactBenchmark`: Parity_n, Majority_n, InnerProduct_n, Threshold_k
      for n in {8, 16, 32, 64, ...} (exact exhaustive for n <= 12, stratified GPU
      for n > 12; binary {0,1} or bipolar {-1,+1}).
    - `AlgorithmicExactBenchmark`: Z_p add/mul, D_n, S_4, Dyck-1, Dyck-2,
      Copy, Reverse, and AssociativeRecall (V=64 across L=16, 32, 64, 128, 256
      with guaranteed unique unambiguous query keys).
    - `MathTransformBenchmark`: Exact unitary DFT, normalized WHT, 1D/2D circular
      convolution, and exact orthogonal 1D/2D Haar wavelets.

  Stage 2 (Continuous & Scaling):
    - `MultiscaleFunctionBenchmark`: Runge, Chebyshev-Sobolev H^s, and deep
      compositional polynomials (ID + OOD extrapolation / high-freq).
    - `PDEOperatorBenchmarkP2`: 1D viscous Burgers (32 -> 64 -> 128 -> 256 + hf)
      and 2D Advection-Reaction-Diffusion (32 -> 64 -> 128 + hf) via exact
      Strang-split spectral diffusion + dealiased RK4 advection on Metal MPS.
    - `WidthScalingHarness`: Zero-shot width unfolding from H=32 -> {16, 32, 64,
      128, 256, 512} measuring accuracy, continuum L2 drift, and quadrature
      convergence slope alpha.

  Stage 3 (Vision, Transformers, Control & Held-Out Autonomous Adaptation):
    - Re-exports Phase 1 VisionBenchmark, BatchedControlEnv, SequenceAlgoBenchmark,
      load_vision_task, load_group_task.
    - `HeldOutAdaptationSuite`: Zero-leakage held-out meta-test episodes for
      (a) vision_permuted_rotated, (b) nonlinear_regression,
      (c) control_inverted_perturbed (inverted actuator polarity + unseen physics),
      (d) seq_remapped_recall (unseen bijective token remappings).
"""
from __future__ import annotations

import math
import os
import sys
from pathlib import Path
from typing import Any, Callable

os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

CAMPAIGN_DIR = Path(__file__).resolve().parents[2]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

from harness.tasks import (
    BatchedControlEnv,
    GroupCompositionBenchmark,
    PDEOperatorBenchmark,
    SequenceAlgoBenchmark,
    VisionBenchmark,
    get_device,
    load_group_task,
    load_vision_task,
    sync_device,
)


# ===========================================================================
# STAGE 1A: EXACT VERIFIABLE BOOLEAN BENCHMARKS
# ===========================================================================

class BooleanExactBenchmark:
    """Exact verifiable Boolean circuits: parity, majority, inner_product, threshold_k.

    Uses exact exhaustive enumeration over all 2^n inputs when n <= 12, and
    stratified GPU evaluation (50% uniform + 50% boundary Hamming weights) for n > 12.
    """

    TASKS = ("parity", "majority", "inner_product", "threshold_k")

    def __init__(
        self,
        task: str = "parity",
        dims: tuple[int, ...] = (8, 16, 32, 64),
        *,
        encoding: str = "binary",  # "binary" ({0,1}) or "bipolar" ({-1,+1})
        threshold_k: int | None = None,
        eval_samples: int = 4096,
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        self.task = task.lower()
        if self.task not in self.TASKS:
            raise ValueError(f"Unknown Boolean task '{task}'. Choose from {self.TASKS}")
        if encoding not in ("binary", "bipolar"):
            raise ValueError(f"encoding must be 'binary' or 'bipolar', got {encoding}")
        self.dims = tuple(int(d) for d in dims)
        self.encoding = encoding
        self.threshold_k = threshold_k
        self.eval_samples = int(eval_samples)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = int(seed)

    def _k_for(self, n: int) -> int:
        if self.threshold_k is not None:
            return int(self.threshold_k)
        return max(2, n // 4)

    def _bits_to_x(self, bits: torch.Tensor) -> torch.Tensor:
        xf = bits.to(torch.float32)
        return xf if self.encoding == "binary" else (2.0 * xf - 1.0)

    def label_bits(self, bits: torch.Tensor) -> torch.Tensor:
        """Compute exact integer labels {0, 1} for binary bit tensor [B, n]."""
        n = int(bits.shape[-1])
        if self.task == "parity":
            return (bits.sum(dim=-1) & 1).to(torch.long)
        if self.task == "majority":
            thresh = (n // 2) + 1
            return (bits.sum(dim=-1) >= thresh).to(torch.long)
        if self.task == "inner_product":
            assert n % 2 == 0, f"inner_product requires even n, got {n}"
            m = n // 2
            prod = (bits[:, :m] * bits[:, m:]).sum(dim=-1)
            return (prod & 1).to(torch.long)
        if self.task == "threshold_k":
            k = self._k_for(n)
            return (bits.sum(dim=-1) >= k).to(torch.long)
        raise RuntimeError(self.task)

    def sample_batch(
        self,
        batch_size: int,
        n: int,
        *,
        seed: int | None = None,
        stratified_boundary: bool = False,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Return (x [B, n] float32 on device, y [B] long {0,1} on device)."""
        if seed is not None:
            g = torch.Generator(device="cpu").manual_seed(int(seed))
            bits = torch.randint(0, 2, (batch_size, n), generator=g, dtype=torch.long)
        else:
            bits = torch.randint(0, 2, (batch_size, n), dtype=torch.long)

        if stratified_boundary and self.task in ("majority", "threshold_k"):
            # Mix 50% hard boundary Hamming weights (k-1 and k) to expose loose approximations
            half = batch_size // 2
            k = ((n // 2) + 1) if self.task == "majority" else self._k_for(n)
            g_b = torch.Generator(device="cpu").manual_seed(int(seed or 0) + 7919)
            scores = torch.rand((half, n), generator=g_b)
            order = scores.argsort(dim=-1)
            hard = torch.zeros((half, n), dtype=torch.long)
            for row_i in range(half):
                w = k if (row_i % 2 == 0) else max(0, k - 1)
                w = min(n, w)
                if w > 0:
                    hard[row_i, order[row_i, :w]] = 1
            bits[:half] = hard

        bits = bits.to(self.device)
        return self._bits_to_x(bits), self.label_bits(bits)

    def exact_eval_set(self, n: int) -> tuple[torch.Tensor, torch.Tensor, bool]:
        """Return (x, y, is_exhaustive) for dimension n."""
        if n <= 12:
            total = 1 << n
            idx = torch.arange(total, dtype=torch.long)
            shifts = torch.arange(n, dtype=torch.long)
            bits = ((idx[:, None] >> shifts[None, :]) & 1).to(self.device)
            return self._bits_to_x(bits), self.label_bits(bits), True
        x, y = self.sample_batch(
            self.eval_samples,
            n,
            seed=self.seed + 10007 * n,
            stratified_boundary=True,
        )
        return x, y, False

    @staticmethod
    def _logits_to_pred(out: torch.Tensor) -> torch.Tensor:
        if out.ndim == 2 and out.shape[-1] == 2:
            return out.argmax(dim=-1)
        return (out.reshape(-1) >= 0.5).to(torch.long)

    @torch.no_grad()
    def evaluate_dim(self, model: Callable[[torch.Tensor], torch.Tensor], n: int) -> dict[str, Any]:
        if isinstance(model, nn.Module):
            model.eval()
        x, y, exhaustive = self.exact_eval_set(n)
        out = model(x)
        pred = self._logits_to_pred(out)
        acc = float((pred == y).float().mean().item())
        exact_all = bool((pred == y).all().item())
        return {
            "n": int(n),
            "acc": round(acc, 6),
            "exact_100pct": exact_all,
            "exhaustive": exhaustive,
            "n_eval": int(y.numel()),
        }

    @torch.no_grad()
    def evaluate_scaling(self, model_for_dim: Callable[[int], Callable[[torch.Tensor], torch.Tensor]]) -> dict[str, Any]:
        per_dim = {}
        for n in self.dims:
            m = model_for_dim(n)
            per_dim[f"n{n}"] = self.evaluate_dim(m, n)
        return {
            "task": self.task,
            "encoding": self.encoding,
            "per_dim": per_dim,
            "all_exact_100pct": all(v["exact_100pct"] for v in per_dim.values()),
            "min_acc": min(v["acc"] for v in per_dim.values()),
        }


# ===========================================================================
# STAGE 1B: EXACT ALGORITHMIC & FORMAL-LANGUAGE BENCHMARKS
# ===========================================================================

def _build_dihedral_table(n: int) -> np.ndarray:
    """Exact multiplication table of dihedral group D_n (order 2n).
    Elements: 0..n-1 are rotations r^k; n..2n-1 are reflections s*r^k with r*s = s*r^{-1}.
    """
    order = 2 * n
    tbl = np.zeros((order, order), dtype=np.int64)
    for a in range(order):
        sa, ka = (0, a) if a < n else (1, a - n)
        for b in range(order):
            sb, kb = (0, b) if b < n else (1, b - n)
            if sb == 0:
                sc = sa
                kc = (ka + kb) % n
            else:
                sc = sa ^ 1
                kc = (kb - ka) % n
            tbl[a, b] = kc if sc == 0 else (n + kc)
    return tbl


def DihedralGroupBenchmark(
    n: int = 8,
    train_frac: float = 0.70,
    val_frac: float = 0.15,
    device: torch.device | str = "auto",
    seed: int = 42,
) -> GroupCompositionBenchmark:
    """Exact D_n (arbitrary n >= 3) composition benchmark returning GroupCompositionBenchmark."""
    dev = get_device(device) if isinstance(device, str) else device
    tbl = _build_dihedral_table(int(n))
    order = int(tbl.shape[0])
    aa, bb = np.meshgrid(np.arange(order), np.arange(order), indexing="ij")
    pairs = np.stack([aa.ravel(), bb.ravel()], axis=1)
    targets = tbl.ravel()

    rng = np.random.default_rng(int(seed))
    perm = rng.permutation(len(pairs))
    pairs = pairs[perm]
    targets = targets[perm]

    n_total = len(pairs)
    n_tr = int(round(n_total * train_frac))
    n_va = int(round(n_total * val_frac))

    def _pack(p_arr: np.ndarray, y_arr: np.ndarray) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        pt = torch.from_numpy(p_arr.astype(np.int64)).to(dev)
        yt = torch.from_numpy(y_arr.astype(np.int64)).to(dev)
        oh = torch.cat(
            [F.one_hot(pt[:, 0], num_classes=order), F.one_hot(pt[:, 1], num_classes=order)],
            dim=-1,
        ).to(torch.float32)
        return oh, pt, yt

    tr_x, tr_p, tr_y = _pack(pairs[:n_tr], targets[:n_tr])
    va_x, va_p, va_y = _pack(pairs[n_tr : n_tr + n_va], targets[n_tr : n_tr + n_va])
    te_x, te_p, te_y = _pack(pairs[n_tr + n_va :], targets[n_tr + n_va :])
    return GroupCompositionBenchmark(
        name=f"d{int(n)}",
        order=order,
        train_x=tr_x,
        train_pairs=tr_p,
        train_y=tr_y,
        val_x=va_x,
        val_pairs=va_p,
        val_y=va_y,
        test_x=te_x,
        test_pairs=te_p,
        test_y=te_y,
        device=dev,
    )


class DyckLanguageBenchmark:
    """Exact Dyck-1 (`()`) and Dyck-2 (`()`, `[]`) balanced-bracket recognition & scaling.

    Tokens:
      Dyck-1: 0='(', 1=')' (vocab=2)
      Dyck-2: 0='(', 1=')', 2='[', 3=']' (vocab=4)
    Negatives are 50% hard 1-token corruptions (single flip / cross-nesting `([)]`)
    and 50% random unbalanced sequences so simple bracket-count shortcuts fail on Dyck-2!
    """

    def __init__(
        self,
        k_types: int = 1,
        train_len: int = 16,
        eval_lengths: tuple[int, ...] = (16, 32, 64, 128),
        max_depth: int = 8,
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        assert k_types in (1, 2), f"k_types must be 1 or 2, got {k_types}"
        self.k_types = int(k_types)
        self.vocab_size = 2 * self.k_types
        self.train_len = int(train_len)
        self.eval_lengths = tuple(int(L) for L in eval_lengths)
        self.max_depth = int(max_depth)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = int(seed)

    @staticmethod
    def is_valid_dyck(seq: list[int]) -> bool:
        stack: list[int] = []
        for tok in seq:
            if tok % 2 == 0:
                stack.append(tok)
            else:
                if not stack or stack[-1] != tok - 1:
                    return False
                stack.pop()
        return len(stack) == 0

    def _gen_valid(self, rng: np.random.Generator, length: int) -> list[int]:
        assert length % 2 == 0
        seq: list[int] = []
        stack: list[int] = []
        rem = length
        while rem > 0:
            can_open = (len(stack) < rem) and (len(stack) < self.max_depth)
            can_close = len(stack) > 0
            if can_open and (not can_close or (len(stack) < rem and rng.random() < 0.5)):
                btype = int(rng.integers(0, self.k_types))
                tok = 2 * btype
                seq.append(tok)
                stack.append(tok)
            else:
                seq.append(stack.pop() + 1)
            rem -= 1
        assert self.is_valid_dyck(seq)
        return seq

    def _corrupt_hard(self, rng: np.random.Generator, valid: list[int]) -> list[int]:
        L = len(valid)
        s = list(valid)
        mode = int(rng.integers(0, 3))
        if mode == 0 and self.k_types == 2:
            # Swap two adjacent differing brackets to induce cross-nesting while preserving counts!
            for _ in range(8):
                i = int(rng.integers(0, L - 1))
                if s[i] != s[i + 1]:
                    cand = list(s)
                    cand[i], cand[i + 1] = cand[i + 1], cand[i]
                    if not self.is_valid_dyck(cand):
                        return cand
        if mode == 1:
            # Swap a random open and close to keep global counts identical while breaking prefix balance
            opens = [i for i, t in enumerate(s) if t % 2 == 0]
            closes = [i for i, t in enumerate(s) if t % 2 == 1]
            for _ in range(8):
                i = opens[int(rng.integers(0, len(opens)))]
                j = closes[int(rng.integers(0, len(closes)))]
                if i < j:
                    cand = list(s)
                    cand[i], cand[j] = cand[j], cand[i]
                    if not self.is_valid_dyck(cand):
                        return cand
        # Fallback: single-position corruption guaranteed invalid
        pos = int(rng.integers(0, L))
        s[pos] = (s[pos] + 1) % self.vocab_size
        if self.is_valid_dyck(s):
            s[0] = 1  # Leading close bracket is always invalid
        return s

    def sample_batch(
        self,
        batch_size: int,
        seq_len: int | None = None,
        *,
        seed: int | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        """Return (tokens [B, L] long on device, labels [B] long {0,1} on device)."""
        L = int(seq_len or self.train_len)
        rng = np.random.default_rng(self.seed + 97 * L if seed is None else int(seed))
        half = batch_size // 2
        xs = np.zeros((batch_size, L), dtype=np.int64)
        ys = np.zeros(batch_size, dtype=np.int64)
        for i in range(half):
            v = self._gen_valid(rng, L)
            xs[i] = v
            ys[i] = 1
        for i in range(half, batch_size):
            v = self._gen_valid(rng, L)
            xs[i] = self._corrupt_hard(rng, v)
            ys[i] = 0
        perm = rng.permutation(batch_size)
        return (
            torch.from_numpy(xs[perm]).to(self.device),
            torch.from_numpy(ys[perm]).to(self.device),
        )

    @torch.no_grad()
    def evaluate(self, model: Callable[[torch.Tensor], torch.Tensor], batch_size: int = 512) -> dict[str, float]:
        if isinstance(model, nn.Module):
            model.eval()
        out: dict[str, float] = {}
        for L in self.eval_lengths:
            x, y = self.sample_batch(batch_size, seq_len=L, seed=self.seed + 31337 + L)
            pred_raw = model(x)
            if pred_raw.ndim == 3:
                pred_raw = pred_raw[:, -1, :]
            pred = pred_raw.argmax(dim=-1) if (pred_raw.ndim == 2 and pred_raw.shape[-1] == 2) else (pred_raw.reshape(-1) >= 0.5).long()
            acc = float((pred == y).float().mean().item())
            tag = "id" if L == self.train_len else f"ood_L{L}"
            out[f"{tag}_acc"] = round(acc, 5)
        return out


class LongRangeAssociativeRecallBenchmark:
    """Associative Recall at V=64 scaling up to L=16, 32, 64, 128, 256 with ZERO query ambiguity.

    For L <= 2*(V-2) (e.g. L=16, 32, 64 at V=64), ALL keys in each sequence are strictly
    distinct (identical to Phase 1 `SequenceAlgoBenchmark`). For L > 2*(V-2) (e.g. L=128, 256
    at V=64), the queried key `q_k` is guaranteed to appear STRICTLY ONCE in the prefix while
    distractor keys are sampled from the remaining V-3 tokens — ensuring 100% unambiguous
    recall at arbitrary length L with a fixed V=64 embedding table!
    """

    def __init__(
        self,
        vocab_size: int = 64,
        train_len: int = 16,
        eval_lengths: tuple[int, ...] = (16, 32, 64, 128, 256),
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        assert vocab_size >= 8
        self.vocab_size = int(vocab_size)
        self.sep_token = self.vocab_size - 1
        self.train_len = int(train_len)
        self.eval_lengths = tuple(int(L) for L in eval_lengths)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = int(seed)

    def sample_batch(
        self,
        batch_size: int,
        seq_len: int | None = None,
        *,
        seed: int | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        L = int(seq_len or self.train_len)
        n_pairs = max(2, L // 2)
        V = self.vocab_size - 1  # keys/vals in [1, V-1], 0 reserved, sep = V
        g = torch.Generator(device="cpu").manual_seed(int(seed)) if seed is not None else None
        B = int(batch_size)
        n_avail = V - 1  # tokens 1..V-1

        if n_pairs <= n_avail:
            # All keys strictly unique (exact Phase 1 distribution!)
            scores = torch.rand((B, n_avail), generator=g)
            keys = scores.argsort(dim=-1)[:, :n_pairs] + 1
            vals = torch.randint(1, V, (B, n_pairs), generator=g)
            q_idx = torch.randint(0, n_pairs, (B,), generator=g)
            q_k = keys[torch.arange(B), q_idx]
            q_v = vals[torch.arange(B), q_idx]
        else:
            # Query key appears strictly once; distractors drawn from remaining tokens
            q_k = torch.randint(1, V, (B,), generator=g)
            q_v = torch.randint(1, V, (B,), generator=g)
            q_pos = torch.randint(0, n_pairs, (B,), generator=g)
            raw_d = torch.randint(1, V - 1, (B, n_pairs), generator=g)
            # Shift any token >= q_k up by 1 so distractors NEVER equal q_k!
            keys = torch.where(raw_d >= q_k[:, None], raw_d + 1, raw_d)
            vals = torch.randint(1, V, (B, n_pairs), generator=g)
            ar = torch.arange(B)
            keys[ar, q_pos] = q_k
            vals[ar, q_pos] = q_v

        seq_total = 2 * n_pairs + 2
        inp = torch.zeros((B, seq_total), dtype=torch.long)
        tgt = torch.full((B, seq_total), -100, dtype=torch.long)
        mask = torch.zeros((B, seq_total), dtype=torch.bool)
        inp[:, 0 : 2 * n_pairs : 2] = keys
        inp[:, 1 : 2 * n_pairs : 2] = vals
        inp[:, 2 * n_pairs] = self.sep_token
        inp[:, 2 * n_pairs + 1] = q_k
        tgt[:, 2 * n_pairs + 1] = q_v
        mask[:, 2 * n_pairs + 1] = True
        return inp.to(self.device), tgt.to(self.device), mask.to(self.device)

    @torch.no_grad()
    def evaluate(self, model: Callable[[torch.Tensor], torch.Tensor], batch_size: int = 256) -> dict[str, float]:
        if isinstance(model, nn.Module):
            model.eval()
        out: dict[str, float] = {}
        for L in self.eval_lengths:
            inp, tgt, mask = self.sample_batch(batch_size, seq_len=L, seed=self.seed + 777 + L)
            logits = model(inp)
            preds = logits.argmax(dim=-1)
            acc = float((preds[mask] == tgt[mask]).float().mean().item())
            tag = "id" if L == self.train_len else f"ood_L{L}"
            out[f"{tag}_tok_acc"] = round(acc, 5)
        return out


def AlgorithmicExactBenchmark(
    task: str,
    *,
    p: int = 31,
    dihedral_n: int = 8,
    vocab_size: int = 64,
    train_len: int = 16,
    eval_lengths: tuple[int, ...] | None = None,
    device: torch.device | str = "auto",
    seed: int = 42,
) -> Any:
    """Unified factory for Stage 1B algorithmic & formal-language benchmarks."""
    t = task.lower()
    if t in ("z_p_add", "zp_add", "mod_add"):
        return load_group_task("mod_add", order_param=p, device=device, seed=seed)
    if t in ("z_p_mul", "zp_mul", "mod_mul"):
        return load_group_task("mod_mul", order_param=p, device=device, seed=seed)
    if t in ("s_4", "s4"):
        return load_group_task("s4", device=device, seed=seed)
    if t in ("d_n", "dn"):
        return DihedralGroupBenchmark(n=dihedral_n, device=device, seed=seed)
    if t in ("d4", "q8"):
        return load_group_task(t, device=device, seed=seed)
    if t in ("dyck1", "dyck-1"):
        return DyckLanguageBenchmark(1, train_len=train_len, eval_lengths=eval_lengths or (16, 32, 64, 128), device=device, seed=seed)
    if t in ("dyck2", "dyck-2"):
        return DyckLanguageBenchmark(2, train_len=train_len, eval_lengths=eval_lengths or (16, 32, 64, 128), device=device, seed=seed)
    if t in ("copy", "reverse", "parity"):
        return SequenceAlgoBenchmark(t, vocab_size=min(vocab_size, 16) if t != "parity" else 2, train_len=train_len, eval_lengths=eval_lengths or (16, 32, 64, 128), device=device, seed=seed)
    if t in ("associative_recall", "assoc_recall"):
        return LongRangeAssociativeRecallBenchmark(
            vocab_size=vocab_size,
            train_len=train_len,
            eval_lengths=eval_lengths or (16, 32, 64, 128, 256),
            device=device,
            seed=seed,
        )
    raise ValueError(f"Unknown Stage 1B algorithmic task: {task}")


# ===========================================================================
# STAGE 1C: EXACT MATHEMATICAL TRANSFORM BENCHMARKS
# ===========================================================================

def _exact_haar_1d_matrix(n: int) -> torch.Tensor:
    """Construct exact N x N orthogonal multi-level 1D Haar wavelet matrix (N power of 2)."""
    assert n >= 2 and (n & (n - 1)) == 0
    M = torch.eye(n, dtype=torch.float32)
    cur = n
    inv_s2 = 1.0 / math.sqrt(2.0)
    while cur >= 2:
        step = torch.eye(n, dtype=torch.float32)
        half = cur // 2
        step[:cur, :cur] = 0.0
        for i in range(half):
            step[i, 2 * i] = inv_s2
            step[i, 2 * i + 1] = inv_s2
            step[half + i, 2 * i] = inv_s2
            step[half + i, 2 * i + 1] = -inv_s2
        M = step @ M
        cur = half
    return M


def _exact_wht_matrix(n: int) -> torch.Tensor:
    """Construct exact N x N normalized Walsh-Hadamard matrix (N power of 2)."""
    assert n >= 2 and (n & (n - 1)) == 0
    H = torch.tensor([[1.0]], dtype=torch.float32)
    while H.shape[0] < n:
        H = torch.cat([torch.cat([H, H], dim=1), torch.cat([H, -H], dim=1)], dim=0)
    return H / math.sqrt(float(n))


class MathTransformBenchmark:
    """Exact linear/multiscale mathematical operators: dft, wht, conv1d, wavelet1d, conv2d, wavelet2d."""

    TASKS = ("dft", "wht", "conv1d", "wavelet1d", "conv2d", "wavelet2d")

    def __init__(
        self,
        task: str = "wht",
        sizes: tuple[int, ...] = (16, 32, 64, 128),
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        self.task = task.lower()
        if self.task not in self.TASKS:
            raise ValueError(f"Unknown transform task '{task}'. Choose from {self.TASKS}")
        self.sizes = tuple(int(s) for s in sizes)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = int(seed)

    def apply_exact(self, x: torch.Tensor) -> torch.Tensor:
        """Apply exact reference operator on device (`PYTORCH_ENABLE_MPS_FALLBACK=0` safe)."""
        if self.task == "dft":
            # Input x: [B, 2*N] -> complex [B, N] -> unitary FFT -> [B, 2*N]
            n = x.shape[-1] // 2
            xc = torch.complex(x[:, :n], x[:, n:])
            yc = torch.fft.fft(xc, norm="ortho")
            return torch.cat([yc.real, yc.imag], dim=-1)
        if self.task == "wht":
            n = x.shape[-1]
            H = _exact_wht_matrix(n).to(x.device)
            return x @ H.T
        if self.task == "conv1d":
            # Exact circular 5-tap symmetric difference-smoothing kernel [-0.25, 0.5, 0.5, 0.5, -0.25]
            k = torch.tensor([-0.25, 0.5, 0.5, 0.5, -0.25], device=x.device, dtype=x.dtype).view(1, 1, 5)
            x3 = x.unsqueeze(1) if x.ndim == 2 else x
            xp = F.pad(x3, (2, 2), mode="circular")
            y3 = F.conv1d(xp, k)
            return y3.squeeze(1) if x.ndim == 2 else y3
        if self.task == "wavelet1d":
            n = x.shape[-1]
            W = _exact_haar_1d_matrix(n).to(x.device)
            return x @ W.T
        if self.task == "conv2d":
            # Exact 3x3 circular discrete Laplacian
            k = torch.tensor(
                [[0.0, 0.25, 0.0], [0.25, -1.0, 0.25], [0.0, 0.25, 0.0]],
                device=x.device,
                dtype=x.dtype,
            ).view(1, 1, 3, 3)
            xp = F.pad(x, (1, 1, 1, 1), mode="circular")
            return F.conv2d(xp, k)
        if self.task == "wavelet2d":
            # Separable 2D orthogonal Haar wavelet: W @ X @ W^T
            n = x.shape[-1]
            W = _exact_haar_1d_matrix(n).to(x.device)
            return torch.einsum("ij,bcjk,lk->bcil", W, x, W)
        raise RuntimeError(self.task)

    def sample_batch(self, batch_size: int, size: int, *, seed: int | None = None) -> tuple[torch.Tensor, torch.Tensor]:
        g = torch.Generator(device="cpu").manual_seed(int(seed)) if seed is not None else None
        if self.task == "dft":
            x = torch.randn((batch_size, 2 * size), generator=g, dtype=torch.float32).to(self.device)
        elif self.task in ("conv2d", "wavelet2d"):
            x = torch.randn((batch_size, 1, size, size), generator=g, dtype=torch.float32).to(self.device)
        else:
            x = torch.randn((batch_size, size), generator=g, dtype=torch.float32).to(self.device)
        return x, self.apply_exact(x)

    @torch.no_grad()
    def evaluate_size(self, model: Callable[[torch.Tensor], torch.Tensor], size: int, batch_size: int = 256) -> dict[str, float]:
        if isinstance(model, nn.Module):
            model.eval()
        x, y = self.sample_batch(batch_size, size, seed=self.seed + 5003 * size)
        pred = model(x)
        diff = pred - y
        rel_l2 = float((diff.pow(2).sum().sqrt() / (y.pow(2).sum().sqrt() + 1e-12)).item())
        max_err = float(diff.abs().max().item())
        return {"size": int(size), "rel_l2": round(rel_l2, 7), "max_abs_err": round(max_err, 7)}


# ===========================================================================
# STAGE 2A: MULTISCALE CONTINUOUS FUNCTION APPROXIMATION
# ===========================================================================

class MultiscaleFunctionBenchmark:
    """Continuous multiscale targets: runge, chebyshev_sobolev (H^s), compositional_poly."""

    TASKS = ("runge", "chebyshev_sobolev", "compositional_poly")

    def __init__(
        self,
        task: str = "chebyshev_sobolev",
        *,
        sobolev_s: float = 2.0,
        n_train: int = 2048,
        n_test: int = 1024,
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        self.task = task.lower()
        if self.task not in self.TASKS:
            raise ValueError(f"Unknown function task '{task}'. Choose from {self.TASKS}")
        self.sobolev_s = float(sobolev_s)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = int(seed)
        self.in_dim = 4 if self.task == "compositional_poly" else 1
        self.out_dim = 1

        g = torch.Generator(device="cpu").manual_seed(self.seed)
        # Fixed deterministic Sobolev coefficients (k in 1..20 so exact recurrence stays well-conditioned on OOD [-1.08, 1.08])
        ks = torch.arange(1, 21, dtype=torch.float32)
        self._cheb_c = (torch.randn(20, generator=g) / (ks ** self.sobolev_s)).to(self.device)

        x_tr = (torch.rand((n_train, self.in_dim), generator=g) * 2.0 - 1.0).to(self.device)
        x_te = (torch.rand((n_test, self.in_dim), generator=g) * 2.0 - 1.0).to(self.device)
        ood_radius = 1.08 if self.task == "chebyshev_sobolev" else 1.25
        x_ood = (torch.rand((n_test, self.in_dim), generator=g) * (2.0 * ood_radius) - ood_radius).to(self.device)

        self.train_x = x_tr
        self.train_y = self._eval_target(x_tr)
        self.test_x = x_te
        self.test_y = self._eval_target(x_te)
        self.ood_x = x_ood
        self.ood_y = self._eval_target(x_ood)

    def _eval_target(self, x: torch.Tensor) -> torch.Tensor:
        if self.task == "runge":
            return 1.0 / (1.0 + 25.0 * x.pow(2))
        if self.task == "chebyshev_sobolev":
            # Exact 3-term Chebyshev recurrence T_k(x) = 2x T_{k-1}(x) - T_{k-2}(x) (unclamped, exact for |x| > 1!)
            t_prev2 = torch.ones_like(x)
            t_prev1 = x
            ts = [t_prev1]
            n_terms = int(self._cheb_c.shape[0])
            for _k in range(2, n_terms + 1):
                t_cur = 2.0 * x * t_prev1 - t_prev2
                ts.append(t_cur)
                t_prev2, t_prev1 = t_prev1, t_cur
            T = torch.cat(ts, dim=-1)  # [N, n_terms]
            return (T @ self._cheb_c).unsqueeze(-1)
        if self.task == "compositional_poly":
            # Hierarchical 3-level binary-tree polynomial g3(g2(g1(x0,x1), g1(x2,x3)))
            u = x[:, 0:1] * x[:, 1:2] - 0.5 * (x[:, 0:1].pow(2) - x[:, 1:2].pow(2))
            v = x[:, 2:3] * x[:, 3:4] + 0.5 * (x[:, 2:3] - x[:, 3:4]).pow(2)
            w = torch.sin(math.pi * u) + 0.5 * u * v - 0.25 * v.pow(2)
            return w / (1.0 + 0.5 * w.pow(2))
        raise RuntimeError(self.task)

    def sample_batch(self, batch_size: int) -> tuple[torch.Tensor, torch.Tensor]:
        idx = torch.randint(0, self.train_x.shape[0], (batch_size,), device=self.device)
        return self.train_x[idx], self.train_y[idx]

    @torch.no_grad()
    def evaluate(self, model: Callable[[torch.Tensor], torch.Tensor]) -> dict[str, float]:
        if isinstance(model, nn.Module):
            model.eval()
        out = {}
        for tag, x, y in [("id", self.test_x, self.test_y), ("ood", self.ood_x, self.ood_y)]:
            pred = model(x)
            diff = pred - y
            mse = float(diff.pow(2).mean().item())
            rel_l2 = float((diff.pow(2).sum().sqrt() / (y.pow(2).sum().sqrt() + 1e-12)).item())
            out[f"{tag}_mse"] = round(mse, 7)
            out[f"{tag}_rel_l2"] = round(rel_l2, 6)
        return out


# ===========================================================================
# STAGE 2B: EXTENDED PDE OPERATOR BENCHMARK (32 -> 64 -> 128 -> 256)
# ===========================================================================

class PDEOperatorBenchmarkP2(PDEOperatorBenchmark):
    """Extends Phase 1 PDEOperatorBenchmark cleanly up to N=256 (1D Burgers) & 128 (2D RD)."""

    def __init__(
        self,
        pde_name: str = "burgers_1d",
        train_res: int = 32,
        eval_resolutions: tuple[int, ...] | None = None,
        n_train: int = 2048,
        n_val: int = 128,
        n_test: int = 256,
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        if eval_resolutions is None:
            eval_resolutions = (32, 64, 128, 256) if pde_name.lower() == "burgers_1d" else (32, 64, 128)
        super().__init__(
            pde_name=pde_name,
            train_res=train_res,
            eval_resolutions=eval_resolutions,
            n_train=n_train,
            n_val=n_val,
            n_test=n_test,
            device=device,
            seed=seed,
        )


# ===========================================================================
# STAGE 2C: ZERO-SHOT WIDTH-SCALING TRANSFER HARNESS (H=32 -> 16..512)
# ===========================================================================

class WidthScalingHarness:
    """Standardized zero-shot width-scaling evaluator (H=32 -> {16, 32, 64, 128, 256, 512}).

    Tests whether a fixed-bitstream generative mechanism converges to a continuum limit
    as width H grows WITHOUT retraining — directly exposing super-Nyquist aliasing or
    broken mean-field scaling!
    """

    def __init__(
        self,
        widths: tuple[int, ...] = (16, 32, 64, 128, 256, 512),
        train_width: int = 32,
    ) -> None:
        self.widths = tuple(sorted(int(w) for w in widths))
        self.train_width = int(train_width)

    @torch.no_grad()
    def evaluate_width_transfer(
        self,
        unfold_fn: Callable[[int], nn.Module],
        eval_fn: Callable[[nn.Module], dict[str, float]],
        probe_x: torch.Tensor,
        primary_metric: str = "id_acc",
        higher_is_better: bool = True,
        collapse_rel_tol: float = 0.10,
        collapse_abs_tol: float | None = None,
    ) -> dict[str, Any]:
        """Unfold the EXACT SAME genome across all widths and measure score + continuum drift."""
        outputs: dict[int, torch.Tensor] = {}
        metrics_by_w: dict[str, dict[str, float]] = {}

        for w in self.widths:
            m = unfold_fn(w)
            m.eval()
            metrics_by_w[f"H{w}"] = eval_fn(m)
            outputs[w] = m(probe_x).detach().to(torch.float32)

        ref_w = self.widths[-1]
        ref_out = outputs[ref_w]
        ref_norm = float(ref_out.pow(2).sum().sqrt().item()) + 1e-12

        drifts: dict[str, float] = {}
        log_w, log_d = [], []
        for w in self.widths[:-1]:
            d = float((outputs[w] - ref_out).pow(2).sum().sqrt().item()) / ref_norm
            drifts[f"H{w}_vs_H{ref_w}"] = round(d, 6)
            if d > 1e-10:
                log_w.append(math.log(float(w)))
                log_d.append(math.log(d))

        alpha_hat = 0.0
        if len(log_w) >= 2:
            # OLS slope of log(drift) = c - alpha * log(H)
            lw = np.asarray(log_w, dtype=np.float64)
            ld = np.asarray(log_d, dtype=np.float64)
            slope = float(np.polyfit(lw, ld, 1)[0])
            alpha_hat = round(-slope, 4)

        train_score = float(metrics_by_w[f"H{self.train_width}"][primary_metric])
        larger_scores = [float(metrics_by_w[f"H{w}"][primary_metric]) for w in self.widths if w > self.train_width]
        denom = max(abs(train_score), 1e-6)
        if larger_scores:
            if higher_is_better:
                worst_delta = min(larger_scores) - train_score
                rel_degrad = max(0.0, (train_score - min(larger_scores)) / denom)
            else:
                worst_delta = max(larger_scores) - train_score
                rel_degrad = max(0.0, (max(larger_scores) - train_score) / denom)
        else:
            worst_delta = 0.0
            rel_degrad = 0.0

        if collapse_abs_tol is not None:
            no_collapse = (worst_delta >= -float(collapse_abs_tol)) if higher_is_better else (worst_delta <= float(collapse_abs_tol))
        else:
            no_collapse = rel_degrad <= float(collapse_rel_tol)

        return {
            "train_width": self.train_width,
            "widths": list(self.widths),
            "primary_metric": primary_metric,
            "higher_is_better": higher_is_better,
            "metrics_by_width": metrics_by_w,
            "continuum_rel_l2_drift": drifts,
            "empirical_quadrature_rate_alpha": alpha_hat,
            "train_width_score": round(train_score, 6),
            "worst_larger_width_delta": round(float(worst_delta), 6),
            "worst_larger_width_rel_degradation": round(float(rel_degrad), 6),
            "collapse_rel_tol": float(collapse_rel_tol),
            "no_collapse": bool(no_collapse),
        }


# ===========================================================================
# STAGE 3: HELD-OUT AUTONOMOUS ADAPTATION SUITES (ZERO LEAKAGE)
# ===========================================================================

def _rotate_images_batch(x: torch.Tensor, angle_deg: float) -> torch.Tensor:
    """Native MPS affine rotation (zero fallback, zero torchvision PIL overhead)."""
    rad = math.radians(float(angle_deg))
    c, s = math.cos(rad), math.sin(rad)
    B = x.shape[0]
    theta = torch.tensor([[c, -s, 0.0], [s, c, 0.0]], device=x.device, dtype=x.dtype).unsqueeze(0).expand(B, 2, 3)
    grid = F.affine_grid(theta, x.size(), align_corners=False)
    return F.grid_sample(x, grid, mode="bilinear", padding_mode="zeros", align_corners=False)


class HeldOutAdaptationSuite:
    """Zero-leakage held-out meta-test suites for generative learning / plasticity rules.

    Splits: `split="meta_train"` and `split="held_out_test"` use strictly disjoint
    episode seed ranges AND strictly disjoint underlying data/angles/physics!
    """

    TASKS = (
        "vision_permuted_rotated",
        "nonlinear_regression",
        "control_inverted_perturbed",
        "seq_remapped_recall",
    )

    def __init__(
        self,
        task: str = "nonlinear_regression",
        *,
        split: str = "held_out_test",
        n_episodes: int = 16,
        k_support: int = 32,
        k_query: int = 64,
        vision_dataset: str = "mnist",
        device: torch.device | str = "auto",
        seed: int = 20261207,
    ) -> None:
        self.task = task.lower()
        if self.task not in self.TASKS:
            raise ValueError(f"Unknown adaptation task '{task}'. Choose from {self.TASKS}")
        if split not in ("meta_train", "held_out_test"):
            raise ValueError(f"split must be 'meta_train' or 'held_out_test', got {split}")
        self.split = split
        self.n_episodes = int(n_episodes)
        self.k_support = int(k_support)
        self.k_query = int(k_query)
        self.device = get_device(device) if isinstance(device, str) else device
        # Disjoint seed namespaces between meta_train and held_out_test
        self.base_seed = int(seed) + (0 if split == "meta_train" else 1_000_000)
        self._vtask: VisionBenchmark | None = None
        if self.task == "vision_permuted_rotated":
            self._vtask = load_vision_task(vision_dataset, device=self.device, seed=42)

    def get_episodes(self) -> list[dict[str, Any]]:
        """Generate deterministic list of episode dicts on self.device."""
        episodes: list[dict[str, Any]] = []
        for ep_i in range(self.n_episodes):
            ep_seed = self.base_seed + 997 * ep_i
            g = torch.Generator(device="cpu").manual_seed(ep_seed)

            if self.task == "vision_permuted_rotated":
                assert self._vtask is not None
                # Strictly disjoint data splits: train_x for meta_train, test_x for held_out_test
                pool_x = self._vtask.train_x if self.split == "meta_train" else self._vtask.test_x
                pool_y = self._vtask.train_y if self.split == "meta_train" else self._vtask.test_y
                # 5-way classification with random class subset + random label permutation + unseen rotation
                n_way = 5
                cls_perm = torch.randperm(self._vtask.num_classes, generator=g)[:n_way]
                angle = (
                    float(torch.rand(1, generator=g).item() * 30.0 - 15.0)
                    if self.split == "meta_train"
                    else float(45.0 + torch.rand(1, generator=g).item() * 270.0)
                )
                s_per_cls = max(2, self.k_support // n_way)
                q_per_cls = max(4, self.k_query // n_way)
                sx_list, sy_list, qx_list, qy_list = [], [], [], []
                pool_y_cpu = pool_y.cpu()
                for new_lbl, orig_cls in enumerate(cls_perm.tolist()):
                    idxs = torch.nonzero(pool_y_cpu == orig_cls, as_tuple=False).reshape(-1)
                    perm_i = idxs[torch.randperm(idxs.numel(), generator=g)[: s_per_cls + q_per_cls]]
                    s_idx = perm_i[:s_per_cls].to(self.device)
                    q_idx = perm_i[s_per_cls:].to(self.device)
                    sx_list.append(pool_x[s_idx])
                    sy_list.append(torch.full((s_per_cls,), new_lbl, dtype=torch.long, device=self.device))
                    qx_list.append(pool_x[q_idx])
                    qy_list.append(torch.full((q_per_cls,), new_lbl, dtype=torch.long, device=self.device))
                sx = _rotate_images_batch(torch.cat(sx_list, dim=0), angle)
                sy = torch.cat(sy_list, dim=0)
                qx = _rotate_images_batch(torch.cat(qx_list, dim=0), angle)
                qy = torch.cat(qy_list, dim=0)
                sp = torch.randperm(sx.shape[0], generator=g).to(self.device)
                qp = torch.randperm(qx.shape[0], generator=g).to(self.device)
                episodes.append({
                    "episode_id": ep_i,
                    "support_x": sx[sp],
                    "support_y": sy[sp],
                    "query_x": qx[qp],
                    "query_y": qy[qp],
                    "n_classes": n_way,
                    "rotation_deg": round(angle, 2),
                })

            elif self.task == "nonlinear_regression":
                d = 4
                # Unseen random smooth nonlinear function f_tau(x)
                w1 = torch.randn((d, 4), generator=g) * (1.2 if self.split == "meta_train" else 2.2)
                phi = torch.rand((1, 4), generator=g) * (2.0 * math.pi)
                a = torch.randn((4, 1), generator=g) * 0.7
                w2 = torch.randn((d, 4), generator=g) * 1.5
                b = torch.randn((4, 1), generator=g) * 0.5

                def _f(x: torch.Tensor) -> torch.Tensor:
                    return torch.sin(x @ w1 + phi) @ a + torch.tanh(x @ w2) @ b

                sx = torch.rand((self.k_support, d), generator=g) * 2.0 - 1.0
                qx = torch.rand((self.k_query, d), generator=g) * 2.0 - 1.0
                sy = _f(sx)
                qy = _f(qx)
                episodes.append({
                    "episode_id": ep_i,
                    "support_x": sx.to(self.device),
                    "support_y": sy.to(self.device),
                    "query_x": qx.to(self.device),
                    "query_y": qy.to(self.device),
                })

            elif self.task == "control_inverted_perturbed":
                # Unseen pendulum physics with INVERTED actuator polarity on held_out_test!
                act_sign = 1.0 if self.split == "meta_train" else -1.0
                g_scale = float(0.85 + 0.3 * torch.rand(1, generator=g).item()) if self.split == "meta_train" else float(0.65 + 0.85 * torch.rand(1, generator=g).item())
                m_scale = float(0.85 + 0.3 * torch.rand(1, generator=g).item()) if self.split == "meta_train" else float(0.65 + 0.85 * torch.rand(1, generator=g).item())
                l_scale = float(0.85 + 0.3 * torch.rand(1, generator=g).item()) if self.split == "meta_train" else float(0.70 + 0.70 * torch.rand(1, generator=g).item())
                # Also supply k_support exploratory transitions (obs, act, next_obs, rew) for online system-ID / plasticity!
                th = torch.rand(self.k_support, generator=g) * (2.0 * math.pi) - math.pi
                thdot = torch.rand(self.k_support, generator=g) * 12.0 - 6.0
                u = torch.rand(self.k_support, generator=g) * 4.0 - 2.0
                dt = 0.05
                grav = 10.0 * g_scale
                new_thdot = (
                    thdot + (3.0 * grav / (2.0 * l_scale) * torch.sin(th) + 3.0 / (m_scale * l_scale * l_scale) * (act_sign * u)) * dt
                ).clamp(-8.0, 8.0)
                new_th = th + new_thdot * dt
                obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
                next_obs = torch.stack([torch.cos(new_th), torch.sin(new_th), new_thdot], dim=-1)
                th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
                rew = -(th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u)
                episodes.append({
                    "episode_id": ep_i,
                    "support_obs": obs.to(self.device),
                    "support_act": u.unsqueeze(-1).to(self.device),
                    "support_next_obs": next_obs.to(self.device),
                    "support_rew": rew.unsqueeze(-1).to(self.device),
                    "action_sign": act_sign,
                    "gravity_scale": round(g_scale, 4),
                    "mass_scale": round(m_scale, 4),
                    "length_scale": round(l_scale, 4),
                    "rollout_seed": ep_seed + 17,
                })

            elif self.task == "seq_remapped_recall":
                # Associative recall with unseen bijective value permutation (keys -> permuted values)
                V = 64
                L = 16
                ar_bench = LongRangeAssociativeRecallBenchmark(vocab_size=V, train_len=L, eval_lengths=(L,), device="cpu", seed=ep_seed)
                # Random bijection on tokens 1..V-2
                perm_vals = torch.arange(V, dtype=torch.long)
                perm_vals[1 : V - 1] = torch.randperm(V - 2, generator=g) + 1
                s_inp, s_tgt, s_mask = ar_bench.sample_batch(self.k_support, seq_len=L, seed=ep_seed + 1)
                q_inp, q_tgt, q_mask = ar_bench.sample_batch(self.k_query, seq_len=L, seed=ep_seed + 2)
                # Apply value remapping ONLY to targets so learner must infer the bijection from support!
                s_tgt_m = torch.where(s_mask, perm_vals[s_tgt.clamp(min=0)], s_tgt)
                q_tgt_m = torch.where(q_mask, perm_vals[q_tgt.clamp(min=0)], q_tgt)
                episodes.append({
                    "episode_id": ep_i,
                    "support_x": s_inp.to(self.device),
                    "support_y": s_tgt_m.to(self.device),
                    "support_mask": s_mask.to(self.device),
                    "query_x": q_inp.to(self.device),
                    "query_y": q_tgt_m.to(self.device),
                    "query_mask": q_mask.to(self.device),
                    "vocab_size": V,
                })

        return episodes

    @torch.no_grad()
    def rollout_control_episode(
        self,
        policy: Callable[[torch.Tensor], torch.Tensor],
        episode: dict[str, Any],
        batch_size: int = 256,
    ) -> float:
        """Evaluate an adapted policy on a perturbed/polarity-inverted Pendulum episode."""
        g = torch.Generator(device="cpu").manual_seed(int(episode["rollout_seed"]))
        dev = self.device
        th = (torch.rand(batch_size, generator=g) * (2.0 * math.pi) - math.pi).to(dev)
        thdot = (torch.rand(batch_size, generator=g) * 2.0 - 1.0).to(dev)
        dt = 0.05
        grav = 10.0 * float(episode["gravity_scale"])
        m = float(episode["mass_scale"])
        l = float(episode["length_scale"])
        asign = float(episode["action_sign"])
        tot = torch.zeros(batch_size, device=dev, dtype=torch.float32)
        for _ in range(200):
            obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
            u = 2.0 * torch.tanh(policy(obs).squeeze(-1))
            th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
            tot = tot - (th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u)
            thdot = (thdot + (3.0 * grav / (2.0 * l) * torch.sin(th) + 3.0 / (m * l * l) * (asign * u)) * dt).clamp(-8.0, 8.0)
            th = th + thdot * dt
        return round(float(tot.mean().item()), 4)

    SECRET_EPISODE_KEYS = frozenset({
        "query_y",
        "action_sign",
        "gravity_scale",
        "mass_scale",
        "length_scale",
        "rollout_seed",
        "rotation_deg",
    })

    @classmethod
    def strip_secret_episode_keys(cls, episode: dict[str, Any]) -> dict[str, Any]:
        """Return a cloned episode dict with ALL ground-truth targets & hidden physics removed (closes F2!)."""
        visible: dict[str, Any] = {}
        for k, v in episode.items():
            if k in cls.SECRET_EPISODE_KEYS:
                continue
            visible[k] = v.detach().clone() if isinstance(v, torch.Tensor) else v
        return visible

    @torch.no_grad()
    def evaluate_adaptation(
        self,
        adapt_and_predict_fn: Callable[[dict[str, Any]], Any],
    ) -> dict[str, Any]:
        """Evaluate learner across all episodes with secret targets/physics stripped."""
        episodes = self.get_episodes()
        scores: list[float] = []
        metric_name = "acc"
        for ep in episodes:
            ep_visible = self.strip_secret_episode_keys(ep)
            if self.task == "vision_permuted_rotated":
                pred = adapt_and_predict_fn(ep_visible)
                lbl = pred.argmax(dim=-1) if pred.ndim == 2 else pred.long()
                scores.append(float((lbl == ep["query_y"]).float().mean().item()))
                metric_name = "query_acc"
            elif self.task == "nonlinear_regression":
                pred = adapt_and_predict_fn(ep_visible)
                y = ep["query_y"]
                mse = float((pred - y).pow(2).mean().item())
                var = float(y.var(unbiased=False).item()) + 1e-12
                scores.append(1.0 - mse / var)
                metric_name = "query_r2"
            elif self.task == "control_inverted_perturbed":
                pol = adapt_and_predict_fn(ep_visible)
                scores.append(self.rollout_control_episode(pol, ep))
                metric_name = "episode_return"
            elif self.task == "seq_remapped_recall":
                logits = adapt_and_predict_fn(ep_visible)
                qm = ep["query_mask"]
                preds = logits.argmax(dim=-1)
                scores.append(float((preds[qm] == ep["query_y"][qm]).float().mean().item()))
                metric_name = "query_tok_acc"

        arr = np.asarray(scores, dtype=np.float64)
        return {
            "task": self.task,
            "split": self.split,
            "n_episodes": len(scores),
            "metric_name": metric_name,
            "mean": round(float(arr.mean()), 5),
            "std_ddof1": round(float(arr.std(ddof=1)) if len(arr) > 1 else 0.0, 5),
            "min": round(float(arr.min()), 5),
            "max": round(float(arr.max()), 5),
        }


__all__ = [
    # Stage 1
    "BooleanExactBenchmark",
    "DihedralGroupBenchmark",
    "DyckLanguageBenchmark",
    "LongRangeAssociativeRecallBenchmark",
    "AlgorithmicExactBenchmark",
    "MathTransformBenchmark",
    # Stage 2
    "MultiscaleFunctionBenchmark",
    "PDEOperatorBenchmarkP2",
    "WidthScalingHarness",
    # Stage 3 + Phase 1 re-exports
    "HeldOutAdaptationSuite",
    "VisionBenchmark",
    "GroupCompositionBenchmark",
    "SequenceAlgoBenchmark",
    "BatchedControlEnv",
    "PDEOperatorBenchmark",
    "load_vision_task",
    "load_group_task",
    "get_device",
    "sync_device",
]
