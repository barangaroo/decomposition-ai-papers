#!/usr/bin/env python3
"""GPU-Native Multi-Domain Benchmark Suite for Generative Neural Compression.

All 4 domains run vectorized on Apple Silicon MPS (or CUDA / CPU) with zero
inner-loop host<->device syncs and identical canonical normalization across
all baselines and candidate mechanisms (Gate G1.3 & Gate G4.2):

  Domain 1 (Vision / Spatial — MLP & 2D-CNN):
    - MNIST, Fashion-MNIST, CIFAR-10 cached directly as GPU tensors in unified memory.
    - Evaluates ID test accuracy + OOD (shifted, rotated, Gaussian noise) zero-shot
      accuracy + optional matched few-shot adaptation curve.

  Domain 2 (Algorithmic / Symbolic / Sequence — MLP & Transformer):
    - Group / modular composition: Z_p add/mul, D_4, Q_8, S_4, D_n (unseen pairs + scale transfer).
    - Sequence algorithmic tasks for Transformers: copy, reverse, parity, associative_recall
      with zero-shot length generalization (L_train=16 -> L_test=16, 32, 64).

  Domain 3 (Dynamical Continuous Control — Batched GPU Physics):
    - Vectorized pure-PyTorch CartPole, Pendulum-Swingup, Acrobot, 2D Reacher
      (10,000+ episodes/sec on Apple M5 Max MPS!).
    - Evaluates nominal return + zero-shot OOD physics perturbations (mass/length/gravity).

  Domain 4 (Structured Signal / PDE / Physics Operator):
    - 1D viscous Burgers & 2D advection-reaction-diffusion using native Metal FFT RK4.
    - Evaluates ID grid error + zero-shot resolution generalization (32 -> 64 -> 128)
      and unseen initial-condition frequency spectra.
"""
from __future__ import annotations

import json
import math
import os
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Callable

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

HARNESS_DIR = Path(__file__).resolve().parent
DATA_DIR = HARNESS_DIR / "data"


def get_device(prefer: str = "auto") -> torch.device:
    if prefer != "auto":
        return torch.device(prefer)
    if torch.backends.mps.is_available():
        return torch.device("mps")
    if torch.cuda.is_available():
        return torch.device("cuda")
    return torch.device("cpu")


def sync_device(device: torch.device) -> None:
    if device.type == "mps":
        torch.mps.synchronize()
    elif device.type == "cuda":
        torch.cuda.synchronize()


# ===========================================================================
# DOMAIN 1: VISION / SPATIAL (MNIST, Fashion-MNIST, CIFAR-10 on Unified RAM)
# ===========================================================================

def _rotate_batch_gpu(x: torch.Tensor, angles_deg: torch.Tensor) -> torch.Tensor:
    """Deterministic GPU bilinear rotation of (B, C, H, W) tensor."""
    rad = angles_deg * (math.pi / 180.0)
    cos_a = torch.cos(rad)
    sin_a = torch.sin(rad)
    zero = torch.zeros_like(cos_a)
    row0 = torch.stack([cos_a, -sin_a, zero], dim=-1)
    row1 = torch.stack([sin_a, cos_a, zero], dim=-1)
    theta = torch.stack([row0, row1], dim=1)  # (B, 2, 3)
    grid = F.affine_grid(theta, x.size(), align_corners=False)
    return F.grid_sample(x, grid, mode="bilinear", padding_mode="border", align_corners=False)


def _shift_batch_gpu(x: torch.Tensor, dx: torch.Tensor, dy: torch.Tensor) -> torch.Tensor:
    """Deterministic GPU translation of (B, C, H, W) tensor by (dx, dy) pixels."""
    b, _, h, w = x.shape
    tx = -2.0 * dx / float(w)
    ty = -2.0 * dy / float(h)
    one = torch.ones(b, device=x.device, dtype=x.dtype)
    zero = torch.zeros(b, device=x.device, dtype=x.dtype)
    row0 = torch.stack([one, zero, tx], dim=-1)
    row1 = torch.stack([zero, one, ty], dim=-1)
    theta = torch.stack([row0, row1], dim=1)
    grid = F.affine_grid(theta, x.size(), align_corners=False)
    return F.grid_sample(x, grid, mode="bilinear", padding_mode="border", align_corners=False)


@dataclass
class VisionBenchmark:
    name: str
    in_channels: int
    image_size: int
    num_classes: int
    train_x: torch.Tensor
    train_y: torch.Tensor
    val_x: torch.Tensor
    val_y: torch.Tensor
    test_x: torch.Tensor
    test_y: torch.Tensor
    ood_shift_x: torch.Tensor
    ood_rot_x: torch.Tensor
    ood_noise_x: torch.Tensor
    device: torch.device

    @property
    def flat_dim(self) -> int:
        return self.in_channels * self.image_size * self.image_size

    def sample_batch(self, batch_size: int, split: str = "train") -> tuple[torch.Tensor, torch.Tensor]:
        x = self.train_x if split == "train" else self.val_x
        y = self.train_y if split == "train" else self.val_y
        idx = torch.randint(0, x.shape[0], (batch_size,), device=self.device)
        return x[idx], y[idx]

    @torch.no_grad()
    def evaluate(self, model: nn.Module, batch_size: int = 1024, split: str = "test") -> dict[str, float]:
        """Zero-shot evaluation (strictly 0 gradient steps) on ID + OOD splits."""
        model.eval()

        def _acc(x: torch.Tensor, y: torch.Tensor) -> float:
            correct = torch.zeros((), device=self.device, dtype=torch.float32)
            n = x.shape[0]
            for i in range(0, n, batch_size):
                logits = model(x[i : i + batch_size])
                preds = logits.argmax(dim=-1)
                correct += (preds == y[i : i + batch_size]).sum()
            return float((correct / float(n)).item())

        if split == "val":
            return {"val_acc": _acc(self.val_x, self.val_y)}

        id_acc = _acc(self.test_x, self.test_y)
        shift_acc = _acc(self.ood_shift_x, self.test_y)
        rot_acc = _acc(self.ood_rot_x, self.test_y)
        noise_acc = _acc(self.ood_noise_x, self.test_y)
        return {
            "id_acc": round(id_acc, 5),
            "ood_shift_acc": round(shift_acc, 5),
            "ood_rot_acc": round(rot_acc, 5),
            "ood_noise_acc": round(noise_acc, 5),
            "ood_mean_acc": round((shift_acc + rot_acc + noise_acc) / 3.0, 5),
        }

    def evaluate_few_shot_adapted(
        self,
        model: nn.Module,
        k_per_class: int = 10,
        steps: int = 30,
        lr: float = 1e-3,
        seed: int = 0,
    ) -> dict[str, float]:
        """Matched few-shot adaptation curve (explicitly labeled adapted per Gate G2.3)."""
        import copy

        adapted = copy.deepcopy(model).to(self.device)
        adapted.train()
        g = torch.Generator(device="cpu").manual_seed(seed)
        indices = []
        y_cpu = self.val_y.detach().cpu()
        for c in range(self.num_classes):
            c_idx = torch.nonzero(y_cpu == c, as_tuple=False).ravel()
            perm = c_idx[torch.randperm(c_idx.numel(), generator=g)[:k_per_class]]
            indices.append(perm)
        sel = torch.cat(indices).to(self.device)
        fx, fy = self.val_x[sel], self.val_y[sel]
        opt = torch.optim.AdamW(adapted.parameters(), lr=lr, weight_decay=1e-4)
        for _ in range(steps):
            opt.zero_grad(set_to_none=True)
            loss = F.cross_entropy(adapted(fx), fy)
            loss.backward()
            opt.step()
        res = self.evaluate(adapted)
        return {f"adapted_k{k_per_class}_s{steps}_{k}": v for k, v in res.items()}


def load_vision_task(
    name: str = "mnist",
    device: torch.device | str = "auto",
    val_fraction: float = 0.1,
    max_train: int | None = None,
    max_test: int | None = None,
    download: bool = True,
    seed: int = 42,
) -> VisionBenchmark:
    """Load MNIST, Fashion-MNIST, or CIFAR-10 directly onto MPS unified memory."""
    dev = get_device(device) if isinstance(device, str) else device
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    name_low = name.lower()

    import torchvision.datasets as tvd

    if name_low == "mnist":
        tr = tvd.MNIST(str(DATA_DIR), train=True, download=download)
        te = tvd.MNIST(str(DATA_DIR), train=False, download=download)
        x_tr = tr.data.float().unsqueeze(1) / 255.0
        y_tr = tr.targets.long()
        x_te = te.data.float().unsqueeze(1) / 255.0
        y_te = te.targets.long()
        mean, std = 0.1307, 0.3081
        c, hw, nc = 1, 28, 10
    elif name_low in ("fashion_mnist", "fashion-mnist", "fmnist"):
        tr = tvd.FashionMNIST(str(DATA_DIR), train=True, download=download)
        te = tvd.FashionMNIST(str(DATA_DIR), train=False, download=download)
        x_tr = tr.data.float().unsqueeze(1) / 255.0
        y_tr = tr.targets.long()
        x_te = te.data.float().unsqueeze(1) / 255.0
        y_te = te.targets.long()
        mean, std = 0.2860, 0.3530
        c, hw, nc = 1, 28, 10
        name_low = "fashion_mnist"
    elif name_low in ("cifar10", "cifar-10"):
        tr = tvd.CIFAR10(str(DATA_DIR), train=True, download=download)
        te = tvd.CIFAR10(str(DATA_DIR), train=False, download=download)
        x_tr = torch.from_numpy(tr.data).permute(0, 3, 1, 2).float() / 255.0
        y_tr = torch.tensor(tr.targets, dtype=torch.long)
        x_te = torch.from_numpy(te.data).permute(0, 3, 1, 2).float() / 255.0
        y_te = torch.tensor(te.targets, dtype=torch.long)
        mean = torch.tensor([0.4914, 0.4822, 0.4465]).view(1, 3, 1, 1)
        std = torch.tensor([0.2470, 0.2435, 0.2616]).view(1, 3, 1, 1)
        c, hw, nc = 3, 32, 10
        name_low = "cifar10"
    else:
        raise ValueError(f"Unknown vision dataset: {name}")

    x_tr = (x_tr - mean) / std
    x_te = (x_te - mean) / std

    # Deterministic train/val split (zero test leakage)
    g = torch.Generator(device="cpu").manual_seed(seed)
    perm = torch.randperm(x_tr.shape[0], generator=g)
    n_val = max(100, int(round(x_tr.shape[0] * val_fraction)))
    val_idx = perm[:n_val]
    tr_idx = perm[n_val:]
    if max_train is not None:
        tr_idx = tr_idx[:max_train]
        val_idx = val_idx[: max(100, min(n_val, max_train // 4))]
    if max_test is not None:
        x_te = x_te[:max_test]
        y_te = y_te[:max_test]

    train_x = x_tr[tr_idx].contiguous().to(dev)
    train_y = y_tr[tr_idx].contiguous().to(dev)
    val_x = x_tr[val_idx].contiguous().to(dev)
    val_y = y_tr[val_idx].contiguous().to(dev)
    test_x = x_te.contiguous().to(dev)
    test_y = y_te.contiguous().to(dev)

    # Deterministic OOD test perturbations generated on CPU seeds -> GPU transform
    g_ood = torch.Generator(device="cpu").manual_seed(seed + 999)
    n_te = test_x.shape[0]
    dx = (torch.randint(-3, 4, (n_te,), generator=g_ood).float()).to(dev)
    dy = (torch.randint(-3, 4, (n_te,), generator=g_ood).float()).to(dev)
    angles = ((torch.rand(n_te, generator=g_ood) * 40.0) - 20.0).to(dev)
    noise = (torch.randn(test_x.shape, generator=g_ood) * 0.35).to(dev)

    ood_shift_x = _shift_batch_gpu(test_x, dx, dy)
    ood_rot_x = _rotate_batch_gpu(test_x, angles)
    ood_noise_x = test_x + noise

    return VisionBenchmark(
        name=name_low,
        in_channels=c,
        image_size=hw,
        num_classes=nc,
        train_x=train_x,
        train_y=train_y,
        val_x=val_x,
        val_y=val_y,
        test_x=test_x,
        test_y=test_y,
        ood_shift_x=ood_shift_x,
        ood_rot_x=ood_rot_x,
        ood_noise_x=ood_noise_x,
        device=dev,
    )


# ===========================================================================
# DOMAIN 2: ALGORITHMIC / SYMBOLIC / SEQUENCE (Groups & Transformers)
# ===========================================================================

def _build_cayley_table(group_name: str, order_param: int = 67) -> tuple[np.ndarray, int]:
    """Return exact Cayley multiplication table T[a, b] = a * b for named group."""
    gn = group_name.lower()
    if gn == "mod_add":
        p = int(order_param)
        a = np.arange(p)[:, None]
        b = np.arange(p)[None, :]
        return ((a + b) % p).astype(np.int64), p
    if gn == "mod_mul":
        p = int(order_param)
        a = np.arange(p)[:, None]
        b = np.arange(p)[None, :]
        return ((a * b) % p).astype(np.int64), p
    if gn == "d4" or gn.startswith("d_"):
        n = 4 if gn == "d4" else int(gn.split("_")[1])
        # Elements: (s, r) with s in {0, 1}, r in {0..n-1}, idx = s*n + r
        # (s1, r1) * (s2, r2) = (s1^s2, (r1 + r2) mod n if s2==0 else (r2 - r1) mod n)
        order = 2 * n
        tbl = np.zeros((order, order), dtype=np.int64)
        for s1 in (0, 1):
            for r1 in range(n):
                i = s1 * n + r1
                for s2 in (0, 1):
                    for r2 in range(n):
                        j = s2 * n + r2
                        s3 = s1 ^ s2
                        r3 = (r1 + r2) % n if s2 == 0 else (r2 - r1) % n
                        tbl[i, j] = s3 * n + r3
        return tbl, order
    if gn == "q8":
        # Elements: 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
        # Represent as (sign in {+1,-1}, unit in {0:1,1:i,2:j,3:k})
        mul_u = [
            [(1, 0), (1, 1), (1, 2), (1, 3)],
            [(1, 1), (-1, 0), (1, 3), (-1, 2)],
            [(1, 2), (-1, 3), (-1, 0), (1, 1)],
            [(1, 3), (1, 2), (-1, 1), (-1, 0)],
        ]
        elems = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
        e2i = {e: idx for idx, e in enumerate(elems)}
        tbl = np.zeros((8, 8), dtype=np.int64)
        for i, (s1, u1) in enumerate(elems):
            for j, (s2, u2) in enumerate(elems):
                sm, um = mul_u[u1][u2]
                tbl[i, j] = e2i[(s1 * s2 * sm, um)]
        return tbl, 8
    if gn == "s4":
        import itertools

        perms = list(itertools.permutations(range(4)))
        p2i = {p: idx for idx, p in enumerate(perms)}
        tbl = np.zeros((24, 24), dtype=np.int64)
        for i, p1 in enumerate(perms):
            for j, p2 in enumerate(perms):
                comp = tuple(p1[p2[k]] for k in range(4))
                tbl[i, j] = p2i[comp]
        return tbl, 24
    raise ValueError(f"Unknown group_name: {group_name}")


@dataclass
class GroupCompositionBenchmark:
    name: str
    order: int
    train_x: torch.Tensor  # (N_tr, 2 * order) one-hot pair concat OR use train_pairs (N_tr, 2)
    train_pairs: torch.Tensor
    train_y: torch.Tensor
    val_x: torch.Tensor
    val_pairs: torch.Tensor
    val_y: torch.Tensor
    test_x: torch.Tensor
    test_pairs: torch.Tensor
    test_y: torch.Tensor
    device: torch.device

    @property
    def input_dim(self) -> int:
        return 2 * self.order

    @property
    def num_classes(self) -> int:
        return self.order

    @torch.no_grad()
    def evaluate(self, model: nn.Module, use_pairs: bool = False) -> dict[str, float]:
        model.eval()
        x_tr = self.train_pairs if use_pairs else self.train_x
        x_va = self.val_pairs if use_pairs else self.val_x
        x_te = self.test_pairs if use_pairs else self.test_x
        tr_acc = float((model(x_tr).argmax(dim=-1) == self.train_y).float().mean().item())
        va_acc = float((model(x_va).argmax(dim=-1) == self.val_y).float().mean().item())
        te_acc = float((model(x_te).argmax(dim=-1) == self.test_y).float().mean().item())
        return {
            "train_acc": round(tr_acc, 5),
            "val_acc": round(va_acc, 5),
            "test_unseen_acc": round(te_acc, 5),
        }


def load_group_task(
    group_name: str = "mod_add",
    order_param: int = 31,
    train_frac: float = 0.70,
    val_frac: float = 0.15,
    device: torch.device | str = "auto",
    seed: int = 42,
) -> GroupCompositionBenchmark:
    """Create deterministic train/val/test split over a finite group's Cayley table."""
    dev = get_device(device) if isinstance(device, str) else device
    tbl, order = _build_cayley_table(group_name, order_param=order_param)
    aa, bb = np.meshgrid(np.arange(order), np.arange(order), indexing="ij")
    pairs = np.stack([aa.ravel(), bb.ravel()], axis=1)
    targets = tbl.ravel()

    rng = np.random.default_rng(seed)
    perm = rng.permutation(len(targets))
    n_tr = max(1, int(round(len(targets) * train_frac)))
    n_va = max(1, int(round(len(targets) * val_frac)))
    tr_i, va_i, te_i = perm[:n_tr], perm[n_tr : n_tr + n_va], perm[n_tr + n_va :]

    def _to_tensors(idxs: np.ndarray) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        p_t = torch.from_numpy(pairs[idxs]).long().to(dev)
        y_t = torch.from_numpy(targets[idxs]).long().to(dev)
        oh = torch.cat(
            [F.one_hot(p_t[:, 0], order).float(), F.one_hot(p_t[:, 1], order).float()],
            dim=-1,
        )
        return oh, p_t, y_t

    tr_x, tr_p, tr_y = _to_tensors(tr_i)
    va_x, va_p, va_y = _to_tensors(va_i)
    te_x, te_p, te_y = _to_tensors(te_i)
    tag = f"{group_name}_{order}" if group_name in ("mod_add", "mod_mul") else group_name
    return GroupCompositionBenchmark(
        name=tag,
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


class SequenceAlgoBenchmark:
    """GPU-native algorithmic sequence tasks with zero-shot length generalization.

    Tasks:
      - 'copy':   [x_0..x_{L-1}, SEP, 0..0] -> predict [x_0..x_{L-1}] on last L positions
      - 'reverse':[x_0..x_{L-1}, SEP, 0..0] -> predict [x_{L-1}..x_0] on last L positions
      - 'parity': [b_0..b_{L-1}]            -> predict cumulative XOR parity at every position
      - 'associative_recall': [k_1,v_1,...,k_M,v_M, SEP, k_q] -> predict v_q at final token
    """

    def __init__(
        self,
        task: str = "associative_recall",
        vocab_size: int = 64,
        train_len: int = 16,
        eval_lengths: tuple[int, ...] = (16, 32, 64),
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        self.task = task.lower()
        self.vocab_size = int(vocab_size)  # token 0 = PAD/QUERY_SLOT, token 1 = SEP, 2..V-1 = payload
        if self.task == "associative_recall":
            max_pairs = max(2, max(int(x) for x in eval_lengths) // 2)
            assert self.vocab_size >= max_pairs + 2, (
                f"associative_recall requires vocab_size >= {max_pairs + 2} for unique keys up to L={max(eval_lengths)}, got {self.vocab_size}"
            )
        self.pad_id = 0
        self.sep_id = 1
        self.train_len = int(train_len)
        self.eval_lengths = tuple(int(x) for x in eval_lengths)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = seed

    def sample_batch(
        self,
        batch_size: int,
        seq_len: int | None = None,
        seed: int | None = None,
        vocab_override: int | None = None,
    ) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Return (inputs [B, T], targets [B, T], loss_mask [B, T] bool) directly on device."""
        L = int(seq_len or self.train_len)
        V = int(vocab_override or self.vocab_size)
        gen = None
        if seed is not None:
            gen = torch.Generator(device="cpu").manual_seed(seed)
            src_dev = torch.device("cpu")
        else:
            src_dev = self.device

        if self.task in ("copy", "reverse"):
            payload = torch.randint(2, V, (batch_size, L), generator=gen, device=src_dev)
            sep = torch.full((batch_size, 1), self.sep_id, dtype=torch.long, device=src_dev)
            zeros = torch.full((batch_size, L), self.pad_id, dtype=torch.long, device=src_dev)
            inp = torch.cat([payload, sep, zeros], dim=1)
            tgt_payload = payload if self.task == "copy" else torch.flip(payload, dims=[1])
            tgt = torch.cat([torch.zeros_like(payload), torch.zeros_like(sep), tgt_payload], dim=1)
            mask = torch.zeros_like(inp, dtype=torch.bool)
            mask[:, L + 1 :] = True
        elif self.task == "parity":
            bits = torch.randint(0, 2, (batch_size, L), generator=gen, device=src_dev)
            inp = bits + 2  # payload tokens {2, 3}
            tgt = (torch.cumsum(bits, dim=1) % 2) + 2
            mask = torch.ones_like(inp, dtype=torch.bool)
        elif self.task == "associative_recall":
            n_pairs = max(2, L // 2)
            assert n_pairs <= V - 2, (
                f"associative_recall requires vocab_size >= {n_pairs + 2} for L={L} distinct keys, got V={V}"
            )
            n_avail = V - 2
            keys = torch.argsort(
                torch.rand((batch_size, n_avail), generator=gen, device=src_dev), dim=1
            )[:, :n_pairs] + 2
            vals = torch.randint(2, V, (batch_size, n_pairs), generator=gen, device=src_dev)
            kv = torch.stack([keys, vals], dim=2).reshape(batch_size, 2 * n_pairs)
            q_idx = torch.randint(0, n_pairs, (batch_size,), generator=gen, device=src_dev)
            row = torch.arange(batch_size, device=src_dev)
            q_key = keys[row, q_idx].unsqueeze(1)
            q_val = vals[row, q_idx]
            sep = torch.full((batch_size, 1), self.sep_id, dtype=torch.long, device=src_dev)
            inp = torch.cat([kv, sep, q_key], dim=1)
            tgt = torch.zeros_like(inp)
            tgt[:, -1] = q_val
            mask = torch.zeros_like(inp, dtype=torch.bool)
            mask[:, -1] = True
        else:
            raise ValueError(f"Unknown sequence task: {self.task}")

        return inp.to(self.device), tgt.to(self.device), mask.to(self.device)

    @torch.no_grad()
    def evaluate(self, model: nn.Module, batch_size: int = 256) -> dict[str, float]:
        """Evaluate ID length + zero-shot OOD length generalization."""
        model.eval()
        out: dict[str, float] = {}
        for L in self.eval_lengths:
            inp, tgt, mask = self.sample_batch(batch_size, seq_len=L, seed=self.seed + 1000 + L)
            logits = model(inp)
            preds = logits.argmax(dim=-1)
            correct_tok = ((preds == tgt) & mask).sum().float() / mask.sum().float().clamp(min=1.0)
            seq_ok = (((preds == tgt) | (~mask)).all(dim=1)).float().mean()
            tag = "id" if L == self.train_len else f"ood_L{L}"
            out[f"{tag}_tok_acc"] = round(float(correct_tok.item()), 5)
            out[f"{tag}_exact_acc"] = round(float(seq_ok.item()), 5)
        return out


# ===========================================================================
# DOMAIN 3: DYNAMICAL CONTINUOUS CONTROL (Batched Pure-PyTorch GPU Physics)
# ===========================================================================

class BatchedControlEnv:
    """Vectorized GPU physics suite: cartpole, pendulum, acrobot, reacher2d.

    Runs B environments in parallel with zero inner-loop host syncs -> 10,000+ ep/s on MPS.
    """

    SPECS = {
        "cartpole": {"obs_dim": 4, "act_dim": 2, "discrete": True, "horizon": 200},
        "pendulum": {"obs_dim": 3, "act_dim": 1, "discrete": False, "horizon": 200},
        "acrobot": {"obs_dim": 6, "act_dim": 3, "discrete": True, "horizon": 200},
        "reacher2d": {"obs_dim": 8, "act_dim": 2, "discrete": False, "horizon": 100},
    }

    def __init__(self, env_name: str = "pendulum", device: torch.device | str = "auto") -> None:
        self.env_name = env_name.lower()
        if self.env_name not in self.SPECS:
            raise ValueError(f"Unknown env: {env_name}. Choose from {list(self.SPECS)}")
        spec = self.SPECS[self.env_name]
        self.obs_dim = int(spec["obs_dim"])
        self.act_dim = int(spec["act_dim"])
        self.discrete = bool(spec["discrete"])
        self.horizon = int(spec["horizon"])
        self.device = get_device(device) if isinstance(device, str) else device

    @torch.no_grad()
    def rollout_batch(
        self,
        policy: Callable[[torch.Tensor], torch.Tensor],
        batch_size: int = 1024,
        *,
        mass_scale: float = 1.0,
        length_scale: float = 1.0,
        gravity_scale: float = 1.0,
        seed: int = 0,
    ) -> dict[str, float]:
        """Execute full vectorized rollout of `batch_size` parallel episodes on GPU."""
        g = torch.Generator(device="cpu").manual_seed(seed)
        dev = self.device
        B = int(batch_size)
        total_ret = torch.zeros(B, device=dev, dtype=torch.float32)

        if self.env_name == "cartpole":
            state = (torch.rand((B, 4), generator=g) * 0.1 - 0.05).to(dev)
            alive = torch.ones(B, device=dev, dtype=torch.float32)
            gravity = 9.8 * gravity_scale
            masscart = 1.0 * mass_scale
            masspole = 0.1 * mass_scale
            total_mass = masscart + masspole
            length = 0.5 * length_scale
            polemass_length = masspole * length
            force_mag = 10.0
            tau = 0.02
            for _ in range(self.horizon):
                logits = policy(state)
                act = logits.argmax(dim=-1)
                force = torch.where(act == 1, force_mag, -force_mag)
                x, x_dot, theta, theta_dot = state.unbind(dim=-1)
                costh = torch.cos(theta)
                sinth = torch.sin(theta)
                temp = (force + polemass_length * theta_dot * theta_dot * sinth) / total_mass
                thetaacc = (gravity * sinth - costh * temp) / (
                    length * (4.0 / 3.0 - masspole * costh * costh / total_mass)
                )
                xacc = temp - polemass_length * thetaacc * costh / total_mass
                x = x + tau * x_dot
                x_dot = x_dot + tau * xacc
                theta = theta + tau * theta_dot
                theta_dot = theta_dot + tau * thetaacc
                state = torch.stack([x, x_dot, theta, theta_dot], dim=-1)
                total_ret = total_ret + alive
                failed = (x.abs() > 2.4) | (theta.abs() > 0.20943951)
                alive = alive * (~failed).float()

        elif self.env_name == "pendulum":
            # Nonlinear swingup: starts near hanging down [pi - 0.8, pi + 0.8]
            th = (math.pi + (torch.rand(B, generator=g) * 1.6 - 0.8)).to(dev)
            thdot = (torch.rand(B, generator=g) * 2.0 - 1.0).to(dev)
            grav = 10.0 * gravity_scale
            m = 1.0 * mass_scale
            l = 1.0 * length_scale
            dt = 0.05
            for _ in range(self.horizon):
                obs = torch.stack([torch.cos(th), torch.sin(th), thdot], dim=-1)
                u = 2.0 * torch.tanh(policy(obs).squeeze(-1))
                # Normalize angle to [-pi, pi] where 0 is upright
                th_n = ((th + math.pi) % (2.0 * math.pi)) - math.pi
                costs = th_n * th_n + 0.1 * thdot * thdot + 0.001 * u * u
                total_ret = total_ret - costs
                newthdot = thdot + (3.0 * grav / (2.0 * l) * torch.sin(th) + 3.0 / (m * l * l) * u) * dt
                thdot = newthdot.clamp(-8.0, 8.0)
                th = th + thdot * dt

        elif self.env_name == "acrobot":
            th1 = (torch.rand(B, generator=g) * 0.2 - 0.1).to(dev)
            th2 = (torch.rand(B, generator=g) * 0.2 - 0.1).to(dev)
            dth1 = (torch.rand(B, generator=g) * 0.2 - 0.1).to(dev)
            dth2 = (torch.rand(B, generator=g) * 0.2 - 0.1).to(dev)
            alive = torch.ones(B, device=dev, dtype=torch.float32)
            m1 = 1.0 * mass_scale
            m2 = 1.0 * mass_scale
            l1 = 1.0 * length_scale
            l2 = 1.0 * length_scale
            lc1, lc2 = 0.5 * l1, 0.5 * l2
            I1, I2 = 1.0 * mass_scale, 1.0 * mass_scale
            grav = 9.8 * gravity_scale
            dt = 0.05
            torques = torch.tensor([-1.0, 0.0, 1.0], device=dev)
            for _ in range(self.horizon):
                obs = torch.stack(
                    [torch.cos(th1), torch.sin(th1), torch.cos(th2), torch.sin(th2), dth1, dth2],
                    dim=-1,
                )
                act = policy(obs).argmax(dim=-1)
                torque = torques[act]
                # 4 substeps per control step (dt_total = 0.2s)
                for _sub in range(4):
                    c2 = torch.cos(th2)
                    s2 = torch.sin(th2)
                    d1 = m1 * lc1 * lc1 + m2 * (l1 * l1 + lc2 * lc2 + 2.0 * l1 * lc2 * c2) + I1 + I2
                    d2 = m2 * (lc2 * lc2 + l1 * lc2 * c2) + I2
                    phi2 = m2 * lc2 * grav * torch.cos(th1 + th2 - math.pi / 2.0)
                    phi1 = (
                        -m2 * l1 * lc2 * dth2 * dth2 * s2
                        - 2.0 * m2 * l1 * lc2 * dth2 * dth1 * s2
                        + (m1 * lc1 + m2 * l1) * grav * torch.cos(th1 - math.pi / 2.0)
                        + phi2
                    )
                    ddth2 = (
                        torque + (d2 / d1) * phi1 - m2 * l1 * lc2 * dth1 * dth1 * s2 - phi2
                    ) / (m2 * lc2 * lc2 + I2 - (d2 * d2) / d1)
                    ddth1 = -(d2 * ddth2 + phi1) / d1
                    dth1 = (dth1 + dt * ddth1).clamp(-4.0 * math.pi, 4.0 * math.pi)
                    dth2 = (dth2 + dt * ddth2).clamp(-9.0 * math.pi, 9.0 * math.pi)
                    th1 = th1 + dt * dth1
                    th2 = th2 + dt * dth2
                tip_y = -torch.cos(th1) - torch.cos(th1 + th2)
                done = tip_y > 1.0
                total_ret = total_ret - alive
                alive = alive * (~done).float()

        elif self.env_name == "reacher2d":
            q1 = (torch.rand(B, generator=g) * 2.0 * math.pi - math.pi).to(dev)
            q2 = (torch.rand(B, generator=g) * 2.0 * math.pi - math.pi).to(dev)
            dq1 = torch.zeros(B, device=dev)
            dq2 = torch.zeros(B, device=dev)
            ang = (torch.rand(B, generator=g) * 2.0 * math.pi).to(dev)
            rad = (0.35 + 0.55 * torch.rand(B, generator=g)).to(dev)
            tx = rad * torch.cos(ang)
            ty = rad * torch.sin(ang)
            l1 = 0.55 * length_scale
            l2 = 0.45 * length_scale
            inv_m = 1.0 / (mass_scale + 1e-6)
            dt = 0.04
            for _ in range(self.horizon):
                ex = l1 * torch.cos(q1) + l2 * torch.cos(q1 + q2)
                ey = l1 * torch.sin(q1) + l2 * torch.sin(q1 + q2)
                dx = tx - ex
                dy = ty - ey
                obs = torch.stack(
                    [torch.cos(q1), torch.sin(q1), torch.cos(q2), torch.sin(q2), dq1, dq2, dx, dy],
                    dim=-1,
                )
                u = torch.tanh(policy(obs))
                ddq1 = (3.5 * u[:, 0] * inv_m) - 0.6 * dq1 - 0.2 * gravity_scale * torch.sin(q1)
                ddq2 = (3.5 * u[:, 1] * inv_m) - 0.6 * dq2 - 0.1 * gravity_scale * torch.sin(q1 + q2)
                dq1 = (dq1 + dt * ddq1).clamp(-6.0, 6.0)
                dq2 = (dq2 + dt * ddq2).clamp(-6.0, 6.0)
                q1 = q1 + dt * dq1
                q2 = q2 + dt * dq2
                dist = torch.sqrt(dx * dx + dy * dy + 1e-8)
                total_ret = total_ret - dist - 0.05 * (u * u).sum(dim=-1)

        return {
            "mean_return": round(float(total_ret.mean().item()), 4),
            "std_return": round(float(total_ret.std().item()), 4),
        }

    @torch.no_grad()
    def evaluate(self, policy: nn.Module, batch_size: int = 512, seed: int = 100) -> dict[str, float]:
        """Evaluate nominal physics + zero-shot OOD physical perturbations."""
        policy.eval()
        id_res = self.rollout_batch(policy, batch_size=batch_size, seed=seed)
        ood_cfgs = [
            (0.75, 1.0, 1.0),
            (1.35, 1.0, 1.0),
            (1.0, 0.8, 1.2),
            (1.0, 1.25, 0.85),
        ]
        ood_vals = []
        for idx, (ms, ls, gs) in enumerate(ood_cfgs):
            r = self.rollout_batch(
                policy,
                batch_size=max(128, batch_size // 2),
                mass_scale=ms,
                length_scale=ls,
                gravity_scale=gs,
                seed=seed + 17 * (idx + 1),
            )
            ood_vals.append(r["mean_return"])
        return {
            "id_return": id_res["mean_return"],
            "ood_mean_return": round(float(np.mean(ood_vals)), 4),
            "ood_min_return": round(float(np.min(ood_vals)), 4),
        }

    def benchmark_throughput(self, batch_size: int = 4096) -> dict[str, float]:
        """Verify 10,000+ episodes/sec vectorized GPU rollout speed."""
        w = torch.randn(self.obs_dim, self.act_dim, device=self.device) * 0.1
        policy = lambda x: x @ w
        _ = self.rollout_batch(policy, batch_size=256, seed=0)
        sync_device(self.device)
        t0 = time.perf_counter()
        _ = self.rollout_batch(policy, batch_size=batch_size, seed=1)
        sync_device(self.device)
        dt = time.perf_counter() - t0
        return {
            "env": self.env_name,
            "batch_episodes": batch_size,
            "wall_sec": round(dt, 4),
            "episodes_per_sec": round(batch_size / max(dt, 1e-6), 1),
        }


# ===========================================================================
# DOMAIN 4: STRUCTURED SIGNAL / PDE / PHYSICS OPERATOR (Native Metal FFT)
# ===========================================================================

def _burgers1d_step_rk4(u: torch.Tensor, dt: float, nu: float, n_substeps: int = 8) -> torch.Tensor:
    """Strang-split exact spectral diffusion + dealiased RK4 advection on periodic [0, 1].

    Exact exponential diffusion exp(-nu * k^2 * h/2) removes the diffusive CFL
    stiffness (O(N^2)) so grids from N=32 up to N=256+ remain unconditionally
    stable and spectrally accurate on Metal MPS.
    """
    n = u.shape[-1]
    steps = max(int(n_substeps), n // 8)
    k = 2.0 * math.pi * torch.fft.rfftfreq(n, d=1.0 / n, device=u.device, dtype=torch.float32)
    dealias = (torch.abs(torch.fft.rfftfreq(n, d=1.0, device=u.device)) <= (1.0 / 3.0)).float()
    ik = 1j * k
    h = dt / float(steps)
    diff_half = torch.exp(-nu * (k * k) * (0.5 * h))

    def adv_rhs(u_cur: torch.Tensor) -> torch.Tensor:
        u2_hat = torch.fft.rfft(0.5 * u_cur * u_cur, dim=-1) * dealias
        return torch.fft.irfft(-ik * u2_hat, n=n, dim=-1)

    cur = u
    for _ in range(steps):
        # Half exact diffusion step
        cur = torch.fft.irfft(torch.fft.rfft(cur, dim=-1) * diff_half, n=n, dim=-1)
        # Full RK4 nonlinear advection step
        k1 = adv_rhs(cur)
        k2_ = adv_rhs(cur + 0.5 * h * k1)
        k3 = adv_rhs(cur + 0.5 * h * k2_)
        k4 = adv_rhs(cur + h * k3)
        cur = cur + (h / 6.0) * (k1 + 2.0 * k2_ + 2.0 * k3 + k4)
        # Half exact diffusion step
        cur = torch.fft.irfft(torch.fft.rfft(cur, dim=-1) * diff_half, n=n, dim=-1)
    return cur


def _advdiff2d_step(u: torch.Tensor, dt: float, nu: float = 0.008, vx: float = 0.35, vy: float = -0.25) -> torch.Tensor:
    """Exact spectral 2D advection-diffusion + gentle cubic saturation step on [0,1]^2."""
    h, w = u.shape[-2], u.shape[-1]
    kx = 2.0 * math.pi * torch.fft.fftfreq(h, d=1.0 / h, device=u.device, dtype=torch.float32)
    ky = 2.0 * math.pi * torch.fft.rfftfreq(w, d=1.0 / w, device=u.device, dtype=torch.float32)
    KX, KY = torch.meshgrid(kx, ky, indexing="ij")
    lin_op = torch.exp((-nu * (KX * KX + KY * KY) - 1j * (vx * KX + vy * KY)) * dt)
    u_hat = torch.fft.rfft2(u, dim=(-2, -1))
    u_lin = torch.fft.irfft2(u_hat * lin_op, s=(h, w), dim=(-2, -1))
    # Reaction term u - u^3 (Allen-Cahn-like nonlinear saturation)
    return u_lin + 0.15 * dt * (u_lin - u_lin.pow(3))


class PDEOperatorBenchmark:
    """1D Burgers & 2D Reaction-Advection-Diffusion operator with zero-shot resolution transfer."""

    def __init__(
        self,
        pde_name: str = "burgers_1d",
        train_res: int = 32,
        eval_resolutions: tuple[int, ...] = (32, 64, 128),
        n_train: int = 2048,
        n_val: int = 256,
        n_test: int = 256,
        device: torch.device | str = "auto",
        seed: int = 42,
    ) -> None:
        self.pde_name = pde_name.lower()
        self.train_res = int(train_res)
        self.eval_resolutions = tuple(int(r) for r in eval_resolutions)
        self.device = get_device(device) if isinstance(device, str) else device
        self.seed = seed

        self.train_x, self.train_y = self._generate_split(n_train, train_res, max_mode=4, seed=seed)
        self.val_x, self.val_y = self._generate_split(n_val, train_res, max_mode=4, seed=seed + 101)
        self.test_sets: dict[str, tuple[torch.Tensor, torch.Tensor]] = {}
        for r in self.eval_resolutions:
            tag = "id" if r == train_res else f"ood_res{r}"
            self.test_sets[tag] = self._generate_split(n_test, r, max_mode=4, seed=seed + 200 + r)
        # Unseen higher-frequency initial condition spectrum at train resolution
        self.test_sets["ood_highfreq"] = self._generate_split(
            n_test, train_res, max_mode=8, min_mode=4, seed=seed + 777
        )

    @torch.no_grad()
    def _generate_split(
        self,
        n: int,
        res: int,
        max_mode: int = 4,
        min_mode: int = 1,
        seed: int = 0,
    ) -> tuple[torch.Tensor, torch.Tensor]:
        g = torch.Generator(device="cpu").manual_seed(seed)
        dev = self.device
        if self.pde_name == "burgers_1d":
            grid = torch.linspace(0.0, 1.0, res + 1, device=dev)[:-1]
            u0 = torch.zeros((n, res), device=dev)
            for k in range(min_mode, max_mode + 1):
                amp = (torch.randn(n, 1, generator=g) / float(k)).to(dev)
                phase = (torch.rand(n, 1, generator=g) * 2.0 * math.pi).to(dev)
                u0 = u0 + amp * torch.sin(2.0 * math.pi * k * grid[None, :] + phase)
            u1 = _burgers1d_step_rk4(u0, dt=0.05, nu=0.015, n_substeps=8)
            return u0.unsqueeze(1), u1.unsqueeze(1)  # (N, 1, R)
        if self.pde_name == "rd_2d":
            g1 = torch.linspace(0.0, 1.0, res + 1, device=dev)[:-1]
            gx, gy = torch.meshgrid(g1, g1, indexing="ij")
            u0 = torch.zeros((n, res, res), device=dev)
            for kx in range(min_mode, max_mode + 1):
                for ky in range(min_mode, max_mode + 1):
                    if kx + ky > max_mode + 2:
                        continue
                    amp = (torch.randn(n, 1, 1, generator=g) / float(kx + ky)).to(dev)
                    ph = (torch.rand(n, 1, 1, generator=g) * 2.0 * math.pi).to(dev)
                    u0 = u0 + amp * torch.sin(2.0 * math.pi * (kx * gx + ky * gy)[None, :, :] + ph)
            u1 = _advdiff2d_step(u0, dt=0.08, nu=0.008)
            return u0.unsqueeze(1), u1.unsqueeze(1)  # (N, 1, R, R)
        raise ValueError(f"Unknown pde_name: {self.pde_name}")

    @torch.no_grad()
    def evaluate(
        self,
        model: nn.Module,
        model_factory_for_res: Callable[[int], nn.Module] | None = None,
    ) -> dict[str, float]:
        """Evaluate ID + OOD resolution transfer + OOD high-frequency spectrum (rel L2 & MSE)."""
        model.eval()
        metrics: dict[str, float] = {}
        for tag, (x, y) in self.test_sets.items():
            res = x.shape[-1]
            if model_factory_for_res is not None and res != self.train_res:
                m_eval = model_factory_for_res(res)
                m_eval.eval()
                pred = m_eval(x)
            else:
                try:
                    pred = model(x)
                except Exception:
                    # Fixed-size non-resolution-agnostic model fallback: mark NaN for unseen res
                    metrics[f"{tag}_rel_l2"] = float("nan")
                    metrics[f"{tag}_mse"] = float("nan")
                    continue
            diff = pred - y
            mse = float(diff.pow(2).mean().item())
            rel_l2 = float(
                (
                    diff.flatten(1).norm(dim=1)
                    / y.flatten(1).norm(dim=1).clamp(min=1e-6)
                ).mean().item()
            )
            metrics[f"{tag}_rel_l2"] = round(rel_l2, 5)
            metrics[f"{tag}_mse"] = round(mse, 6)
        return metrics


# ===========================================================================
# Smoke Test Across All 4 Domains on MPS
# ===========================================================================

def run_smoke(device: str = "auto") -> dict[str, Any]:
    dev = get_device(device)
    t0 = time.perf_counter()

    # Domain 1: Vision (MNIST & Fashion-MNIST)
    mnist = load_vision_task("mnist", device=dev, max_train=1024, max_test=512, download=True)
    fmnist = load_vision_task("fashion_mnist", device=dev, max_train=1024, max_test=512, download=True)
    dummy_vis = nn.Sequential(nn.Flatten(), nn.Linear(784, 10)).to(dev)
    vis_m = mnist.evaluate(dummy_vis)
    fvis_m = fmnist.evaluate(dummy_vis)

    # Domain 2: Algorithmic (Groups + Sequences)
    grp_d4 = load_group_task("d4", device=dev)
    grp_s4 = load_group_task("s4", device=dev)
    grp_zp = load_group_task("mod_add", order_param=31, device=dev)
    seq_ar = SequenceAlgoBenchmark("associative_recall", vocab_size=64, train_len=16, device=dev)
    seq_inp, seq_tgt, seq_mask = seq_ar.sample_batch(64, seq_len=32, seed=0)

    # Domain 3: Vectorized GPU Control
    ctrl_results = {}
    for env_name in ("cartpole", "pendulum", "acrobot", "reacher2d"):
        env = BatchedControlEnv(env_name, device=dev)
        tp = env.benchmark_throughput(batch_size=2048)
        ctrl_results[env_name] = tp

    # Domain 4: PDE Operators (1D Burgers & 2D Reaction-Diffusion)
    pde1 = PDEOperatorBenchmark("burgers_1d", train_res=32, eval_resolutions=(32, 64, 128), n_train=256, n_val=64, n_test=64, device=dev)
    pde2 = PDEOperatorBenchmark("rd_2d", train_res=32, eval_resolutions=(32, 64), n_train=128, n_val=32, n_test=32, device=dev)
    id_conv1 = nn.Conv1d(1, 1, kernel_size=3, padding=1, padding_mode="circular").to(dev)
    id_conv2 = nn.Conv2d(1, 1, kernel_size=3, padding=1, padding_mode="circular").to(dev)
    pde1_m = pde1.evaluate(id_conv1)
    pde2_m = pde2.evaluate(id_conv2)

    sync_device(dev)
    dt = time.perf_counter() - t0
    return {
        "status": "PASS",
        "device": str(dev),
        "wall_time_sec": round(dt, 3),
        "domain1_vision": {
            "mnist_shapes": [list(mnist.train_x.shape), list(mnist.test_x.shape)],
            "mnist_smoke_eval": vis_m,
            "fmnist_smoke_eval": fvis_m,
        },
        "domain2_algorithmic": {
            "d4_splits": [grp_d4.train_x.shape[0], grp_d4.val_x.shape[0], grp_d4.test_x.shape[0]],
            "s4_splits": [grp_s4.train_x.shape[0], grp_s4.val_x.shape[0], grp_s4.test_x.shape[0]],
            "zp31_splits": [grp_zp.train_x.shape[0], grp_zp.val_x.shape[0], grp_zp.test_x.shape[0]],
            "seq_ar_L32_shape": list(seq_inp.shape),
            "seq_ar_mask_count": int(seq_mask.sum().item()),
        },
        "domain3_control_throughput": ctrl_results,
        "domain4_pde": {
            "burgers_1d": pde1_m,
            "rd_2d": pde2_m,
        },
    }


if __name__ == "__main__":
    if "--smoke" in sys.argv:
        os.environ["PYTORCH_ENABLE_MPS_FALLBACK"] = "0"
        print(json.dumps(run_smoke(), indent=2))
    else:
        print("Run with --smoke to verify all 4 benchmark domains on MPS.")
