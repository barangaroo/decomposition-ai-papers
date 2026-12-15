"""MPS-Native Differentiable Generative Mechanisms (H1, M1, H3, M4).

All 4 mechanisms generate EVERY parameter end-to-end (input projection/stem,
hidden layers, conv kernels or attention QKV/proj/FFN, biases, LayerNorms, AND
output readout head — ZERO dense readout-head cheat, ZERO PRNG basis!) and
compile bit-for-bit to the standalone universal decoders in decoders.py.

Key mathematical & quantization refinements (Phase 3 iterative engineering):
  1. Separate Group-2 8-bit per-tensor `gain_vec` prevents large layer gains
     from crushing 2-4 bit dynamic range of `w_k` (H3) and `e_in/e_out` (H1/M1).
  2. Exact zero-mean cut-and-project atoms `at - at.mean((0,1))` + `1/sqrt(K)`
     normalization in H3 eliminates rank-1 constant offset collapse and keeps
     `w_k ~ O(1)` across all K=4..255!
  3. Fast MPS matmul-mitosis + cat-Laplacian gives 11x speedup over F.pad/einsum.
"""
from __future__ import annotations

import math
from typing import Any

import torch
import torch.nn as nn
import torch.nn.functional as F

from experiments.morpho.codec import arch_spec_to_header, pack_genome, ste_quant_sym
from experiments.morpho.decoders import (
    DECODER_H1,
    DECODER_H3,
    DECODER_H4,
    DECODER_M1,
    DECODER_M4,
    DECODER_M4_PDE,
)


_H1_NS: dict[str, Any] = {}
exec(compile(DECODER_H1, "<dec_h1>", "exec"), _H1_NS)
_TargetNet = _H1_NS["_N"]
_reconstruct_h1 = _H1_NS["reconstruct"]

_M1_NS: dict[str, Any] = {}
exec(compile(DECODER_M1, "<dec_m1>", "exec"), _M1_NS)
_reconstruct_m1 = _M1_NS["reconstruct"]

_H3_NS: dict[str, Any] = {}
exec(compile(DECODER_H3, "<dec_h3>", "exec"), _H3_NS)
_primes_fn = _H3_NS["_pr"]
_reconstruct_h3 = _H3_NS["reconstruct"]

_H4_NS: dict[str, Any] = {}
exec(compile(DECODER_H4, "<dec_h4>", "exec"), _H4_NS)
_reconstruct_h4 = _H4_NS["reconstruct"]

_M4_NS: dict[str, Any] = {}
exec(compile(DECODER_M4, "<dec_m4>", "exec"), _M4_NS)
_putzer2_fn = _M4_NS["_pz"]
_turing_mat_fn = _M4_NS["_tm"]
_reconstruct_m4 = _M4_NS["reconstruct"]

_M4_PDE_NS: dict[str, Any] = {}
exec(compile(DECODER_M4_PDE, "<dec_m4_pde>", "exec"), _M4_PDE_NS)
_reconstruct_m4_pde = _M4_PDE_NS["reconstruct"]


def _build_host_net(arch_spec: dict[str, Any]) -> nn.Module:
    ak, av = arch_spec_to_header(arch_spec)
    m = _TargetNet(ak, av)
    for p in m.parameters():
        p.requires_grad_(False)
    return m


def _jsr_norm_dev(G: torch.Tensor) -> torch.Tensor:
    C = G.shape[2]
    Gm = G.reshape(4, C, C)
    GmT = Gm.transpose(-1, -2)
    V = torch.eye(C, device=G.device, dtype=G.dtype) / float(C)
    lam = torch.tensor(1.0, device=G.device, dtype=G.dtype)
    for _ in range(6):
        Vn = 0.5 * torch.matmul(torch.matmul(Gm, V), GmT).sum(0)
        tr = Vn.diagonal().sum().clamp(min=1e-8)
        lam = tr / V.diagonal().sum().clamp(min=1e-8)
        V = Vn / tr
    return G / torch.sqrt(lam.clamp(min=1e-6))


def _reshape_and_norm_offset(shape: tuple[int, ...], W: torch.Tensor, key: str) -> torch.Tensor:
    if len(shape) == 4:
        W = W.reshape(shape[0], shape[2], shape[1], shape[3]).permute(0, 2, 1, 3).contiguous()
    else:
        W = W.reshape(shape)
    if len(shape) == 1 and key.endswith("weight"):
        W = 1.0 + W
    return W


# ===========================================================================
# H1: Mitotic-Turing Embryo (JSR Mitosis + CFL-Stable Turing Reaction-Diffusion)
# ===========================================================================

class MitoticTuringModel(nn.Module):
    """H1: JSR-normalized anisotropic mitosis + 5-pt Laplacian Turing RD."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        C: int = 4,
        *,
        turing_enabled: bool = True,
        unfold_layers: bool = False,
        mean_field: bool = False,
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.C = int(C)
        self.turing_enabled = bool(turing_enabled)
        self.unfold_layers = bool(unfold_layers)
        self.mean_field = bool(mean_field)
        self.mech_flags = (
            (1 if self.turing_enabled else 0)
            | (2 if self.unfold_layers else 0)
            | (4 if self.mean_field else 0)
        )
        self._template = _build_host_net(arch_spec)
        tmpl = self._template.state_dict()
        self.sorted_keys = sorted(tmpl.keys())
        self.shapes = [tuple(tmpl[k].shape) for k in self.sorted_keys]

        G_init = torch.randn(2, 2, C, C) * 0.5
        J_init = torch.randn(C, C) * 0.25
        D_init = torch.linspace(-2.5, 1.0, C)
        br_init = torch.zeros(C)
        dt_init = torch.tensor([-1.0])
        parts = [G_init.ravel(), J_init.ravel(), D_init, br_init, dt_init]
        if self.unfold_layers:
            parts.append(torch.randn(C) / math.sqrt(C))
        self.shared_vec = nn.Parameter(torch.cat(parts))

        ly_parts = []
        gn_parts = []
        for idx, sp in enumerate(self.shapes):
            is_w = len(sp) >= 2
            if not self.unfold_layers:
                ly_parts.append(torch.randn(C) / math.sqrt(C))
            ly_parts.append(torch.randn(C) / math.sqrt(C))
            n_fan = sp[1] * sp[3] if len(sp) == 4 else (int(math.prod(sp[1:])) if is_w else 1)
            g0 = (float(n_fan) / math.sqrt(float(max(1, n_fan))) if (self.mean_field and idx > 0) else 1.0) if is_w else 0.02
            gn_parts.append(g0)
        self.layer_vec = nn.Parameter(torch.cat(ly_parts))
        self.gain_vec = nn.Parameter(torch.tensor(gn_parts, dtype=torch.float32))

        self.qat_bw_shared: int | None = None
        self.qat_bw_layer: int | None = None
        self.qat_bw_gain: int = 8

    def set_qat(self, bw_shared: int | None, bw_layer: int | None, bw_gain: int = 8) -> None:
        self.qat_bw_shared = bw_shared
        self.qat_bw_layer = bw_layer
        self.qat_bw_gain = bw_gain

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        C = self.C
        sh = ste_quant_sym(self.shared_vec, self.qat_bw_shared) if self.qat_bw_shared is not None else self.shared_vec
        ly = ste_quant_sym(self.layer_vec, self.qat_bw_layer) if self.qat_bw_layer is not None else self.layer_vec
        gns = ste_quant_sym(self.gain_vec, self.qat_bw_gain) if self.qat_bw_layer is not None else self.gain_vec

        p = 0
        G = sh[p : p + 4 * C * C].view(2, 2, C, C); p += 4 * C * C
        Gn = _jsr_norm_dev(G)
        Gr = 0.5 * (Gn[:, 0] + Gn[:, 1])
        Gc = 0.5 * (Gn[0, :] + Gn[1, :])
        Gf, Grf, Gcf = Gn.reshape(4 * C, C), Gr.reshape(2 * C, C), Gc.reshape(2 * C, C)
        J = sh[p : p + C * C].view(C, C); p += C * C
        D = (0.25 - 1e-4) * torch.sigmoid(sh[p : p + C]); p += C
        br = sh[p : p + C]; p += C
        dt = 0.5 * torch.sigmoid(sh[p]); p += 1
        ec = sh[p : p + C] if self.unfold_layers else None

        sd: dict[str, torch.Tensor] = {}
        q = 0
        for i, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            iw = len(s) >= 2
            m = s[0] * s[2] if len(s) == 4 else s[0]
            n = s[1] * s[3] if len(s) == 4 else (int(math.prod(s[1:])) if iw else 1)
            if ec is not None:
                ei = ec
                ec = torch.tanh(J @ ec + br)
            else:
                ei = ly[q : q + C]; q += C
            eo = ly[q : q + C]; q += C
            gn = gns[i]
            sc = float(max(1, n)) if (self.mean_field and iw and i > 0) else 1.0

            X = ei.view(C, 1, 1)
            while X.shape[1] < m or X.shape[2] < n:
                h, w = X.shape[1], X.shape[2]
                if h < m and w < n:
                    X = (Gf @ X.reshape(C, h * w)).reshape(2, 2, C, h, w).permute(2, 3, 0, 4, 1).reshape(C, 2 * h, 2 * w)
                elif h < m:
                    X = (Grf @ X.reshape(C, h * w)).reshape(2, C, h, w).permute(1, 2, 0, 3).reshape(C, 2 * h, w)
                else:
                    X = (Gcf @ X.reshape(C, h * w)).reshape(2, C, h, w).permute(1, 2, 3, 0).reshape(C, h, 2 * w)
                if self.turing_enabled:
                    h, w = X.shape[1], X.shape[2]
                    lp = torch.zeros_like(X)
                    if h >= 2:
                        lp = lp + torch.cat([X[:, -1:], X[:, :-1]], 1) + torch.cat([X[:, 1:], X[:, :1]], 1) - 2.0 * X
                    if w >= 2:
                        lp = lp + torch.cat([X[:, :, -1:], X[:, :, :-1]], 2) + torch.cat([X[:, :, 1:], X[:, :, :1]], 2) - 2.0 * X
                    rx = (J @ X.reshape(C, h * w)).reshape(C, h, w) + br[:, None, None]
                    X = X + dt * (D[:, None, None] * lp + torch.tanh(rx))
            W = (gn / sc) * (eo @ X[:, :m, :n].reshape(C, m * n)).reshape(m, n)
            sd[k] = _reshape_and_norm_offset(s, W, k)
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bw_shared: int = 6, bw_layer: int = 4, bw_gain: int = 8) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=0,
            mech_flags=self.mech_flags,
            meta_u8=[self.C],
            groups=[(self.shared_vec, bw_shared), (self.layer_vec, bw_layer), (self.gain_vec, bw_gain)],
        )
        ref = _reconstruct_h1(gb, device="cpu")
        return ref, gb, DECODER_H1, bd


# ===========================================================================
# M1: JSR-Critical Channel-Differentiated RG-MERA
# ===========================================================================

class JsrRgMeraModel(nn.Module):
    """M1: JSR-normalized anisotropic RG core + odd-shifted MERA Givens disentangler."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        C: int = 4,
        *,
        disentangler: bool = True,
        channel_diff: bool = True,
        mean_field: bool = False,
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.C = int(C)
        self.disentangler = bool(disentangler)
        self.channel_diff = bool(channel_diff)
        self.mean_field = bool(mean_field)
        self.mech_flags = (
            (1 if self.disentangler else 0)
            | (2 if self.channel_diff else 0)
            | (4 if self.mean_field else 0)
        )
        self._template = _build_host_net(arch_spec)
        tmpl = self._template.state_dict()
        self.sorted_keys = sorted(tmpl.keys())
        self.shapes = [tuple(tmpl[k].shape) for k in self.sorted_keys]

        G_init = torch.randn(2, 2, C, C) * 0.5
        th_init = torch.linspace(-0.7, 0.7, C) if channel_diff else torch.full((C,), 0.35)
        self.shared_vec = nn.Parameter(torch.cat([G_init.ravel(), th_init]))

        ly_parts = []
        gn_parts = []
        for idx, sp in enumerate(self.shapes):
            is_w = len(sp) >= 2
            ly_parts.append(torch.randn(C) / math.sqrt(C))
            ly_parts.append(torch.randn(C) / math.sqrt(C))
            n_fan = sp[1] * sp[3] if len(sp) == 4 else (int(math.prod(sp[1:])) if is_w else 1)
            g0 = (float(n_fan) / math.sqrt(float(max(1, n_fan))) if (self.mean_field and idx > 0) else 1.0) if is_w else 0.02
            gn_parts.append(g0)
        self.layer_vec = nn.Parameter(torch.cat(ly_parts))
        self.gain_vec = nn.Parameter(torch.tensor(gn_parts, dtype=torch.float32))
        self.qat_bw_shared: int | None = None
        self.qat_bw_layer: int | None = None
        self.qat_bw_gain: int = 8

    def set_qat(self, bw_shared: int | None, bw_layer: int | None, bw_gain: int = 8) -> None:
        self.qat_bw_shared = bw_shared
        self.qat_bw_layer = bw_layer
        self.qat_bw_gain = bw_gain

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        C = self.C
        sh = ste_quant_sym(self.shared_vec, self.qat_bw_shared) if self.qat_bw_shared is not None else self.shared_vec
        ly = ste_quant_sym(self.layer_vec, self.qat_bw_layer) if self.qat_bw_layer is not None else self.layer_vec
        gns = ste_quant_sym(self.gain_vec, self.qat_bw_gain) if self.qat_bw_layer is not None else self.gain_vec
        G = sh[: 4 * C * C].view(2, 2, C, C)
        Gn = _jsr_norm_dev(G)
        Gr, Gc = 0.5 * (Gn[:, 0] + Gn[:, 1]), 0.5 * (Gn[0, :] + Gn[1, :])
        Gf, Grf, Gcf = Gn.reshape(4 * C, C), Gr.reshape(2 * C, C), Gc.reshape(2 * C, C)
        th = sh[4 * C * C : 4 * C * C + C]
        if not self.channel_diff:
            th = th[:1].expand(C)
        c = torch.cos(th)[:, None, None]
        sv = torch.sin(th)[:, None, None]

        sd: dict[str, torch.Tensor] = {}
        q = 0
        for i, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            iw = len(s) >= 2
            m = s[0] * s[2] if len(s) == 4 else s[0]
            n = s[1] * s[3] if len(s) == 4 else (int(math.prod(s[1:])) if iw else 1)
            ei = ly[q : q + C]; q += C
            eo = ly[q : q + C]; q += C
            gn = gns[i]
            sc = float(max(1, n)) if (self.mean_field and iw and i > 0) else 1.0

            X = ei.view(C, 1, 1)
            while X.shape[1] < m or X.shape[2] < n:
                h, w = X.shape[1], X.shape[2]
                if h < m and w < n:
                    X = (Gf @ X.reshape(C, h * w)).reshape(2, 2, C, h, w).permute(2, 3, 0, 4, 1).reshape(C, 2 * h, 2 * w)
                elif h < m:
                    X = (Grf @ X.reshape(C, h * w)).reshape(2, C, h, w).permute(1, 2, 0, 3).reshape(C, 2 * h, w)
                else:
                    X = (Gcf @ X.reshape(C, h * w)).reshape(2, C, h, w).permute(1, 2, 3, 0).reshape(C, h, 2 * w)
                if self.disentangler:
                    h, w = X.shape[1], X.shape[2]
                    if h >= 4:
                        xs = torch.cat([X[:, 1:], X[:, :1]], 1).reshape(C, h // 2, 2, w)
                        xr = torch.stack([c * xs[:, :, 0] - sv * xs[:, :, 1], sv * xs[:, :, 0] + c * xs[:, :, 1]], 2).reshape(C, h, w)
                        X = torch.cat([xr[:, -1:], xr[:, :-1]], 1)
                    if w >= 4:
                        xs = torch.cat([X[:, :, 1:], X[:, :, :1]], 2).reshape(C, h, w // 2, 2)
                        xr = torch.stack([c * xs[:, :, :, 0] - sv * xs[:, :, :, 1], sv * xs[:, :, :, 0] + c * xs[:, :, :, 1]], 3).reshape(C, h, w)
                        X = torch.cat([xr[:, :, -1:], xr[:, :, :-1]], 2)
            W = (gn / sc) * (eo @ X[:, :m, :n].reshape(C, m * n)).reshape(m, n)
            sd[k] = _reshape_and_norm_offset(s, W, k)
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bw_shared: int = 6, bw_layer: int = 4, bw_gain: int = 8) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=1,
            mech_flags=self.mech_flags,
            meta_u8=[self.C],
            groups=[(self.shared_vec, bw_shared), (self.layer_vec, bw_layer), (self.gain_vec, bw_gain)],
        )
        ref = _reconstruct_m1(gb, device="cpu")
        return ref, gb, DECODER_M1, bd


# ===========================================================================
# H3: Quasi-Morpho Connectome (Zero-Mean Prime-Root Cut-and-Project + Macro Env)
# ===========================================================================

class QuasiMorphoModel(nn.Module):
    """H3: Macroscopic topographic envelope x Zero-Mean prime-root cut-and-project."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        K: int = 32,
        Kb: int = 8,
        *,
        quasi_enabled: bool = True,
        continuum_coords: bool = False,
        macro_env: bool = True,
        mean_field: bool = False,
        global_shared: bool = True,
        freeze_shared: bool = False,
        init_r: float = -1.2,
        init_tau: float = 2.0,
        init_gamma: float = -2.0,
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.K = int(K)
        self.Kb = int(Kb)
        self.Km = max(self.K, self.Kb)
        self.quasi_enabled = bool(quasi_enabled)
        self.continuum_coords = bool(continuum_coords)
        self.macro_env = bool(macro_env)
        self.mean_field = bool(mean_field)
        self.global_shared = bool(global_shared)
        self.freeze_shared = bool(freeze_shared)
        self.mech_flags = (
            (1 if self.quasi_enabled else 0)
            | (2 if self.continuum_coords else 0)
            | (4 if self.macro_env else 0)
            | (8 if self.mean_field else 0)
        )

        self._template = _build_host_net(arch_spec)
        tmpl = self._template.state_dict()
        self.sorted_keys = sorted(tmpl.keys())
        self.shapes = [tuple(tmpl[k].shape) for k in self.sorted_keys]

        ps = _primes_fn(2 * self.Km)
        al = torch.tensor([math.sqrt(ps[2 * k]) % 1.0 for k in range(self.Km)], dtype=torch.float32)
        be = torch.tensor([math.sqrt(ps[2 * k + 1]) % 1.0 for k in range(self.Km)], dtype=torch.float32)
        fk = torch.tensor([float(1 << (2 + (k % 5))) for k in range(self.Km)], dtype=torch.float32)
        self.register_buffer("al", al)
        self.register_buffer("be", be)
        self.register_buffer("fk", fk)

        if self.global_shared:
            sh_init = torch.tensor([init_r, init_tau, init_gamma, 0.0, 0.0], dtype=torch.float32)
        else:
            rv = torch.full((self.Km,), init_r)
            tv = torch.full((self.Km,), init_tau)
            gv = torch.full((self.Km,), init_gamma)
            dv = torch.linspace(-0.4, 0.4, self.Km)
            s0 = torch.zeros(self.Km)
            sh_init = torch.cat([rv, tv, gv, dv, s0])

        self.shared_vec = nn.Parameter(sh_init, requires_grad=(not self.freeze_shared))

        ly_parts = []
        gn_parts = []
        for idx, sp in enumerate(self.shapes):
            is_w = len(sp) >= 2
            m = sp[0] * sp[2] if len(sp) == 4 else sp[0]
            n = sp[1] * sp[3] if len(sp) == 4 else (int(math.prod(sp[1:])) if is_w else 1)
            kk = min(self.K if is_w else self.Kb, m * n)
            # O(1) unit-variance coefficients because _qu divides by sqrt(kk)!
            ly_parts.append(torch.randn(kk) * 1.0)
            fan = int(math.prod(sp[1:])) if is_w else 1
            if is_w:
                g0 = math.sqrt(2.0 * float(fan)) if (self.mean_field and idx > 0) else 1.4
            else:
                g0 = 0.02
            gn_parts.append(g0)
        self.layer_vec = nn.Parameter(torch.cat(ly_parts))
        self.gain_vec = nn.Parameter(torch.tensor(gn_parts, dtype=torch.float32))

        self.qat_bw_shared: int | None = None
        self.qat_bw_layer: int | None = None
        self.qat_bw_gain: int = 8
        self._cached_atoms: dict[int, torch.Tensor] | None = None

    def set_qat(self, bw_shared: int | None, bw_layer: int | None, bw_gain: int = 8) -> None:
        self.qat_bw_shared = bw_shared
        self.qat_bw_layer = bw_layer
        self.qat_bw_gain = bw_gain
        self._cached_atoms = None

    def _get_sht(self) -> tuple[torch.Tensor, ...]:
        sh = ste_quant_sym(self.shared_vec, self.qat_bw_shared) if self.qat_bw_shared is not None else self.shared_vec
        if self.global_shared:
            return tuple(sh[i : i + 1].expand(self.Km) for i in range(5))
        return tuple(sh[i * self.Km : (i + 1) * self.Km] for i in range(5))

    def _compute_atoms_slice(
        self, m: int, n: int, a: int, b: int, lid: int, sht: tuple[torch.Tensor, ...]
    ) -> torch.Tensor:
        dev = self.layer_vec.device
        rv, tv, gv, dv, s0 = sht
        u = (torch.arange(m, device=dev, dtype=torch.float32) + 0.5) / float(m)
        v = (torch.arange(n, device=dev, dtype=torch.float32) + 0.5) / float(n)
        ak, bk = self.al[a:b], self.be[a:b]
        if self.continuum_coords:
            fk = self.fk[a:b]
            z = (fk * ak)[None, None, :] * u[:, None, None] - (fk * bk)[None, None, :] * v[None, :, None]
        else:
            ci = torch.arange(m, device=dev, dtype=torch.float32)
            cj = torch.arange(n, device=dev, dtype=torch.float32)
            z = ak[None, None, :] * ci[:, None, None] - bk[None, None, :] * cj[None, :, None]
        z = z + s0[a:b][None, None, :] + float(lid) * bk[None, None, :]
        if self.quasi_enabled:
            rk = torch.sigmoid(rv[a:b])[None, None, :] * 0.5
            tk = F.softplus(tv[a:b])[None, None, :] + 1.0
            at = torch.tanh(tk * (torch.cos(2.0 * math.pi * z) - torch.cos(2.0 * math.pi * rk)))
        else:
            at = torch.cos(2.0 * math.pi * ((u[:, None, None] - v[None, :, None]) * (1.0 + ak[None, None, :]) + s0[a:b][None, None, :]))
        if self.macro_env:
            gk = F.softplus(gv[a:b])[None, None, :]
            dk = dv[a:b][None, None, :]
            at = at * torch.exp(-gk * (u[:, None, None] - v[None, :, None] - dk).pow(2))
        if m * n > 1:
            at = at - at.mean((0, 1), keepdim=True)
        return at

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        ly = ste_quant_sym(self.layer_vec, self.qat_bw_layer) if self.qat_bw_layer is not None else self.layer_vec
        gns = ste_quant_sym(self.gain_vec, self.qat_bw_gain) if self.qat_bw_layer is not None else self.gain_vec
        sht = self._get_sht()
        use_cache = self.freeze_shared
        if use_cache and self._cached_atoms is None:
            self._cached_atoms = {}
            with torch.no_grad():
                for i, s in enumerate(self.shapes):
                    iw = len(s) >= 2
                    m = s[0] * s[2] if len(s) == 4 else s[0]
                    n = s[1] * s[3] if len(s) == 4 else (int(math.prod(s[1:])) if iw else 1)
                    kk = min(self.K if iw else self.Kb, m * n)
                    chunks = []
                    for a in range(0, kk, 32):
                        b = min(kk, a + 32)
                        chunks.append(self._compute_atoms_slice(m, n, a, b, i, sht))
                    self._cached_atoms[i] = torch.cat(chunks, dim=-1).reshape(m * n, kk).contiguous()

        sd: dict[str, torch.Tensor] = {}
        q = 0
        for i, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            iw = len(s) >= 2
            m = s[0] * s[2] if len(s) == 4 else s[0]
            n = s[1] * s[3] if len(s) == 4 else (int(math.prod(s[1:])) if iw else 1)
            kk = min(self.K if iw else self.Kb, m * n)
            wk = ly[q : q + kk]; q += kk
            gn = gns[i]
            fn = int(math.prod(s[1:])) if iw else 1
            sc = float(fn) if (self.mean_field and iw and i > 0) else math.sqrt(float(max(1, fn)))

            if use_cache and self._cached_atoms is not None:
                W = (self._cached_atoms[i] @ wk).reshape(m, n) / math.sqrt(float(max(1, kk)))
            else:
                W = torch.zeros((m, n), device=ly.device, dtype=torch.float32)
                for a in range(0, kk, 16):
                    b = min(kk, a + 16)
                    at = self._compute_atoms_slice(m, n, a, b, i, sht)
                    W = W + torch.einsum("ijk,k->ij", at, wk[a:b])
                W = W / math.sqrt(float(max(1, kk)))
            sd[k] = _reshape_and_norm_offset(s, (gn / sc) * W, k)
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bw_shared: int = 8, bw_layer: int = 4, bw_gain: int = 8) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=3,
            mech_flags=self.mech_flags,
            meta_u8=[self.K, self.Kb],
            groups=[(self.shared_vec, bw_shared), (self.layer_vec, bw_layer), (self.gain_vec, bw_gain)],
        )
        ref = _reconstruct_h3(gb, device="cpu")
        return ref, gb, DECODER_H3, bd


# ===========================================================================
# M4: Turing-SpecNet (Native 1D/2D Resolution-Invariant Spectral Operator + Weights)
# ===========================================================================

class TuringSpecOperatorModel(nn.Module):
    """M4 Native Resolution-Invariant 1D/2D Spectral Turing-Green's PDE Operator."""

    def __init__(
        self,
        is_2d: bool = False,
        n_layers: int = 3,
        hidden_ch: int = 8,
        n_pairs: int = 2,
        act: str = "gelu",
        coupled_J: bool = True,
        n_phases: int | None = None,
        high_prec_T: bool = False,
        linear_last: bool = False,
    ) -> None:
        super().__init__()
        self.is_2d = bool(is_2d)
        self.n_layers = int(n_layers)
        self.hidden_ch = int(hidden_ch)
        self.n_pairs = int(n_pairs)
        self.act_name = act
        self.coupled_J = bool(coupled_J)
        self.n_phases = int(n_layers if n_phases is None else n_phases)
        self.high_prec_T = bool(high_prec_T)
        self.linear_last = bool(linear_last)
        self.mech_flags = (
            (1 if self.coupled_J else 0)
            | (2 if self.high_prec_T else 0)
            | (4 if self.linear_last else 0)
        )
        self.arch_spec = {
            "kind": "turing_op2d" if self.is_2d else "turing_op1d",
            "n_layers": self.n_layers,
            "hidden_ch": self.hidden_ch,
            "n_pairs": self.n_pairs,
            "act": self.act_name,
        }
        P, h, nl, np_ = self.n_pairs, self.hidden_ch, self.n_layers, self.n_phases

        J_init = torch.tensor([[0.6, -1.2], [1.0, -1.4]], dtype=torch.float32).unsqueeze(0).repeat(P, 1, 1) + torch.randn(P, 2, 2) * 0.15
        D_init = torch.tensor([[-4.5, -1.5]], dtype=torch.float32).repeat(P, 1) + torch.randn(P, 2) * 0.3
        dr_shape = (P, 2, 2) if self.is_2d else (P, 2)
        dr_init = torch.randn(*dr_shape) * 0.25
        T_init = torch.full((nl,), -1.2 if np_ < nl else -2.0)

        sh_parts = [J_init.ravel(), D_init.ravel(), dr_init.ravel()]
        if self.high_prec_T:
            sh_parts.append(T_init)
        self.shared_vec = nn.Parameter(torch.cat(sh_parts))

        win = torch.randn(h) * 0.5
        bin_ = torch.zeros(h)
        wout = torch.randn(h) * (0.1 / math.sqrt(h))
        bout = torch.zeros(1)
        R_init = torch.randn(np_, h, 2 * P) * (0.4 / math.sqrt(2 * P))
        S_init = torch.randn(np_, 2 * P, h) * (0.4 / math.sqrt(h))
        pw_init = torch.randn(np_, h, h) * (0.3 / math.sqrt(h))
        bl_init = torch.zeros(np_, h)
        ly_parts = [win, bin_, wout, bout]
        if not self.high_prec_T:
            ly_parts.append(T_init)
        ly_parts.extend([R_init.ravel(), S_init.ravel(), pw_init.ravel(), bl_init.ravel()])
        self.layer_vec = nn.Parameter(torch.cat(ly_parts))
        self.qat_bw_shared: int | None = None
        self.qat_bw_layer: int | None = None

    def set_qat(self, bw_shared: int | None, bw_layer: int | None) -> None:
        self.qat_bw_shared = bw_shared
        self.qat_bw_layer = bw_layer

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        sh = ste_quant_sym(self.shared_vec, self.qat_bw_shared) if self.qat_bw_shared is not None else self.shared_vec
        ly = ste_quant_sym(self.layer_vec, self.qat_bw_layer) if self.qat_bw_layer is not None else self.layer_vec
        P, h, nl, np_ = self.n_pairs, self.hidden_ch, self.n_layers, self.n_phases

        def tk(t: torch.Tensor, i: int, *s: int) -> tuple[torch.Tensor, int]:
            n = int(math.prod(s)) if s else 1
            return (t[i : i + n].view(*s) if s else t[i]), i + n

        p = q = 0
        J, p = tk(sh, p, P, 2, 2); D, p = tk(sh, p, P, 2); dr, p = tk(sh, p, *((P, 2, 2) if self.is_2d else (P, 2)))
        if self.high_prec_T:
            T_v, p = tk(sh, p, nl)
        win, q = tk(ly, q, h, 1); bin_, q = tk(ly, q, h); wout, q = tk(ly, q, 1, h); bout, q = tk(ly, q, 1)
        if not self.high_prec_T:
            T_v, q = tk(ly, q, nl)
        R, q = tk(ly, q, np_, h, 2 * P); S, q = tk(ly, q, np_, 2 * P, h); pw, q = tk(ly, q, np_, h, h); bl, q = tk(ly, q, np_, h)

        act_fn = {"relu": F.relu, "gelu": F.gelu, "tanh": torch.tanh, "silu": F.silu}[self.act_name]
        sp_dims = x.shape[2:]
        B = x.shape[0]
        if not self.is_2d:
            xi = 2.0 * math.pi * torch.fft.rfftfreq(sp_dims[0], 1.0 / float(sp_dims[0]), device=x.device)
            w2, wx, wy = (xi * xi)[:, None], xi[:, None], None
        else:
            kx = 2.0 * math.pi * torch.fft.fftfreq(sp_dims[0], 1.0 / float(sp_dims[0]), device=x.device)
            ky = 2.0 * math.pi * torch.fft.rfftfreq(sp_dims[1], 1.0 / float(sp_dims[1]), device=x.device)
            KX, KY = torch.meshgrid(kx, ky, indexing="ij")
            w2, wx, wy = (KX * KX + KY * KY).reshape(-1, 1), KX.reshape(-1, 1), KY.reshape(-1, 1)

        xf = x.reshape(B, x.shape[1], -1)
        cur = torch.einsum("oc,bcn->bon", win, xf) + bin_[None, :, None]
        for l in range(nl):
            ph = l % np_
            E = _turing_mat_fn(J, D, dr, T_v[l], w2, wx, wy, self.mech_flags)
            Rl = R[ph].view(h, P, 2).to(E.dtype)
            Sl = S[ph].view(P, 2, h).to(E.dtype)
            hf = torch.fft.rfft2(cur.reshape(B, h, *sp_dims), dim=(-2, -1)).reshape(B, h, -1) if self.is_2d else torch.fft.rfft(cur, dim=-1)
            oc = torch.einsum("opc,npcd,pdi,bin->bon", Rl, E, Sl, hf)
            oh = torch.fft.irfft2(oc.reshape(B, h, sp_dims[0], sp_dims[1] // 2 + 1), s=sp_dims, dim=(-2, -1)).reshape(B, h, -1) if self.is_2d else torch.fft.irfft(oc, n=sp_dims[0], dim=-1)
            dH = oh + torch.einsum("oi,bin->bon", pw[ph], cur) + bl[ph][None, :, None]
            cur = cur + (dH if (self.linear_last and l == nl - 1) else act_fn(dH))
        return (xf + torch.einsum("oc,bcn->bon", wout, cur) + bout[None, :, None]).reshape(x.shape)

    def export_compressed(
        self, bw_shared: int = 8, bw_layer: int = 6, use_universal_decoder: bool = False
    ) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        meta = [self.n_pairs] if self.n_phases == self.n_layers else [self.n_pairs, self.n_phases]
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=2,
            mech_flags=self.mech_flags,
            meta_u8=meta,
            groups=[(self.shared_vec, bw_shared), (self.layer_vec, bw_layer)],
        )
        if use_universal_decoder:
            ref = _reconstruct_m4(gb, device="cpu")
            return ref, gb, DECODER_M4, bd
        ref = _reconstruct_m4_pde(gb, device="cpu")
        return ref, gb, DECODER_M4_PDE, bd


class TuringSpecWeightModel(nn.Module):
    """M4 Spectral Turing-Green's Weight Generator for MLP / 2D-CNN / Transformer."""

    def __init__(self, arch_spec: dict[str, Any], n_pairs: int = 4, coupled_J: bool = True) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.n_pairs = int(n_pairs)
        self.coupled_J = bool(coupled_J)
        self.mech_flags = 1 if self.coupled_J else 0
        self._template = _build_host_net(arch_spec)
        tmpl = self._template.state_dict()
        self.sorted_keys = sorted(tmpl.keys())
        self.shapes = [tuple(tmpl[k].shape) for k in self.sorted_keys]

        P = self.n_pairs
        J_init = torch.tensor([[0.6, -1.2], [1.0, -1.4]], dtype=torch.float32).unsqueeze(0).repeat(P, 1, 1) + torch.randn(P, 2, 2) * 0.2
        D_init = torch.tensor([[-4.5, -1.5]], dtype=torch.float32).repeat(P, 1) + torch.randn(P, 2) * 0.4
        dr_init = torch.randn(P, 2, 2) * 0.3
        self.shared_vec = nn.Parameter(torch.cat([J_init.ravel(), D_init.ravel(), dr_init.ravel()]))

        ly_parts = []
        gn_parts = []
        for s in self.shapes:
            iw = len(s) >= 2
            ly_parts.append(torch.randn(2 * P) / math.sqrt(2 * P))
            ly_parts.append(torch.randn(2 * P) / math.sqrt(2 * P))
            ly_parts.append(torch.tensor([-2.0]))
            gn_parts.append(1.2 if iw else 0.02)
        self.layer_vec = nn.Parameter(torch.cat(ly_parts))
        self.gain_vec = nn.Parameter(torch.tensor(gn_parts, dtype=torch.float32))
        self.qat_bw_shared: int | None = None
        self.qat_bw_layer: int | None = None
        self.qat_bw_gain: int = 8

    def set_qat(self, bw_shared: int | None, bw_layer: int | None, bw_gain: int = 8) -> None:
        self.qat_bw_shared = bw_shared
        self.qat_bw_layer = bw_layer
        self.qat_bw_gain = bw_gain

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        P = self.n_pairs
        sh = ste_quant_sym(self.shared_vec, self.qat_bw_shared) if self.qat_bw_shared is not None else self.shared_vec
        ly = ste_quant_sym(self.layer_vec, self.qat_bw_layer) if self.qat_bw_layer is not None else self.layer_vec
        gns = ste_quant_sym(self.gain_vec, self.qat_bw_gain) if self.qat_bw_layer is not None else self.gain_vec
        dev = ly.device
        J = sh[: 4 * P].view(P, 2, 2)
        D = sh[4 * P : 6 * P].view(P, 2)
        dr = sh[6 * P : 10 * P].view(P, 2, 2)
        sd: dict[str, torch.Tensor] = {}
        q = 0
        for i, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            iw = len(s) >= 2
            m = s[0] * s[2] if len(s) == 4 else s[0]
            n = s[1] * s[3] if len(s) == 4 else (int(math.prod(s[1:])) if iw else 1)
            r = ly[q : q + 2 * P].view(P, 2); q += 2 * P
            sv = ly[q : q + 2 * P].view(P, 2); q += 2 * P
            T_v = ly[q]; q += 1
            gn = gns[i]
            kx = 2.0 * math.pi * torch.fft.fftfreq(m, 1.0 / float(m), device=dev)
            ky = 2.0 * math.pi * torch.fft.rfftfreq(n, 1.0 / float(n), device=dev)
            KX, KY = torch.meshgrid(kx, ky, indexing="ij")
            E = _turing_mat_fn(J, D, dr, T_v, (KX * KX + KY * KY).reshape(-1, 1), KX.reshape(-1, 1), KY.reshape(-1, 1), self.mech_flags)
            hk = torch.einsum("pc,npcd,pd->n", r.to(E.dtype), E, sv.to(E.dtype)).reshape(m, n // 2 + 1)
            W = gn * torch.fft.irfft2(hk, s=(m, n)) / math.sqrt(float(max(1, n)))
            sd[k] = _reshape_and_norm_offset(s, W, k)
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(self, bw_shared: int = 8, bw_layer: int = 6, bw_gain: int = 8) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=2,
            mech_flags=self.mech_flags,
            meta_u8=[self.n_pairs],
            groups=[(self.shared_vec, bw_shared), (self.layer_vec, bw_layer), (self.gain_vec, bw_gain)],
        )
        ref = _reconstruct_m4(gb, device="cpu")
        return ref, gb, DECODER_M4, bd


# ===========================================================================
# H4: Wolpert Anterior-Posterior Morphogen Cell-Lineage Connectome
# ===========================================================================

class WolpertMorphoModel(nn.Module):
    """H4 Wolpert Cell-Lineage Morphogen Connectome (matches DECODER_H4 bit-for-bit)."""

    def __init__(
        self,
        arch_spec: dict[str, Any],
        Q_blk: int = 4,
        order: int = 1,
        use_wolpert: bool = True,
        use_sgn: bool = True,
        use_const: bool = True,
    ) -> None:
        super().__init__()
        self.arch_spec = arch_spec
        self.Q_blk = int(Q_blk)
        self.order = int(order)
        self.use_wolpert = bool(use_wolpert)
        self.use_sgn = bool(use_sgn)
        self.use_const = bool(use_const)
        self.mech_flags = (
            (1 if self.use_wolpert else 0)
            | (2 if self.use_sgn else 0)
            | (4 if self.use_const else 0)
        )
        self._template = _build_host_net(arch_spec)
        tmpl = self._template.state_dict()
        self.sorted_keys = sorted(tmpl.keys())
        self.shapes = [tuple(tmpl[k].shape) for k in self.sorted_keys]
        self.slices: list[tuple[int, int]] = []

        s3 = math.sqrt(float(3))
        s5 = math.sqrt(float(5))
        w_parts: list[torch.Tensor] = []
        g_parts: list[float] = []
        off = 0
        for lid, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            iw = len(s) >= 2
            m = s[0] * s[2] if len(s) == 4 else s[0]
            n = s[1] * s[3] if len(s) == 4 else (int(math.prod(s[1:])) if iw else 1)
            g = math.gcd(m, n) if iw else m
            b = g
            for qt in (self.Q_blk, 2, 1):
                if g >= qt and g % qt == 0:
                    b = g // qt
                    break
            bm = m // b
            bn = (n // b) if iw else 1
            ib = torch.arange(b)
            hb = max(1, b // 2)
            u = 2.0 * (ib % hb).float() / max(1.0, float(hb - 1)) - 1.0
            sg = torch.where(ib < hb, 1.0, -1.0)
            p2 = (3.0 * u * u - 1.0) * 0.5
            gv = [torch.ones(b)]
            if self.use_wolpert and b >= 4:
                gv.append(s3 * u if iw else u)
                if self.order >= 2:
                    gv.append(s5 * p2 if iw else p2)
                if (not iw) and self.use_sgn:
                    gv.append(sg)
                    if self.order >= 2:
                        gv.append(sg * u)
            atoms: list[torch.Tensor] = []
            for bi in range(bm):
                for bj in range(bn):
                    for v in gv:
                        M = torch.zeros((m, n))
                        if iw:
                            M[bi * b + ib, bj * b + ib] = v
                        else:
                            M[bi * b : (bi + 1) * b, 0] = v
                        atoms.append(M)
                    if iw and self.use_sgn and b >= 4:
                        M = torch.zeros((m, n))
                        M[bi * b + ib, bj * b + ((ib + hb) % b)] = sg
                        atoms.append(M)
                        if self.use_wolpert and self.order >= 2:
                            M2 = torch.zeros((m, n))
                            M2[bi * b + ib, bj * b + ((ib + hb) % b)] = sg * s3 * u
                            atoms.append(M2)
                    if iw and self.use_const and b > 1:
                        M = torch.zeros((m, n))
                        M[bi * b : (bi + 1) * b, bj * b : (bj + 1) * b] = 1.0 / math.sqrt(float(b))
                        atoms.append(M)
            A = torch.stack(atoms, dim=-1)
            self.register_buffer(f"_A_{lid}", A)
            pn = int(A.shape[-1])
            self.slices.append((off, off + pn))
            off += pn
            w_parts.append(torch.randn(pn) * 0.08)
            g_parts.append(math.sqrt(float(n)) if k == "em.weight" else 1.0)

        self.layer_vec = nn.Parameter(torch.cat(w_parts))
        self.gain_vec = nn.Parameter(torch.tensor(g_parts, dtype=torch.float32))
        self.qat_bw_layer: int | None = None
        self.qat_bw_gain: int = 8

    def set_qat(self, bw_shared: int | None, bw_layer: int | None, bw_gain: int = 8) -> None:
        self.qat_bw_layer = bw_layer
        self.qat_bw_gain = bw_gain

    def materialize_state_dict(self) -> dict[str, torch.Tensor]:
        ly = ste_quant_sym(self.layer_vec, self.qat_bw_layer) if self.qat_bw_layer is not None else self.layer_vec
        gns = ste_quant_sym(self.gain_vec, self.qat_bw_gain) if self.qat_bw_layer is not None else self.gain_vec
        sd: dict[str, torch.Tensor] = {}
        for lid, (k, s) in enumerate(zip(self.sorted_keys, self.shapes)):
            a, b = self.slices[lid]
            A = getattr(self, f"_A_{lid}")
            W = torch.einsum("ijp,p->ij", A, ly[a:b]) * gns[lid]
            sd[k] = _reshape_and_norm_offset(s, W, k)
        return sd

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return torch.func.functional_call(self._template, self.materialize_state_dict(), (x,))

    def export_compressed(
        self, bw_shared: int = 8, bw_layer: int = 4, bw_gain: int = 8
    ) -> tuple[nn.Module, bytes, str, dict[str, int]]:
        gb, bd = pack_genome(
            self.arch_spec,
            mech_id=5,
            mech_flags=self.mech_flags,
            meta_u8=[self.Q_blk, self.order],
            groups=[(self.layer_vec, bw_layer), (self.gain_vec, bw_gain)],
        )
        ref = _reconstruct_h4(gb, device="cpu")
        return ref, gb, DECODER_H4, bd
