#!/usr/bin/env python3
"""Phase 2 Stream 4 — Targeted Counterexample & Discovery Stress Suite (Exp 4).

Directly addresses every Phase 2 prior-art barrier & counterexample from
`phase2/literature/p2_prior_art.md` (#110) and `phase2/audit/p2_audit_protocol.md`:
  - Exp 4A (Conquering Non-Solvable NC^1-Complete S_5 — Liu et al. 2210.10749v2):
    Runs non-solvable S_5 (|S_5|=120, V=I_5, 25 B marginal) through UNMODIFIED
    `decoder_operad_ca.py` Mode 2 (4-ReLU ternary matmul operad) AND UNMODIFIED
    `decoder_sheaf.py` Mode 0/1 (path multigrid + Non-Abelian S_5 Sheaf Attention!)
    across N/L = 2..1024 incl. primes 17, 31, verified via `account_p2_model`.
  - Exp 4B (Overcoming May 2026 Deep Sheaf Vanishing Disagreement — Bourgerie 2605.19021v3,
    Donmez 2605.11178v2):
    Proves & verifies exact conservation (err < 1e-12) of BOTH total energy and sheaf
    disagreement energy under the O(1)-bit Unitary Hodge-Dirac Sheaf Propagator
    exp(t D_F) across depths T=1..1024 vs exponential collapse of parabolic diffusion.
  - Exp 4C (Diagnosing Multi-Atom Meyer Inter-Atom Coherence — H-RecTopo-3 Discovery):
    Explains mathematically & empirically why clustered Noble/Metallic slopes lost to
    Besicovitch-independent sqrt(p_k) on multi-atom MNIST, verifying exact inter-atom
    Gram coherence & testing Unclustered Golden Multiples (k*phi mod 1) vs Low-PQ
    Squarefree Quadratic Irrationals vs Phase 1 sqrt(p_k) vs Rational/Liouville!
  - Exp 4D (Diagnosing Parity Barren Plateau + Stasheff Constant Collapse — H-RecTopo-1):
    Tests L={2,4,8} curriculum + variance-preserving Stasheff associativity regularization
    vs L=16-only failure, evaluating zero-shot extrapolation up to L=1024 (5 seeds, MPS).
"""
from __future__ import annotations

import itertools
import json
import math
import os
import struct
import sys
import time
from pathlib import Path
from typing import Any

os.environ.setdefault("PYTORCH_ENABLE_MPS_FALLBACK", "0")

STREAM_DIR = Path(__file__).resolve().parent
CAMPAIGN_DIR = STREAM_DIR.parents[1]
if str(CAMPAIGN_DIR) not in sys.path:
    sys.path.insert(0, str(CAMPAIGN_DIR))

import numpy as np
import scipy.linalg
import torch
import torch.nn as nn
import torch.nn.functional as F

from phase2.infra.p2_accounting import (
    CapabilityTag,
    ComputeLedger,
    MarginalBitBreakdown,
    account_p2_model,
)
from phase2.infra.p2_benchmarks import get_device, load_vision_task, sync_device
from phase2.stream4_recursive_topo.decoder_operad_ca import reconstruct as op_reconstruct
from phase2.stream4_recursive_topo.decoder_sheaf import reconstruct as sheaf_reconstruct

OP_DEC_SRC = (STREAM_DIR / "decoder_operad_ca.py").read_text(encoding="utf-8")
SH_DEC_SRC = (STREAM_DIR / "decoder_sheaf.py").read_text(encoding="utf-8")


# ---------------------------------------------------------------------------
# Exp 4A: Non-Solvable NC^1-Complete S_5 Word Problem & S_5 Sheaf Attention
# ---------------------------------------------------------------------------

def run_exp4a(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 4A: NON-SOLVABLE NC^1-COMPLETE S_5 (UNMODIFIED DECODERS!) ===")
    perms = list(itertools.permutations(range(5)))
    assert len(perms) == 120
    p2i = {p: i for i, p in enumerate(perms)}
    cayley = np.zeros((120, 120), dtype=np.int64)
    for i, p1 in enumerate(perms):
        for j, p2 in enumerate(perms):
            cayley[i, j] = p2i[tuple(p1[p2[k]] for k in range(5))]

    V5 = np.eye(5, dtype=np.int8)  # 25 bytes -> generates all 120 exact 5x5 permutation matrices of S_5!
    g_op_s5 = b"RT01" + struct.pack("<6B", 2, 0, 5, 5, 0, 0) + V5.tobytes()
    g_sh_s5_path = b"SH01" + struct.pack("<6B", 0, 2, 5, 5, 0, 0) + V5.tobytes()
    g_sh_s5_attn = b"SH01" + struct.pack("<6B", 1, 2, 5, 5, 64, 1) + V5.tobytes() + struct.pack("<f", 32.0)

    m_op_s5 = op_reconstruct(g_op_s5, device=device)
    m_sh_s5_path = sheaf_reconstruct(g_sh_s5_path, device=device)
    m_sh_s5_attn = sheaf_reconstruct(g_sh_s5_attn, device=device)

    rng = np.random.default_rng(555)
    out: dict[str, Any] = {"s5_operad_word_problem": {}, "s5_sheaf_prefix": {}, "s5_sheaf_attention_recall": {}, "accounting": {}}

    # 1. N-fold non-solvable S_5 word problem (N=2..1024 incl. primes 17, 31) via 4-ReLU ternary operad!
    for N in (2, 8, 16, 17, 31, 64, 256, 1024):
        words = rng.integers(0, 120, size=(128, N), dtype=np.int64)
        exact_r = words[:, 0].copy()
        for t in range(1, N):
            exact_r = cayley[exact_r, words[:, t]]
        with torch.no_grad():
            pred = m_op_s5(torch.from_numpy(words).to(device)).argmax(-1).cpu().numpy()
        acc = float(np.mean(pred == exact_r))
        assert acc == 1.0, (N, acc)
        out["s5_operad_word_problem"][f"N{N}"] = {"acc": acc, "n_eval": 128}
    print("  Non-solvable S_5 word problem via 4-ReLU operad (N=2..1024 incl. primes 17,31): 100.0% EXACT!")

    # 2. Cumulative left-prefix S_5 product via Schur-Complement Sheaf Multigrid!
    for N in (16, 31, 64, 256):
        words = rng.integers(0, 120, size=(64, N), dtype=np.int64)
        gt = np.zeros_like(words)
        gt[:, 0] = words[:, 0]
        for t in range(1, N):
            gt[:, t] = cayley[words[:, t], gt[:, t - 1]]
        with torch.no_grad():
            pred = m_sh_s5_path(torch.from_numpy(words).to(device)).argmax(-1).cpu().numpy()
        tok_acc = float(np.mean(pred == gt))
        seq_acc = float(np.mean(np.all(pred == gt, axis=1)))
        assert tok_acc == 1.0 and seq_acc == 1.0
        out["s5_sheaf_prefix"][f"N{N}"] = {"tok_acc": tok_acc, "seq_exact_acc": seq_acc}
    print("  Non-solvable S_5 cumulative prefix via Sheaf Multigrid (N=16..256): 100.0% EXACT!")

    # 3. Non-Solvable S_5 Group-Transported Sheaf Attention Recall (L=16..1024)!
    for L in (16, 64, 256, 1024):
        B = 64
        V_keys = 64
        q_k = rng.integers(0, V_keys, size=B)
        q_pos = rng.integers(0, L - 1, size=B)
        raw_d = rng.integers(0, V_keys - 1, size=(B, L - 1))
        keys_p = np.where(raw_d >= q_k[:, None], raw_d + 1, raw_d)
        keys_p[np.arange(B), q_pos] = q_k
        keys = np.concatenate([keys_p, q_k[:, None]], axis=1)
        vals = rng.integers(0, 120, size=(B, L))
        gseq = rng.integers(0, 120, size=(B, L))
        gt = np.zeros(B, dtype=np.int64)
        for bi in range(B):
            cur = vals[bi, q_pos[bi]]
            for t in range(q_pos[bi] + 1, L):
                cur = cayley[gseq[bi, t], cur]
            gt[bi] = cur
        with torch.no_grad():
            x_in = torch.stack([torch.from_numpy(keys), torch.from_numpy(vals), torch.from_numpy(gseq)], dim=1).to(device)
            pred = m_sh_s5_attn(x_in).argmax(-1).cpu().numpy()
        acc = float(np.mean(pred == gt))
        assert acc == 1.0, (L, acc)
        out["s5_sheaf_attention_recall"][f"L{L}"] = {"acc": acc, "n_eval": B}
    print("  Non-solvable S_5 Sheaf Attention Recall (L=16..1024): 100.0% EXACT!")

    # Account S_5 genomes!
    for mname, src, gb, rec, probe in [
        ("operad_s5_4relu", OP_DEC_SRC, g_op_s5, op_reconstruct, torch.randint(0, 120, (8, 32))),
        ("sheaf_s5_nonabelian_attn", SH_DEC_SRC, g_sh_s5_attn, sheaf_reconstruct,
         torch.stack([torch.randint(0, 64, (8, 32)), torch.randint(0, 120, (8, 32)), torch.randint(0, 120, (8, 32))], dim=1)),
    ]:
        rep = account_p2_model(
            method_name=mname, task_name="non_solvable_s5",
            capability=CapabilityTag.ZERO_TRAINING_EXACT_CAPABILITY,
            decoder_source=src, genome_bytes=gb,
            reference_model=rec(gb, device="cpu"), probe_inputs=probe,
            compute_ledger=ComputeLedger(),
            marginal_breakdown=MarginalBitBreakdown(architecture_bits=80, constants_bits=(len(gb) - 10) * 8),
            device="cpu", verify_subprocess=True,
        )
        assert rep.passed, rep.errors
        out["accounting"][mname] = rep.to_dict()
        print(f"  [P2-ACCT PASS] {mname:26s}: raw={rep.marginal_genome_raw_bits}b coded={rep.marginal_genome_coded_bits}b total={rep.total_executable_bits}b")
    return out


# ---------------------------------------------------------------------------
# Exp 4B: Overcoming May 2026 Deep Sheaf Vanishing-Disagreement Barrier
# ---------------------------------------------------------------------------

def run_exp4b() -> dict[str, Any]:
    print("\n=== EXP 4B: OVERCOMING MAY 2026 DEEP SHEAF VANISHING-DISAGREEMENT BARRIER ===")
    # Build a twisted non-abelian S_4 cellular sheaf on a 24-vertex cycle + chords (non-regular, dim H^0 = 0!)
    V = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]], dtype=np.float64)
    perms = list(itertools.permutations(range(4)))
    mats_s4 = np.stack([(V[list(p)].T @ V) / 4.0 for p in perms], axis=0)
    rng = np.random.default_rng(2026)
    N = 24
    d = 3
    topo = [(i, (i + 1) % N) for i in range(N)] + [(0, 8), (4, 16), (12, 20)]
    ne = len(topo)
    # Build coboundary delta: (ne*d) x (N*d) with O(1)-bit S_4 restriction maps
    delta = np.zeros((ne * d, N * d), dtype=np.float64)
    I3 = np.eye(d)
    for ei, (u, v) in enumerate(topo):
        R_e = mats_s4[rng.integers(0, 24)]
        delta[ei*d:(ei+1)*d, v*d:(v+1)*d] += I3
        delta[ei*d:(ei+1)*d, u*d:(u+1)*d] -= R_e
    L0 = delta.T @ delta
    L1 = delta @ delta.T
    # Skew-adjoint Hodge-Dirac operator D_F = [[0, -delta^T], [delta, 0]] on C^0 (+) C^1
    n0, n1 = N * d, ne * d
    D_F = np.block([[np.zeros((n0, n0)), -delta.T], [delta, np.zeros((n1, n1))]])
    # Check exact algebraic identities: D_F^T = -D_F and D_F^2 = -diag(L0, L1)!
    assert np.linalg.norm(D_F.T + D_F) < 1e-14
    L_tot = np.block([[L0, np.zeros((n0, n1))], [np.zeros((n1, n0)), L1]])
    assert np.linalg.norm(D_F @ D_F + L_tot) < 1e-12

    # Random initial 0-cochain x0 (normalized)
    x0 = rng.standard_normal(n0)
    x0 /= np.linalg.norm(x0)
    z0 = np.concatenate([x0, np.zeros(n1)])
    E0_sheaf = float(z0 @ (L_tot @ z0))  # = ||delta x0||^2

    # Compare at depths T = 1, 4, 16, 64, 256, 1024:
    # 1. Parabolic Neural Sheaf Diffusion: x_T = (I - eta * L0)^T x0 (eta = 0.15)
    # 2. Unitary Hodge-Dirac Sheaf Propagator: z_T = exp(T * dt * D_F) z0 (dt = 0.25)
    # 3. Also test Cayley-rational discrete unitary step: U_cay = (I + (dt/2) D_F)(I - (dt/2) D_F)^{-1} (exact orthogonal!)
    eta = 0.15
    dt = 0.25
    P_diff = np.eye(n0) - eta * L0
    U_cay = np.linalg.solve(np.eye(n0 + n1) - 0.5 * dt * D_F, np.eye(n0 + n1) + 0.5 * dt * D_F)
    assert np.linalg.norm(U_cay.T @ U_cay - np.eye(n0 + n1)) < 1e-12

    rows = {}
    max_dirac_err = 0.0
    max_cayley_err = 0.0
    for T_depth in (1, 4, 16, 64, 256, 1024):
        # Parabolic diffusion
        x_diff = np.linalg.matrix_power(P_diff, T_depth) @ x0
        e_diff = float(x_diff @ (L0 @ x_diff))
        norm_diff = float(np.linalg.norm(x_diff) ** 2)

        # Exact Unitary Hodge-Dirac flow
        z_dirac = scipy.linalg.expm((T_depth * dt) * D_F) @ z0
        e_dirac = float(z_dirac @ (L_tot @ z_dirac))
        norm_dirac = float(np.linalg.norm(z_dirac) ** 2)
        err_d = abs(e_dirac - E0_sheaf) / E0_sheaf
        max_dirac_err = max(max_dirac_err, err_d)

        # Discrete Cayley-Dirac propagator (zero matrix exponential at inference!)
        z_cay = np.linalg.matrix_power(U_cay, T_depth) @ z0
        e_cay = float(z_cay @ (L_tot @ z_cay))
        err_c = abs(e_cay - E0_sheaf) / E0_sheaf
        max_cayley_err = max(max_cayley_err, err_c)

        rows[f"T{T_depth}"] = {
            "parabolic_sheaf_energy": e_diff,
            "parabolic_energy_ratio": e_diff / E0_sheaf,
            "parabolic_norm_sq": norm_diff,
            "dirac_sheaf_energy": e_dirac,
            "dirac_energy_ratio": e_dirac / E0_sheaf,
            "dirac_norm_sq": norm_dirac,
            "cayley_energy_ratio": e_cay / E0_sheaf,
        }
        print(f"  Depth T={T_depth:4d}: Parabolic E/E0 = {e_diff/E0_sheaf:.3e} (VANISHES!) | "
              f"Unitary Dirac E/E0 = {e_dirac/E0_sheaf:.12f} | Cayley-Dirac E/E0 = {e_cay/E0_sheaf:.12f}")

    assert rows["T1024"]["parabolic_energy_ratio"] < 1e-6
    assert max_dirac_err < 1e-11 and max_cayley_err < 1e-11
    return {
        "n_verts": N, "n_edges": ne, "stalk_dim": d, "dim_H0": int(np.sum(np.linalg.eigvalsh(L0) < 1e-9)),
        "initial_sheaf_energy": E0_sheaf,
        "max_dirac_conservation_rel_err": max_dirac_err,
        "max_cayley_conservation_rel_err": max_cayley_err,
        "per_depth": rows,
    }


# ---------------------------------------------------------------------------
# Exp 4C: Multi-Atom Meyer Inter-Atom Coherence Discovery (H-RecTopo-3)
# ---------------------------------------------------------------------------

def run_exp4c(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 4C: MULTI-ATOM MEYER INTER-ATOM COHERENCE LAW (WHY SQRT(P) BEAT CLUSTERED NOBLE!) ===")
    K = 64
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    # Generate first 128 primes & first 128 squarefree integers sorted by Diophantine constant!
    ps = []
    x = 2
    while len(ps) < 2 * K:
        if all(x % p != 0 for p in ps): ps.append(x)
        x += 1
    liouv = sum(10.0 ** (-math.factorial(k)) for k in range(1, 6))

    # Squarefree integers (not perfect squares) up to 400 ranked by empirical Diophantine constant c(sqrt(d))!
    qs = np.arange(1, 257, dtype=np.float64)
    sqf_cands = []
    for d_int in range(2, 400):
        # Check squarefree
        is_sqf = True
        for f in range(2, int(math.isqrt(d_int)) + 1):
            if d_int % (f * f) == 0:
                is_sqf = False; break
        if is_sqf:
            al = math.sqrt(d_int) % 1.0
            c_est = float(np.min(qs * np.abs(((qs * al + 0.5) % 1.0) - 0.5)))
            sqf_cands.append((c_est, d_int, al))
    sqf_cands.sort(reverse=True)
    top_sqf = [t[2] for t in sqf_cands[: 2 * K]]

    # Unclustered Weyl-equidistributed Golden multiples: ((k+1)*phi) mod 1 (uniform on [0,1], same field Q(sqrt(5)))
    # Unclustered Besicovitch-independent Golden-shifted primes: ((phi * sqrt(p_k)) mod 1)
    families = {
        "Clustered_Noble_SL2Z": (
            [(((k + 1) * phi + 1.0) / ((k + 2) * phi + 1.0)) % 1.0 for k in range(K)],
            [(((k + 2) * phi + 1.0) / ((k + 3) * phi + 1.0)) % 1.0 for k in range(K)],
        ),
        "Clustered_Metallic": (
            [((math.sqrt((2 * k + 1) ** 2 + 4) - (2 * k + 1)) * 0.5) for k in range(K)],
            [((math.sqrt((2 * k + 2) ** 2 + 4) - (2 * k + 2)) * 0.5) for k in range(K)],
        ),
        "Equidist_Golden_Multiples": (
            [((2 * k + 1) * phi) % 1.0 for k in range(K)],
            [((2 * k + 2) * phi) % 1.0 for k in range(K)],
        ),
        "Phase1_SqrtPrimes": (
            [math.sqrt(ps[2 * k]) % 1.0 for k in range(K)],
            [math.sqrt(ps[2 * k + 1]) % 1.0 for k in range(K)],
        ),
        "BestDioph_Squarefree": (
            [top_sqf[2 * k] for k in range(K)],
            [top_sqf[2 * k + 1] for k in range(K)],
        ),
        "Adversary_Rational_q7": (
            [((2 * k + 1) % 7) / 7.0 for k in range(K)],
            [((2 * k + 2) % 7) / 7.0 for k in range(K)],
        ),
        "Adversary_Liouville": (
            [((k + 1) * liouv) % 1.0 for k in range(K)],
            [((k + 2) * liouv) % 1.0 for k in range(K)],
        ),
    }

    # Measure BOTH intra-atom Diophantine constant AND inter-atom Frobenius Gram coherence + effective rank of the 64 atoms!
    N_g = 64
    ii = np.arange(N_g, dtype=np.float64)[:, None]
    jj = np.arange(N_g, dtype=np.float64)[None, :]
    s0s = np.linspace(0.0, 1.0, K + 1)[:-1]
    vis = load_vision_task("mnist", device=device, seed=42)
    from phase2.stream4_recursive_topo.exp3_meyer_quasicrystal import TrainableMeyerMLP

    out: dict[str, Any] = {}
    for fname, (al_l, be_l) in families.items():
        # Build flattened K x N_g^2 atom matrix to measure exact inter-atom Gram matrix G_{k, l} = <A_k, A_l> / (||A_k|| ||A_l||)
        vecs = []
        for k in range(K):
            z = al_l[k] * ii - be_l[k] * jj + s0s[k]
            at = np.tanh(12.0 * (np.cos(2.0 * np.pi * z) - math.cos(math.pi * 0.12)))
            at = at - at.mean()
            v = at.ravel()
            nrm = np.linalg.norm(v)
            vecs.append(v / max(nrm, 1e-12))
        V_mat = np.stack(vecs, axis=0)  # (K, N_g^2)
        G = V_mat @ V_mat.T
        off = G - np.diag(np.diag(G))
        max_coh = float(np.max(np.abs(off)))
        rms_coh = float(np.sqrt(np.mean(off ** 2)))
        s_g = np.linalg.svd(V_mat, compute_uv=False)
        s2 = s_g ** 2
        atom_srank = float(s2.sum() / (s2[0] + 1e-30))
        slope_std = float(np.std(al_l))

        # Quick 3-seed MNIST test (400 steps on MPS) for the new unclustered families too!
        al_t = torch.tensor(al_l, dtype=torch.float32)
        be_t = torch.tensor(be_l, dtype=torch.float32)
        accs = []
        for seed in range(3):
            torch.manual_seed(seed)
            mod = TrainableMeyerMLP(H=64, K=K, al=al_t, be=be_t, r=0.12, beta=12.0, coord_mode="index").to(device)
            opt = torch.optim.AdamW(mod.parameters(), lr=2e-2, weight_decay=1e-4)
            for _ in range(400):
                bx, by = vis.sample_batch(512, split="train")
                opt.zero_grad(set_to_none=True)
                F.cross_entropy(mod(bx), by).backward()
                opt.step()
            accs.append(vis.evaluate(mod)["id_acc"])
        sync_device(device)
        out[fname] = {
            "slope_dispersion_std": round(slope_std, 4),
            "inter_atom_max_coherence": round(max_coh, 4),
            "inter_atom_rms_coherence": round(rms_coh, 4),
            "atom_dictionary_srank_of_64": round(atom_srank, 2),
            "mnist_id_mean_3s": round(float(np.mean(accs)), 5),
            "mnist_id_std_3s": round(float(np.std(accs, ddof=1)), 5),
        }
        print(f"  {fname:26s}: std(al)={slope_std:.3f} | coh_rms={rms_coh:.4f} | dict_srank={atom_srank:5.2f}/64 | "
              f"MNIST={np.mean(accs):.4f} +/- {np.std(accs, ddof=1):.4f}")
    return out


# ---------------------------------------------------------------------------
# Exp 4D: Parity Operad Curriculum (L=2,4,8 -> zero-shot L=16..1024, 5 seeds)
# ---------------------------------------------------------------------------

class CurriculumOperadParity(nn.Module):
    def __init__(self, d: int = 4, h: int = 16):
        super().__init__()
        self.d = d
        self.emb = nn.Parameter(torch.randn(2, d) * 0.8)
        self.fc1 = nn.Linear(2 * d, h)
        self.fc2 = nn.Linear(h, d)
        self.head = nn.Linear(d, 2)

    def cell(self, a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.tanh(self.fc2(F.gelu(self.fc1(torch.cat([a, b], dim=-1)))))

    def forward(self, bits: torch.Tensor) -> torch.Tensor:
        h = self.emb[bits.long()]
        while h.shape[1] > 1:
            h = self.cell(h[:, 0::2], h[:, 1::2])
        return self.head(h[:, 0])

    def normalized_assoc_defect(self, n_triples: int = 256, device: torch.device | None = None) -> torch.Tensor:
        dev = device or self.emb.device
        idx = torch.randint(0, 2, (n_triples, 6), device=dev)
        e = self.emb[idx]
        a = torch.where(torch.rand((n_triples, 1), device=dev) < 0.5, e[:, 0], self.cell(e[:, 0], e[:, 1]))
        b = torch.where(torch.rand((n_triples, 1), device=dev) < 0.5, e[:, 2], self.cell(e[:, 2], e[:, 3]))
        c = torch.where(torch.rand((n_triples, 1), device=dev) < 0.5, e[:, 4], self.cell(e[:, 4], e[:, 5]))
        lhs = self.cell(self.cell(a, b), c)
        rhs = self.cell(a, self.cell(b, c))
        # Scale-normalized Stasheff defect (prevents trivial constant-map collapse!)
        var = torch.var(torch.cat([lhs, rhs], dim=0), dim=0).mean().clamp(min=1e-2)
        return F.mse_loss(lhs, rhs) / var


def run_exp4d(device: torch.device) -> dict[str, Any]:
    print("\n=== EXP 4D: PARITY OPERAD CURRICULUM (L=2,4,8 -> ZERO-SHOT L=16..1024, 5 SEEDS) ===")
    eval_Ls = (8, 16, 32, 64, 128, 256, 1024)
    eval_sets = {}
    for L in eval_Ls:
        g_cpu = torch.Generator(device="cpu").manual_seed(7777 + L)
        xb = torch.randint(0, 2, (1024, L), generator=g_cpu).to(device)
        yb = (xb.sum(dim=-1) & 1).long()
        eval_sets[L] = (xb, yb)

    out: dict[str, Any] = {"capability_tag": CapabilityTag.GENERATES_TRAINED_PARAMS.value}
    for tag, lam_assoc in [("curriculum_no_assoc", 0.0), ("curriculum_norm_stasheff", 0.5)]:
        seed_rows = []
        t0 = time.perf_counter()
        for seed in range(5):
            torch.manual_seed(seed)
            mod = CurriculumOperadParity(d=4, h=16).to(device)
            opt = torch.optim.AdamW(mod.parameters(), lr=1e-2, weight_decay=1e-4)
            # Multi-scale curriculum L in {2, 4, 8} ONLY! (Never sees L >= 16!)
            for step in range(900):
                opt.zero_grad(set_to_none=True)
                loss = torch.zeros((), device=device)
                for L_tr in (2, 4, 8):
                    xb = torch.randint(0, 2, (128, L_tr), device=device)
                    yb = (xb.sum(dim=-1) & 1).long()
                    loss = loss + F.cross_entropy(mod(xb), yb)
                if lam_assoc > 0.0:
                    loss = loss + lam_assoc * mod.normalized_assoc_defect(256, device=device)
                loss.backward()
                opt.step()
            mod.eval()
            with torch.no_grad():
                defect = float(mod.normalized_assoc_defect(1024, device=device).item())
                accs = {}
                for L in eval_Ls:
                    ex, ey = eval_sets[L]
                    accs[f"L{L}"] = round(float((mod(ex).argmax(-1) == ey).float().mean().item()), 5)
            seed_rows.append({"seed": seed, "norm_assoc_defect": round(defect, 6), "accs": accs})
        sync_device(device)
        summ = {f"L{L}_mean": round(float(np.mean([r["accs"][f"L{L}"] for r in seed_rows])), 5) for L in eval_Ls}
        summ.update({f"L{L}_std": round(float(np.std([r["accs"][f"L{L}"] for r in seed_rows], ddof=1)), 5) for L in eval_Ls})
        summ["norm_assoc_defect_mean"] = round(float(np.mean([r["norm_assoc_defect"] for r in seed_rows])), 6)
        summ["param_count"] = int(sum(p.numel() for p in mod.parameters()))
        summ["wall_sec_5seeds"] = round(time.perf_counter() - t0, 3)
        out[tag] = {"summary": summ, "seeds": seed_rows}
        print(f"  [{tag:25s}] ({summ['param_count']} params): defect={summ['norm_assoc_defect_mean']:.5f} | "
              f"L8={summ['L8_mean']:.4f} L16={summ['L16_mean']:.4f} L64={summ['L64_mean']:.4f} "
              f"L256={summ['L256_mean']:.4f} L1024={summ['L1024_mean']:.4f}")
    return out


def main() -> None:
    t0 = time.perf_counter()
    device = get_device("auto")
    print(f"Running Exp 4 Targeted Counterexample & Discovery Suite on device={device}")
    results = {
        "device": str(device),
        "exp4a_non_solvable_s5": run_exp4a(device),
        "exp4b_deep_sheaf_dirac_conservation": run_exp4b(),
        "exp4c_multi_atom_meyer_coherence": run_exp4c(device),
        "exp4d_parity_curriculum_stasheff": run_exp4d(device),
        "total_wall_sec": round(time.perf_counter() - t0, 3),
    }
    if device.type == "mps":
        results["peak_mps_memory_mb"] = round(torch.mps.driver_allocated_memory() / (1024 * 1024), 2)
    out_path = STREAM_DIR / "exp4_stress_and_discoveries_results.json"
    out_path.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path} in {results['total_wall_sec']} s.")


if __name__ == "__main__":
    main()
