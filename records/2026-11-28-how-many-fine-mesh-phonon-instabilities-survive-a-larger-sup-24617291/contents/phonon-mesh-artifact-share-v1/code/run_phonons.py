#!/usr/bin/env python3
"""Production TorchSim batched GPU phonon screening & soft-mode distortion runner.

Supports:
  --mode controls          : Run all 6 Rule 4 physical controls (4 stable + 2 unstable perovskites)
  --mode gate_fixed        : Run MDR-PBE 600 Gate on fixed DFT geometries & supercells
  --mode gate_relaxed      : Run MDR-PBE 600 Gate end-to-end (relax + phonon)
  --mode gnome_sample      : Screen GNoME2 10,000-entry seeded sample (chunked + resumable)
  --mode soft_mode_distort : Distort & re-relax consensus-unstable crystals along softest mode
  --mode consensus         : Merge Potential A (Orb-v3) & Potential B (MatterSim) outputs

Backends (--model):
  orb_v3     : orb-v3-conservative-inf-omat (Apache-2.0, precision="float32-highest")
  orb_v3_mpa : orb-v3-conservative-inf-mpa  (Apache-2.0, precision="float32-highest")
  mattersim  : MatterSim-v1.0.0-5M          (MIT)
  mattersim1m: MatterSim-v1.0.0-1M          (MIT)
  sevennet   : SevenNet-Omni (mpa task)     (MIT, optional tiebreaker)
  lj_mock    : CPU Lennard-Jones / EMT mock (unit testing only — NEVER for production!)

Features:
  - TorchSim InFlightAutoBatcher relaxation (FIRE + FrechetCellFilter + FixSymmetry)
  - TorchSim BinningAutoBatcher static force evaluation on Phonopy displaced supercells
  - Append-only JSONL checkpointing every chunk / ~2 minutes + idempotent resume
  - Strict --time-budget-sec graceful wall-clock shutdown + optional --unassign-colab
"""

from __future__ import annotations

import argparse
import concurrent.futures
import gc
import json
import os
import sys
import tarfile
import time
import traceback
from pathlib import Path
from typing import Any, Sequence

import numpy as np
import pandas as pd
from ase import Atoms
from ase.calculators.emt import EMT
from ase.calculators.lj import LennardJones
from ase.filters import FrechetCellFilter
from ase.optimize import FIRE

# Allow running both as `python src/run_phonons.py` and as imported module
SRC_DIR = Path(__file__).resolve().parent
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from controls import CONTROL_SPECS, build_control_structures, evaluate_control_result
from phonon_core import (
    PRIMARY_THRESHOLD_THZ,
    SENSITIVITY_THRESHOLDS_THZ,
    analyze_phonons,
    atoms_to_cif_string,
    build_phonopy_displacements,
    cif_bytes_to_atoms,
    compute_gate_metrics,
    generate_soft_mode_distorted_structures,
    get_spacegroup_info,
    min_interatomic_distance,
    parse_loew_yaml_bz2,
)


def _patch_mattersim_selfloop_bug() -> None:
    """Fix upstream mattersim==1.2.5 float32 self-loop bug in radius_graph_pbc_efficient.

    On skewed/layered cells (e.g., hexagonal halides), radius_graph_pbc_efficient occasionally
    emits zero-distance self-edges (i == j, pbc_offset == [0,0,0], d == 0.0), causing NaN in
    M3GNet radial/angular divisions. Filtering those self-loops matches official MatterSimCalculator
    to ~1e-6 eV/A with 0 NaNs at full batched GPU speed.
    """
    import torch
    import mattersim.datasets.utils.converter as mc
    import mattersim.torchsim.graph_construction as mgc

    if getattr(mc.create_batch_graph_dict, "_modc_selfloop_patched", False):
        return

    def _fixed_create_batch_graph_dict(
        pos: torch.Tensor,
        cell: torch.Tensor,
        atomic_numbers: torch.Tensor,
        num_atoms: torch.Tensor,
        energy: torch.Tensor | None = None,
        forces: torch.Tensor | None = None,
        stress: torch.Tensor | None = None,
        *,
        twobody_cutoff: float = 5.0,
        threebody_cutoff: float = 4.0,
        pbc: torch.Tensor | bool = True,
        max_num_neighbors_threshold: int = 0,
    ) -> dict[str, torch.Tensor]:
        device = pos.device
        dtype = pos.dtype
        n_graphs = cell.shape[0]
        num_atoms = num_atoms.to(torch.long)
        batch = torch.repeat_interleave(torch.arange(n_graphs, device=device), num_atoms)
        if isinstance(pbc, bool):
            pbc_expanded = torch.full((n_graphs, 3), pbc, dtype=torch.bool, device=device)
        elif isinstance(pbc, torch.Tensor):
            pbc_expanded = pbc.unsqueeze(0).expand(n_graphs, -1) if pbc.dim() == 1 else pbc
        else:
            pbc_expanded = torch.tensor(pbc, dtype=torch.bool, device=device).unsqueeze(0).expand(n_graphs, -1)

        edge_index, pbc_offsets, num_edges, _, distances = mc.radius_graph_pbc_efficient(
            pos=pos,
            pbc=pbc_expanded,
            cell=cell,
            natoms=num_atoms,
            radius=twobody_cutoff,
            max_num_neighbors_threshold=max_num_neighbors_threshold,
            max_cell_images_per_dim=(10 if max_num_neighbors_threshold != 0 else sys.maxsize),
        )
        valid = ~((edge_index[0] == edge_index[1]) & (pbc_offsets == 0).all(dim=-1)) & (distances > 1e-6)
        if not bool(valid.all()):
            edge_index = edge_index[:, valid]
            pbc_offsets = pbc_offsets[valid]
            distances = distances[valid]
            num_edges = torch.bincount(batch[edge_index[0]], minlength=n_graphs)

        edge_index = torch.stack([edge_index[1], edge_index[0]], dim=0)
        num_edges = num_edges.to(torch.long)
        triple_bond_indices_global, n_triple_ij, _, num_three_body = mc.compute_threebody_indices_torch(
            edge_indices=edge_index,
            distances=distances,
            num_atoms=num_atoms,
            threebody_cutoff=threebody_cutoff,
        )
        result: dict[str, torch.Tensor] = {
            "atom_pos": pos,
            "cell": cell,
            "pbc_offsets": pbc_offsets.to(dtype),
            "atom_attr": atomic_numbers.unsqueeze(-1).to(dtype),
            "edge_index": edge_index,
            "three_body_indices": triple_bond_indices_global,
            "num_three_body": num_three_body.long(),
            "num_bonds": num_edges,
            "num_triple_ij": n_triple_ij.unsqueeze(-1),
            "num_atoms": num_atoms,
            "num_graphs": torch.scalar_tensor(n_graphs, dtype=torch.long, device=device),
            "batch": batch,
        }
        if energy is not None:
            result["energy"] = energy
        if forces is not None:
            result["forces"] = forces
        if stress is not None:
            result["stress"] = stress
        return result

    _fixed_create_batch_graph_dict._modc_selfloop_patched = True  # type: ignore[attr-defined]
    mc.create_batch_graph_dict = _fixed_create_batch_graph_dict
    mgc.create_batch_graph_dict = _fixed_create_batch_graph_dict


# ---------------------------------------------------------------------------
# Potential Backend Abstraction (TorchSim GPU vs ASE CPU mock)
# ---------------------------------------------------------------------------

class PotentialEngine:
    """Unified interface for batched relaxation and batched single-point forces."""

    def __init__(self, model_key: str, device: str = "auto") -> None:
        self.model_key = model_key
        self.device = device
        self.backend = "cpu_ase"
        self.ts_model = None
        self.ase_calc = None
        self._ms_ckpt: str | None = None
        self._ms_ase_calc: Any = None
        self._load()

    def _load(self) -> None:
        if self.model_key == "lj_mock":
            self.backend = "cpu_ase"
            self.ase_calc = LennardJones(sigma=2.3, epsilon=0.15, rc=6.5, smooth=True)
            return
        if self.model_key == "emt_mock":
            self.backend = "cpu_ase"
            self.ase_calc = EMT()
            return

        import torch
        import torch_sim as ts

        dev = (
            "cuda"
            if (self.device == "auto" and torch.cuda.is_available())
            else ("cpu" if self.device == "auto" else self.device)
        )
        self.device = dev
        self.backend = "torchsim"

        if self.model_key in ("orb_v3", "orb_v3_omat", "orb_v3_mpa"):
            from orb_models.forcefield import pretrained
            from torch_sim.models.orb import OrbModel

            loader = (
                pretrained.orb_v3_conservative_inf_mpa
                if self.model_key == "orb_v3_mpa"
                else pretrained.orb_v3_conservative_inf_omat
            )
            # Pre-registered precision="float32-highest" (Rhodes et al. 2504.06231 App. F)
            # compile=False prevents TorchInductor dynamic-shape recompilation stalls across variable crystal sizes
            orbff, atoms_adapter = loader(device=dev, precision="float32-highest", compile=False)
            self.ts_model = OrbModel(orbff, atoms_adapter, device=dev)
            vram_gb = (
                torch.cuda.get_device_properties(0).total_memory / 1e9
                if dev.startswith("cuda") and torch.cuda.is_available()
                else 24.0
            )
            scale = 1.75 if vram_gb >= 38.0 else (0.65 if vram_gb < 20.0 else 1.0)
            self.max_static_atoms = int(2048 * scale)
            self.max_relax_atoms = int(2048 * scale)
        elif self.model_key in ("mattersim", "mattersim5m", "mattersim1m"):
            ckpt = (
                "MatterSim-v1.0.0-1M"
                if self.model_key == "mattersim1m"
                else "MatterSim-v1.0.0-5M"
            )
            self._ms_ckpt = ckpt
            _patch_mattersim_selfloop_bug()
            try:
                from mattersim.torchsim import get_torchsim_wrapper

                self.ts_model = get_torchsim_wrapper(potential=ckpt, device=dev)
            except Exception:
                from mattersim.forcefield import Potential
                from torch_sim.models.mattersim import MatterSimModel

                raw = Potential.from_checkpoint(
                    load_path=f"{ckpt.lower()}.pth",
                    model_name="m3gnet",
                    device=dev,
                    load_training_state=False,
                )
                self.ts_model = MatterSimModel(model=raw, device=dev)
            vram_gb = (
                torch.cuda.get_device_properties(0).total_memory / 1e9
                if dev.startswith("cuda") and torch.cuda.is_available()
                else 24.0
            )
            scale = 1.75 if vram_gb >= 38.0 else (0.65 if vram_gb < 20.0 else 1.0)
            # With self-loop fix + no-stress static forward, 1152 density-weighted cost runs OOM-free on 24 GB L4
            self.max_static_atoms = int(1152 * scale)
            self.max_relax_atoms = int(1280 * scale)
        elif self.model_key == "sevennet":
            from sevenn.calculator import SevenNetCalculator
            from torch_sim.models.sevennet import SevenNetModel

            calc = SevenNetCalculator(model="7net-omni", modal="mpa", device=dev)
            self.ts_model = SevenNetModel(model=calc.model, device=dev)
            self.max_static_atoms = 1024
            self.max_relax_atoms = 512
        else:
            raise ValueError(f"Unknown model key: {self.model_key}")

    @staticmethod
    def _effective_atom_cost(at: Atoms) -> float:
        """Density-weighted atom memory cost (crucial for 3-body models on dense crystals like diamond C)."""
        nat = len(at)
        try:
            vol = max(float(at.get_volume()), 1.0)
            dens = nat / vol  # atoms / A^3 (typical ~0.05-0.08; diamond C = 0.176)
            scale = max(1.0, (dens / 0.065) ** 1.5)
        except Exception:
            scale = 1.0
        return nat * scale

    def _get_mattersim_ase_calc(self) -> Any:
        """Lazy official MatterSimCalculator fallback (bypasses mattersim.torchsim graph-builder NaN bug)."""
        if self._ms_ase_calc is None:
            from mattersim.forcefield import MatterSimCalculator

            self._ms_ase_calc = MatterSimCalculator(
                load_path=self._ms_ckpt or "MatterSim-v1.0.0-5M", device=self.device
            )
        return self._ms_ase_calc

    def _forward_static_subbatch(self, sub_atoms: Sequence[Atoms]) -> list[dict[str, Any]]:
        import torch_sim as ts

        state = ts.initialize_state(list(sub_atoms), self.ts_model.device, self.ts_model.dtype)
        # Fast path for MatterSim: skip unused stress autograd during Phonopy force evaluation (~1.44x faster)
        if (
            self._ms_ckpt is not None
            and hasattr(self.ts_model, "model")
            and hasattr(self.ts_model, "two_body_cutoff")
        ):
            from mattersim.torchsim.graph_construction import build_graph_from_simstate

            gi = build_graph_from_simstate(
                state,
                twobody_cutoff=self.ts_model.two_body_cutoff,
                threebody_cutoff=self.ts_model.three_body_cutoff,
                max_num_neighbors_threshold=getattr(self.ts_model, "_max_neighbors", 0),
            )
            res = self.ts_model.model.forward(gi, include_forces=True, include_stresses=False)
            energies = res["total_energy"]
            forces_t = res["forces"].reshape(-1, 3)
            energies_np = energies.detach().cpu().reshape(-1).numpy().astype(float)
            forces_np = forces_t.detach().cpu().numpy().astype(float)
            del gi, res, energies, forces_t
        else:
            out = self.ts_model(state)
            energies = out.get("energy", out.get("potential_energy"))
            if energies is None:
                raise KeyError(f"Model output missing energy key; keys={list(out.keys())}")
            energies_np = energies.detach().cpu().reshape(-1).numpy().astype(float)
            forces_np = out["forces"].detach().cpu().numpy().astype(float)
            del out, energies

        parsed: list[dict[str, Any]] = []
        offset = 0
        for idx, at in enumerate(sub_atoms):
            nat = len(at)
            e_i = float(energies_np[idx])
            f_i = forces_np[offset : offset + nat].copy()
            if self._ms_ckpt is not None and not (np.isfinite(e_i) and np.all(np.isfinite(f_i))):
                c = at.copy()
                c.calc = self._get_mattersim_ase_calc()
                e_i = float(c.get_potential_energy())
                f_i = np.array(c.get_forces(), dtype=float)
            parsed.append({"energy": e_i, "forces": f_i})
            offset += nat
        del state
        return parsed

    def static_batch(
        self, atoms_list: Sequence[Atoms], max_memory_scaler: float | None = None
    ) -> list[dict[str, Any]]:
        """Evaluate energy (float eV) and forces (np.ndarray [N, 3] eV/A) for a batch."""
        if not atoms_list:
            return []
        if self.backend == "cpu_ase":
            out = []
            for at in atoms_list:
                c = at.copy()
                c.calc = self.ase_calc
                e = float(c.get_potential_energy())
                f = np.array(c.get_forces(), dtype=float)
                out.append({"energy": e, "forces": f})
            return out

        import torch

        budget = float(max_memory_scaler) if max_memory_scaler is not None else float(getattr(self, "max_static_atoms", 1024))
        parsed: list[dict[str, Any]] = []
        i = 0
        n = len(atoms_list)
        while i < n:
            sub: list[Atoms] = []
            cost_sum = 0.0
            while i < n:
                c_at = self._effective_atom_cost(atoms_list[i])
                if sub and cost_sum + c_at > budget:
                    break
                sub.append(atoms_list[i])
                cost_sum += c_at
                i += 1

            # Evaluate subbatch; handle CUDA OOM strictly OUTSIDE except block so traceback frees GPU tensors
            oom_hit = False
            try:
                parsed.extend(self._forward_static_subbatch(sub))
            except RuntimeError as exc:
                if "out of memory" in str(exc).lower() and len(sub) > 1:
                    oom_hit = True
                else:
                    raise
            if oom_hit:
                gc.collect()
                torch.cuda.empty_cache()
                budget = max(128.0, budget * 0.5)
                mid = len(sub) // 2
                parsed.extend(self.static_batch(sub[:mid], max_memory_scaler=budget))
                parsed.extend(self.static_batch(sub[mid:], max_memory_scaler=budget))
        return parsed

    @staticmethod
    def _relax_one_ase(
        at: Atoms,
        calc: Any,
        *,
        fmax: float,
        max_steps: int,
        preserve_symmetry: bool,
        symprec: float,
    ) -> dict[str, Any]:
        c = at.copy()
        v0 = float(c.get_volume())
        c.calc = calc
        if preserve_symmetry:
            try:
                from ase.constraints import FixSymmetry as ASEFixSymmetry

                c.set_constraint(ASEFixSymmetry(c, symprec=symprec))
            except Exception:
                pass
        fcf = FrechetCellFilter(c)
        opt = FIRE(fcf, logfile=None)
        opt.run(fmax=fmax, steps=max_steps)
        c.set_constraint()
        forces = np.array(c.get_forces(), dtype=float)
        fmax_final = float(np.max(np.linalg.norm(forces, axis=1)))
        e_final = float(c.get_potential_energy())
        v1 = float(c.get_volume())
        dmin = min_interatomic_distance(c)
        vol_ratio = v1 / v0 if v0 > 0 else float("nan")
        ok = (
            np.isfinite(e_final)
            and np.isfinite(fmax_final)
            and fmax_final <= fmax * 1.05
            and 0.5 <= vol_ratio <= 2.0
            and dmin >= 0.50
        )
        return {
            "atoms": c,
            "energy": e_final,
            "energy_per_atom": e_final / len(c),
            "fmax": fmax_final,
            "vol_ratio": vol_ratio,
            "dmin": dmin,
            "converged": bool(ok),
            "soft_converged": bool(
                np.isfinite(fmax_final)
                and fmax_final <= 0.02
                and 0.5 <= vol_ratio <= 2.0
                and dmin >= 0.50
            ),
            "error": None,
        }

    def _torchsim_optimize_atoms(
        self,
        atoms_list: Sequence[Atoms],
        *,
        optimizer_name: str,
        fmax: float,
        max_steps: int,
        preserve_symmetry: bool,
        symprec: float,
    ) -> list[Atoms]:
        import torch_sim as ts

        state = ts.initialize_state(list(atoms_list), self.ts_model.device, self.ts_model.dtype)
        if preserve_symmetry:
            try:
                from torch_sim.constraints import FixSymmetry

                sym_c = FixSymmetry.from_state(
                    state, symprec=symprec, refine_symmetry_state=False
                )
                state.constraints = [sym_c]
            except Exception as exc:
                print(f"[Warn] TorchSim FixSymmetry unavailable ({exc}); relaxing unconstrained.")

        conv_fn = ts.generate_force_convergence_fn(
            force_tol=fmax, include_cell_forces=True
        )
        total_atoms = sum(len(a) for a in atoms_list)
        max_rel_atoms = getattr(self, "max_relax_atoms", 1536)
        if len(atoms_list) <= 2 or total_atoms <= max_rel_atoms:
            ab: Any = False
        else:
            ab = ts.InFlightAutoBatcher(
                model=self.ts_model,
                memory_scales_with="n_atoms",
                max_memory_scaler=float(max_rel_atoms),
                max_memory_padding=0.9,
            )
        opt_enum = getattr(ts.Optimizer, optimizer_name, ts.Optimizer.fire)
        final_state = ts.optimize(
            system=state,
            model=self.ts_model,
            optimizer=opt_enum,
            convergence_fn=conv_fn,
            max_steps=max_steps,
            steps_between_swaps=5,
            autobatcher=ab,
            init_kwargs={"cell_filter": ts.CellFilter.frechet},
            pbar=False,
        )
        rel_atoms = ts.io.state_to_atoms(final_state)
        del state, final_state
        return rel_atoms

    def relax_batch(
        self,
        atoms_list: Sequence[Atoms],
        *,
        fmax: float = 0.005,
        max_steps: int = 300,
        preserve_symmetry: bool = True,
        symprec: float = 0.01,
    ) -> list[dict[str, Any]]:
        """Relax atomic positions and cell vectors (quasi-Newton L-BFGS + FrechetCellFilter,
        with automatic FIRE fallback for any unconverged/non-finite crystal)."""
        if not atoms_list:
            return []

        if self.backend == "cpu_ase":
            return [
                self._relax_one_ase(
                    at,
                    self.ase_calc,
                    fmax=fmax,
                    max_steps=max_steps,
                    preserve_symmetry=preserve_symmetry,
                    symprec=symprec,
                )
                for at in atoms_list
            ]

        v0s = [float(a.get_volume()) for a in atoms_list]
        try:
            relaxed_atoms_list = self._torchsim_optimize_atoms(
                atoms_list,
                optimizer_name="lbfgs",
                fmax=fmax,
                max_steps=max_steps,
                preserve_symmetry=preserve_symmetry,
                symprec=symprec,
            )
        except Exception as lbfgs_exc:
            print(f"[Warn] L-BFGS batch failed ({lbfgs_exc}); falling back to FIRE.")
            gc.collect()
            import torch
            if torch.cuda.is_available():
                torch.cuda.empty_cache()
            relaxed_atoms_list = self._torchsim_optimize_atoms(
                atoms_list,
                optimizer_name="fire",
                fmax=fmax,
                max_steps=max_steps,
                preserve_symmetry=preserve_symmetry,
                symprec=symprec,
            )

        # Evaluate static energy & forces cleanly without constraints to verify true fmax
        finite_mask = [
            bool(np.all(np.isfinite(a.get_positions())) and np.all(np.isfinite(a.get_cell().array)))
            for a in relaxed_atoms_list
        ]
        eval_atoms = [a if ok_f else orig for a, orig, ok_f in zip(relaxed_atoms_list, atoms_list, finite_mask)]
        static_res = self.static_batch(eval_atoms)

        # Retry any crystal that failed L-BFGS convergence or blew up volume/distance with FIRE
        retry_indices: list[int] = []
        for idx, (at_rel, st, v0, ok_f) in enumerate(zip(relaxed_atoms_list, static_res, v0s, finite_mask)):
            forces = st["forces"]
            e_final = st["energy"]
            fmax_final = float(np.max(np.linalg.norm(forces, axis=1))) if ok_f and np.all(np.isfinite(forces)) else float("nan")
            v1 = float(at_rel.get_volume()) if ok_f else float("nan")
            dmin = min_interatomic_distance(at_rel) if ok_f else float("nan")
            vol_ratio = v1 / v0 if (ok_f and v0 > 0) else float("nan")
            soft_ok = (
                ok_f
                and np.isfinite(e_final)
                and np.isfinite(fmax_final)
                and fmax_final <= 0.02
                and 0.5 <= vol_ratio <= 2.0
                and dmin >= 0.50
            )
            if not soft_ok:
                retry_indices.append(idx)

        if retry_indices:
            try:
                fire_inputs = [atoms_list[idx] for idx in retry_indices]
                fire_rel = self._torchsim_optimize_atoms(
                    fire_inputs,
                    optimizer_name="fire",
                    fmax=fmax,
                    max_steps=max_steps,
                    preserve_symmetry=preserve_symmetry,
                    symprec=symprec,
                )
                fire_fin = [
                    bool(np.all(np.isfinite(a.get_positions())) and np.all(np.isfinite(a.get_cell().array)))
                    for a in fire_rel
                ]
                fire_eval = [a if ok_f else orig for a, orig, ok_f in zip(fire_rel, fire_inputs, fire_fin)]
                fire_st = self.static_batch(fire_eval)
                for local_i, global_i in enumerate(retry_indices):
                    if fire_fin[local_i]:
                        relaxed_atoms_list[global_i] = fire_rel[local_i]
                        finite_mask[global_i] = True
                        static_res[global_i] = fire_st[local_i]
            except Exception as fire_exc:
                print(f"[Warn] FIRE retry on {len(retry_indices)} crystals failed ({fire_exc}).")

        results = []
        for at_orig, at_rel, st, v0, ok_f in zip(atoms_list, relaxed_atoms_list, static_res, v0s, finite_mask):
            forces = st["forces"]
            e_final = st["energy"]
            fmax_final = float(np.max(np.linalg.norm(forces, axis=1))) if ok_f and np.all(np.isfinite(forces)) else float("nan")
            v1 = float(at_rel.get_volume()) if ok_f else float("nan")
            dmin = min_interatomic_distance(at_rel) if ok_f else float("nan")
            vol_ratio = v1 / v0 if (ok_f and v0 > 0) else float("nan")

            if self._ms_ckpt is not None and not (
                ok_f and np.isfinite(e_final) and np.isfinite(fmax_final) and 0.5 <= vol_ratio <= 2.0
            ):
                results.append(
                    self._relax_one_ase(
                        at_orig,
                        self._get_mattersim_ase_calc(),
                        fmax=fmax,
                        max_steps=max_steps,
                        preserve_symmetry=preserve_symmetry,
                        symprec=symprec,
                    )
                )
                continue

            ok = (
                np.isfinite(e_final)
                and np.isfinite(fmax_final)
                and fmax_final <= fmax * 1.05
                and 0.5 <= vol_ratio <= 2.0
                and dmin >= 0.50
            )
            results.append(
                {
                    "atoms": at_rel,
                    "energy": e_final,
                    "energy_per_atom": e_final / len(at_rel),
                    "fmax": fmax_final,
                    "vol_ratio": vol_ratio,
                    "dmin": dmin,
                    "converged": bool(ok),
                    "soft_converged": bool(
                        np.isfinite(fmax_final)
                        and fmax_final <= 0.02
                        and 0.5 <= vol_ratio <= 2.0
                        and dmin >= 0.50
                    ),
                    "error": None,
                }
            )
        return results


# ---------------------------------------------------------------------------
# Checkpoint / Resume Helpers
# ---------------------------------------------------------------------------

def load_completed_ids(jsonl_path: Path, id_field: str = "material_id") -> set[str]:
    done: set[str] = set()
    if not jsonl_path.exists():
        return done
    with jsonl_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
                if id_field in rec:
                    done.add(str(rec[id_field]))
            except json.JSONDecodeError:
                # Tolerate truncated tail line from sudden preempt
                continue
    return done


def append_jsonl(jsonl_path: Path, records: Sequence[dict[str, Any]]) -> None:
    jsonl_path.parent.mkdir(parents=True, exist_ok=True)
    with jsonl_path.open("a", encoding="utf-8") as f:
        for rec in records:
            f.write(json.dumps(rec, allow_nan=False) + "\n")
        f.flush()
        os.fsync(f.fileno())


def load_all_jsonl(jsonl_path: Path, id_field: str = "material_id") -> list[dict[str, Any]]:
    """Deduplicate by id_field keeping the latest valid record."""
    latest: dict[str, dict[str, Any]] = {}
    if not jsonl_path.exists():
        return []
    with jsonl_path.open("r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
                if id_field in rec:
                    latest[str(rec[id_field])] = rec
            except json.JSONDecodeError:
                continue
    return list(latest.values())


# ---------------------------------------------------------------------------
# Batched Chunk Processor (Relax + Phonopy Displacements + Soft-Mode Data)
# ---------------------------------------------------------------------------

def process_structure_chunk(
    engine: PotentialEngine,
    items: list[dict[str, Any]],
    *,
    do_relax: bool = True,
    fmax: float = 0.005,
    max_relax_steps: int = 300,
    displacement: float = 0.01,
    is_plusminus: bool = True,
    compute_mesh12: bool = True,
    save_soft_modes_dir: Path | None = None,
    do_soft_mode_distort: bool = False,
    save_raw_phonopy_dir: Path | None = None,
    save_raw_phonopy_ids: set[str] | None = None,
) -> list[dict[str, Any]]:
    """Run batched relaxation and batched Phonopy force evaluation for a chunk of crystals.

    Each item dict has keys: 'material_id', 'atoms', optional 'supercell_matrix', optional 'meta'.
    Isolates per-structure failures cleanly so one pathological crystal never crashes a chunk.
    """
    t_chunk = time.time()
    n = len(items)
    if n == 0:
        return []

    # Step 1: Batched relaxation (or direct static evaluation for fixed-geometry Gate)
    if do_relax:
        batch_relax_err: str | None = None
        try:
            relax_results = engine.relax_batch(
                [x["atoms"] for x in items],
                fmax=fmax,
                max_steps=max_relax_steps,
                preserve_symmetry=True,
            )
        except Exception as batch_exc:
            batch_relax_err = str(batch_exc)
        if batch_relax_err is not None:
            print(f"[Warn] Batch relax failed ({batch_relax_err}); falling back to single-structure relax.")
            gc.collect()
            if engine.backend == "torchsim":
                import torch
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()
            relax_results = []
            for x in items:
                err_one: str | None = None
                try:
                    relax_results.append(
                        engine.relax_batch(
                            [x["atoms"]],
                            fmax=fmax,
                            max_steps=max_relax_steps,
                            preserve_symmetry=True,
                        )[0]
                    )
                except Exception as exc:
                    err_one = f"relax_error: {exc}"
                if err_one is not None:
                    gc.collect()
                    if engine.backend == "torchsim":
                        import torch
                        if torch.cuda.is_available():
                            torch.cuda.empty_cache()
                    relax_results.append(
                        {
                            "atoms": x["atoms"],
                            "energy": None,
                            "energy_per_atom": None,
                            "fmax": None,
                            "vol_ratio": None,
                            "dmin": None,
                            "converged": False,
                            "soft_converged": False,
                            "error": err_one,
                        }
                    )
    else:
        static_init = engine.static_batch([x["atoms"] for x in items])
        relax_results = []
        for x, st in zip(items, static_init):
            at = x["atoms"].copy()
            fmax_init = float(np.max(np.linalg.norm(st["forces"], axis=1)))
            relax_results.append(
                {
                    "atoms": at,
                    "energy": st["energy"],
                    "energy_per_atom": st["energy"] / len(at),
                    "fmax": fmax_init,
                    "vol_ratio": 1.0,
                    "dmin": min_interatomic_distance(at),
                    "converged": True,
                    "soft_converged": True,
                    "error": None,
                }
            )

    # Step 2: Build Phonopy displacements for all usable structures in the chunk
    ph_objs: list[Any] = [None] * n
    smat_capped: list[bool] = [False] * n
    disp_slices: list[tuple[int, int] | None] = [None] * n
    all_disp_atoms: list[Atoms] = []
    build_errors: list[str | None] = [None] * n

    for idx, (item, rres) in enumerate(zip(items, relax_results)):
        if rres["error"] is not None or not rres["soft_converged"]:
            build_errors[idx] = rres["error"] or f"relax_unconverged(fmax={rres['fmax']})"
            continue
        try:
            ph, disp_atoms, _smat, capped = build_phonopy_displacements(
                rres["atoms"],
                supercell_matrix=item.get("supercell_matrix"),
                displacement=displacement,
                is_plusminus=is_plusminus,
            )
            start = len(all_disp_atoms)
            all_disp_atoms.extend(disp_atoms)
            end = len(all_disp_atoms)
            ph_objs[idx] = ph
            smat_capped[idx] = capped
            disp_slices[idx] = (start, end)
        except Exception as exc:
            build_errors[idx] = f"phonopy_build_error: {exc}"

    # Step 3: Batched static force evaluation over ALL displaced supercells in the chunk
    all_forces: list[np.ndarray | None] = [None] * len(all_disp_atoms)
    if all_disp_atoms:
        batch_static_err: str | None = None
        try:
            st_list = engine.static_batch(all_disp_atoms)
            for k, st in enumerate(st_list):
                all_forces[k] = st["forces"]
        except Exception as batch_exc:
            batch_static_err = str(batch_exc)
        if batch_static_err is not None:
            print(f"[Warn] Batch static forces failed ({batch_static_err}); evaluating per structure.")
            gc.collect()
            if engine.backend == "torchsim":
                import torch
                if torch.cuda.is_available():
                    torch.cuda.empty_cache()
            for idx in range(n):
                sl = disp_slices[idx]
                if sl is None:
                    continue
                err_st: str | None = None
                try:
                    sub_res = engine.static_batch(all_disp_atoms[sl[0] : sl[1]])
                    for offset, st in enumerate(sub_res):
                        all_forces[sl[0] + offset] = st["forces"]
                except Exception as exc:
                    err_st = f"static_force_error: {exc}"
                if err_st is not None:
                    gc.collect()
                    if engine.backend == "torchsim":
                        import torch
                        if torch.cuda.is_available():
                            torch.cuda.empty_cache()
                    build_errors[idx] = err_st

    # Step 4: Diagonalize & analyze each crystal
    records: list[dict[str, Any]] = []
    for idx, (item, rres) in enumerate(zip(items, relax_results)):
        mid = str(item["material_id"])
        sg_in = get_spacegroup_info(item["atoms"], symprec=0.01)
        sg_rel = get_spacegroup_info(rres["atoms"], symprec=0.01) if rres["error"] is None else sg_in
        rec: dict[str, Any] = {
            "material_id": mid,
            "model": engine.model_key,
            "do_relax": do_relax,
            "formula": item["atoms"].get_chemical_formula(),
            "sg_initial": sg_in["number"],
            "sg_relaxed": sg_rel["number"],
            "sg_preserved": bool(sg_in["number"] == sg_rel["number"]),
            "relax_converged": bool(rres["converged"]),
            "relax_soft_converged": bool(rres["soft_converged"]),
            "energy_per_atom_ev": (
                round(float(rres["energy_per_atom"]), 6)
                if rres["energy_per_atom"] is not None and np.isfinite(rres["energy_per_atom"])
                else None
            ),
            "relax_fmax_ev_a": (
                round(float(rres["fmax"]), 6)
                if rres["fmax"] is not None and np.isfinite(rres["fmax"])
                else None
            ),
            "relax_vol_ratio": (
                round(float(rres["vol_ratio"]), 5)
                if rres["vol_ratio"] is not None and np.isfinite(rres["vol_ratio"])
                else None
            ),
            "relax_dmin_a": (
                round(float(rres["dmin"]), 5)
                if rres["dmin"] is not None and np.isfinite(rres["dmin"])
                else None
            ),
            "supercell_capped": bool(smat_capped[idx]),
            "status": "ok",
            "error": None,
        }
        if item.get("meta"):
            rec["meta"] = item["meta"]

        if build_errors[idx] is not None or disp_slices[idx] is None:
            rec["status"] = "failed"
            rec["error"] = build_errors[idx] or "missing_displacements"
            records.append(rec)
            continue

        s0, s1 = disp_slices[idx]
        f_slice = all_forces[s0:s1]
        if any(x is None for x in f_slice):
            rec["status"] = "failed"
            rec["error"] = "missing_force_evaluation"
            records.append(rec)
            continue

        try:
            raw_forces_arr = [np.asarray(x, dtype=float) for x in f_slice if x is not None]
            ph_summary, soft_payload = analyze_phonons(
                ph_objs[idx],
                raw_forces_arr,
                compute_mesh12=compute_mesh12,
            )
            rec.update(ph_summary)

            # Optionally save raw forces + Phonopy YAML for independent @verifier recomputation
            if save_raw_phonopy_dir is not None and (
                save_raw_phonopy_ids is None or mid in save_raw_phonopy_ids
            ):
                save_raw_phonopy_dir.mkdir(parents=True, exist_ok=True)
                ph_i = ph_objs[idx]
                ph_i.save(
                    filename=str(save_raw_phonopy_dir / f"{mid}_{engine.model_key}_phonopy.yaml"),
                    settings={"force_sets": True},
                )
                np.savez_compressed(
                    save_raw_phonopy_dir / f"{mid}_{engine.model_key}_raw_forces.npz",
                    cell=rres["atoms"].get_cell().array,
                    scaled_positions=rres["atoms"].get_scaled_positions(),
                    numbers=rres["atoms"].get_atomic_numbers(),
                    masses=rres["atoms"].get_masses(),
                    supercell_matrix=np.asarray(ph_i.supercell_matrix, dtype=int),
                    raw_forces=np.stack(raw_forces_arr, axis=0),
                    omega_min_non_ac_thz=np.array(ph_summary["omega_min_non_ac_thz"], dtype=float),
                    gamma_acoustic_freqs_thz=np.asarray(ph_summary["gamma_acoustic_freqs_thz"], dtype=float),
                )

            # Save soft-mode eigenvector & relaxed geometry for unstable crystals
            if ph_summary["unstable_primary"] and save_soft_modes_dir is not None:
                save_soft_modes_dir.mkdir(parents=True, exist_ok=True)
                eig = soft_payload["eigenvector"]
                np.savez_compressed(
                    save_soft_modes_dir / f"{mid}_{engine.model_key}_softmode.npz",
                    qpoint=np.asarray(soft_payload["qpoint"], dtype=float),
                    band_index=np.array(soft_payload["band_index"], dtype=int),
                    omega_thz=np.array(soft_payload["omega_thz"], dtype=float),
                    eigvec_real=np.real(eig),
                    eigvec_imag=np.imag(eig),
                    cell=rres["atoms"].get_cell().array,
                    positions=rres["atoms"].get_positions(),
                    numbers=rres["atoms"].get_atomic_numbers(),
                )

            # Optional immediate soft-mode distortion (used in Controls & single-model checks)
            if do_soft_mode_distort and ph_summary["unstable_primary"]:
                dist_res = run_soft_mode_distortion_for_one(
                    engine,
                    rres["atoms"],
                    float(rres["energy_per_atom"]),
                    soft_payload["qpoint"],
                    soft_payload["eigenvector"],
                )
                rec.update(dist_res)
        except Exception as exc:
            rec["status"] = "failed"
            rec["error"] = f"phonon_analysis_error: {exc}"

        rec["wall_sec_chunk_avg"] = round((time.time() - t_chunk) / max(n, 1), 3)
        records.append(rec)

    return records


def run_soft_mode_distortion_for_one(
    engine: PotentialEngine,
    prim_atoms: Atoms,
    undistorted_e_per_atom: float,
    qpoint: Sequence[float],
    eigenvector: np.ndarray,
    max_disp_angstrom: float = 0.08,
    fmax: float = 0.01,
    max_steps: int = 300,
) -> dict[str, Any]:
    """Displace along +/- soft mode in minimal commensurate supercell, relax unconstrained,
    pick lower-energy branch, and return energy drop & new symmetry info.
    """
    _undist, at_plus, at_minus, _disp, diag = generate_soft_mode_distorted_structures(
        prim_atoms, qpoint, eigenvector, max_disp_angstrom=max_disp_angstrom
    )
    rel = engine.relax_batch(
        [at_plus, at_minus], fmax=fmax, max_steps=max_steps, preserve_symmetry=False
    )
    valid = [r for r in rel if r["energy_per_atom"] is not None and r["dmin"] is not None and r["dmin"] >= 0.50]
    if not valid:
        return {
            "soft_mode_distort_ok": False,
            "soft_mode_dist_diag": list(diag),
            "soft_mode_delta_e_mev_atom": None,
            "soft_mode_new_sg": None,
        }
    best = min(valid, key=lambda r: float(r["energy_per_atom"]))
    delta_e_mev = (float(best["energy_per_atom"]) - undistorted_e_per_atom) * 1000.0
    sg_new = get_spacegroup_info(best["atoms"], symprec=0.01)
    return {
        "soft_mode_distort_ok": True,
        "soft_mode_dist_diag": list(diag),
        "soft_mode_delta_e_mev_atom": round(delta_e_mev, 4),
        "soft_mode_new_sg": sg_new["number"],
        "soft_mode_new_sg_symbol": sg_new["symbol"],
        "soft_mode_relaxed_fmax_ev_a": round(float(best["fmax"]), 6),
        "soft_mode_distorted_cif": atoms_to_cif_string(best["atoms"]),
    }


# ---------------------------------------------------------------------------
# High-Level Execution Modes
# ---------------------------------------------------------------------------

def run_controls_mode(engine: PotentialEngine, out_dir: Path) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    ctrls = build_control_structures()
    items = [
        {
            "material_id": spec.control_id,
            "atoms": atoms,
            "meta": {"expected_unstable": spec.expected_unstable},
        }
        for spec, atoms in ctrls
    ]
    records = process_structure_chunk(
        engine,
        items,
        do_relax=True,
        fmax=0.005,
        max_relax_steps=300,
        compute_mesh12=True,
        save_soft_modes_dir=out_dir / "soft_modes",
        do_soft_mode_distort=True,
        save_raw_phonopy_dir=out_dir / "verifier_samples" / "controls",
    )
    evals = [evaluate_control_result(spec, rec) for (spec, _), rec in zip(ctrls, records)]
    all_passed = all(e["passed_all"] for e in evals)

    report = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "model": engine.model_key,
        "all_controls_passed": all_passed,
        "evaluations": evals,
        "records": records,
    }
    out_path = out_dir / f"controls_{engine.model_key}.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"[Controls] model={engine.model_key} all_passed={all_passed} -> {out_path}")
    for ev in evals:
        print(
            f"  {ev['control_id']:20s} | exp_unstable={str(ev['expected_unstable']):5s} "
            f"| w_min={ev['omega_min_non_ac_thz']} THz | dE={ev['soft_mode_delta_e_mev_atom']} meV/at "
            f"| PASS={ev['passed_all']}"
        )
    return report


def run_gate_mode(
    engine: PotentialEngine,
    data_dir: Path,
    out_dir: Path,
    *,
    do_relax: bool,
    chunk_size: int = 32,
    max_items: int | None = None,
    time_budget_sec: float | None = None,
) -> dict[str, Any]:
    t0 = time.time()
    out_dir.mkdir(parents=True, exist_ok=True)
    tag = "gate_relaxed" if do_relax else "gate_fixed"
    jsonl_path = out_dir / f"{tag}_{engine.model_key}.jsonl"

    gate_df = pd.read_csv(data_dir / "gate_pbe_600.csv")
    if max_items is not None:
        gate_df = gate_df.iloc[:max_items].copy()

    done_ids = load_completed_ids(jsonl_path)
    yaml_dir = data_dir / "gate_pbe"
    gate_tar = data_dir / "gate_pbe_600_yamls.tar"
    if not yaml_dir.exists() or len(list(yaml_dir.glob("*.yaml.bz2"))) < len(gate_df):
        if gate_tar.exists():
            print(f"[Gate] Extracting {gate_tar} -> {data_dir} ...")
            with tarfile.open(gate_tar, "r") as tf:
                tf.extractall(data_dir, filter="data")

    # Select 20 stratified Gate samples (first 10 DFT-stable + first 10 DFT-unstable)
    # to save full Phonopy YAML + raw forces for independent @verifier recomputation
    verifier_stable = gate_df[gate_df["stable"] == True]["mp_id"].astype(str).head(10).tolist()  # noqa: E712
    verifier_unstable = gate_df[gate_df["stable"] == False]["mp_id"].astype(str).head(10).tolist()  # noqa: E712
    verifier_sample_ids = set(verifier_stable + verifier_unstable)

    pending = [r for _, r in gate_df.iterrows() if str(r["mp_id"]) not in done_ids]
    print(
        f"[Gate/{tag}] model={engine.model_key} total={len(gate_df)} "
        f"already_done={len(done_ids)} pending={len(pending)}"
    )

    for start in range(0, len(pending), chunk_size):
        if time_budget_sec is not None and (time.time() - t0) >= time_budget_sec:
            print(f"[Gate/{tag}] Reached --time-budget-sec={time_budget_sec}; stopping cleanly.")
            break
        batch_rows = pending[start : start + chunk_size]
        items = []
        for r in batch_rows:
            mp_id = str(r["mp_id"])
            ypath = yaml_dir / f"{mp_id}.yaml.bz2"
            prim, smat, _ph = parse_loew_yaml_bz2(ypath)
            items.append(
                {
                    "material_id": mp_id,
                    "atoms": prim,
                    "supercell_matrix": smat if not do_relax else None,
                    "meta": {
                        "dft_stable": bool(r["stable"]),
                        "gate_subset": str(r["gate_subset"]),
                        "nsites_dft": int(r["nsites"]),
                    },
                }
            )
        recs = process_structure_chunk(
            engine,
            items,
            do_relax=do_relax,
            compute_mesh12=False,
            save_raw_phonopy_dir=out_dir / "verifier_samples" / tag,
            save_raw_phonopy_ids=verifier_sample_ids,
        )
        append_jsonl(jsonl_path, recs)
        elapsed = time.time() - t0
        done_now = len(done_ids) + min(start + chunk_size, len(pending))
        print(f"  [Gate/{tag}] {done_now}/{len(gate_df)} completed ({elapsed:.1f}s)")

    all_recs = load_all_jsonl(jsonl_path)
    ok_recs = [r for r in all_recs if r.get("status") == "ok" and r.get("omega_min_non_ac_thz") is not None]
    metrics_summary: dict[str, Any] = {
        "tag": tag,
        "model": engine.model_key,
        "n_completed": len(all_recs),
        "n_ok": len(ok_recs),
        "n_failed": len(all_recs) - len(ok_recs),
        "wall_sec": round(time.time() - t0, 2),
    }
    if ok_recs:
        yt_all = [not bool(r["meta"]["dft_stable"]) for r in ok_recs]
        yp_all = [bool(r["unstable_primary"]) for r in ok_recs]
        metrics_summary["all_600"] = compute_gate_metrics(yt_all, yp_all)

        prev_recs = [r for r in ok_recs if r["meta"]["gate_subset"] == "prevalence_500"]
        if prev_recs:
            yt_p = [not bool(r["meta"]["dft_stable"]) for r in prev_recs]
            yp_p = [bool(r["unstable_primary"]) for r in prev_recs]
            metrics_summary["prevalence_500"] = compute_gate_metrics(yt_p, yp_p)

    summary_path = out_dir / f"{tag}_{engine.model_key}_summary.json"
    summary_path.write_text(json.dumps(metrics_summary, indent=2) + "\n")
    print(f"[Gate/{tag}] Wrote {summary_path}")
    return metrics_summary


def run_gnome_sample_mode(
    engine: PotentialEngine,
    data_dir: Path,
    out_dir: Path,
    *,
    chunk_size: int = 32,
    start_rank: int = 0,
    max_items: int | None = None,
    time_budget_sec: float | None = None,
    compute_mesh12: bool = False,
    save_raw_up_to_rank: int = 0,
) -> dict[str, Any]:
    t0 = time.time()
    out_dir.mkdir(parents=True, exist_ok=True)
    jsonl_path = out_dir / f"gnome_10k_{engine.model_key}.jsonl"
    soft_dir = out_dir / "soft_modes"

    sample_df = pd.read_csv(data_dir / "gnome_sample_10k.csv")
    raw_verifier_ids: set[str] | None = None
    raw_verifier_dir: Path | None = None
    if save_raw_up_to_rank > 0:
        raw_verifier_ids = set(
            sample_df[sample_df["sample_rank"] < save_raw_up_to_rank]["MaterialId"].astype(str).tolist()
        )
        raw_verifier_dir = out_dir / "verifier_samples" / "gnome_10k"
    sample_df = sample_df[sample_df["sample_rank"] >= start_rank].reset_index(drop=True)
    if max_items is not None:
        sample_df = sample_df.iloc[:max_items].copy()

    done_ids = load_completed_ids(jsonl_path)
    pending_df = sample_df[~sample_df["MaterialId"].astype(str).isin(done_ids)].reset_index(drop=True)
    print(
        f"[GNoME] model={engine.model_key} slice={len(sample_df)} "
        f"already_done={len(sample_df) - len(pending_df)} pending={len(pending_df)}"
    )

    cif_tar_path = data_dir / "gnome_sample_10k_cifs.tar.gz"
    if not cif_tar_path.exists():
        raise FileNotFoundError(f"Missing {cif_tar_path}; run src/prepare_data.py first.")

    # Load needed CIF bytes into RAM (~17 MB total for all 10k!) for instant zero-I/O batching
    needed = set(pending_df["MaterialId"].astype(str).tolist())
    cif_bytes: dict[str, bytes] = {}
    if needed:
        with tarfile.open(cif_tar_path, "r:gz") as tf:
            for member in tf.getmembers():
                if not member.isfile():
                    continue
                mid = Path(member.name).stem
                if mid in needed:
                    fobj = tf.extractfile(member)
                    if fobj is not None:
                        cif_bytes[mid] = fobj.read()

    processed_this_run = 0
    for start in range(0, len(pending_df), chunk_size):
        if time_budget_sec is not None and (time.time() - t0) >= time_budget_sec:
            print(f"[GNoME] Reached --time-budget-sec={time_budget_sec}; checkpoint flushed, stopping.")
            break
        sub = pending_df.iloc[start : start + chunk_size]
        items = []
        parse_failures = []
        for _, row in sub.iterrows():
            mid = str(row["MaterialId"])
            raw = cif_bytes.get(mid)
            if raw is None:
                parse_failures.append(
                    {"material_id": mid, "model": engine.model_key, "status": "failed", "error": "missing_cif"}
                )
                continue
            try:
                at = cif_bytes_to_atoms(raw)
                items.append(
                    {
                        "material_id": mid,
                        "atoms": at,
                        "meta": {
                            "sample_rank": int(row["sample_rank"]),
                            "on_hull": bool(row["on_hull"]),
                            "has_radioactive_incl_Bi": bool(row["has_radioactive_incl_Bi"]),
                            "has_oxygen": bool(row["has_oxygen"]),
                            "has_mp_hubbard_u_elem": bool(row["has_mp_hubbard_u_elem"]),
                            "is_metallic_pbe": str(row["is_metallic_pbe"]),
                            "crystal_system": str(row["Crystal System"]),
                            "nsites": int(row["NSites"]),
                            "n_elements": int(row["n_elements"]),
                        },
                    }
                )
            except Exception as exc:
                parse_failures.append(
                    {"material_id": mid, "model": engine.model_key, "status": "failed", "error": f"cif_parse: {exc}"}
                )

        recs = process_structure_chunk(
            engine,
            items,
            do_relax=True,
            compute_mesh12=compute_mesh12,
            save_soft_modes_dir=soft_dir,
            do_soft_mode_distort=False,
            save_raw_phonopy_dir=raw_verifier_dir,
            save_raw_phonopy_ids=raw_verifier_ids,
        )
        append_jsonl(jsonl_path, parse_failures + recs)
        processed_this_run += len(sub)
        elapsed = time.time() - t0
        rate = processed_this_run / max(elapsed, 1e-3)
        print(
            f"  [GNoME] +{processed_this_run}/{len(pending_df)} "
            f"({rate:.2f} struct/s, elapsed {elapsed:.1f}s)"
        )

    all_recs = load_all_jsonl(jsonl_path)
    summary = {
        "model": engine.model_key,
        "n_recorded": len(all_recs),
        "n_ok": sum(1 for r in all_recs if r.get("status") == "ok"),
        "n_unstable_primary": sum(
            1 for r in all_recs if r.get("status") == "ok" and r.get("unstable_primary")
        ),
        "processed_this_run": processed_this_run,
        "wall_sec": round(time.time() - t0, 2),
    }
    (out_dir / f"gnome_10k_{engine.model_key}_status.json").write_text(
        json.dumps(summary, indent=2) + "\n"
    )
    return summary


def merge_dual_consensus(
    jsonl_a: Path,
    jsonl_b: Path,
    out_csv: Path,
    out_summary_json: Path,
    *,
    is_gate: bool = False,
) -> dict[str, Any]:
    """Merge independent Potential A and Potential B JSONL records into consensus table."""
    recs_a = {r["material_id"]: r for r in load_all_jsonl(jsonl_a)}
    recs_b = {r["material_id"]: r for r in load_all_jsonl(jsonl_b)}
    common_ids = sorted(set(recs_a) & set(recs_b))

    rows = []
    for mid in common_ids:
        ra = recs_a[mid]
        rb = recs_b[mid]
        ok_both = (ra.get("status") == "ok") and (rb.get("status") == "ok")
        wa = ra.get("omega_min_non_ac_thz")
        wb = rb.get("omega_min_non_ac_thz")
        ua = bool(ra.get("unstable_primary", False)) if ok_both else None
        ub = bool(rb.get("unstable_primary", False)) if ok_both else None
        consensus_u = (ua and ub) if ok_both else None
        union_u = (ua or ub) if ok_both else None

        row: dict[str, Any] = {
            "material_id": mid,
            "formula": ra.get("formula"),
            "ok_both": ok_both,
            "omega_min_A_thz": wa,
            "omega_min_B_thz": wb,
            "unstable_A": ua,
            "unstable_B": ub,
            "consensus_unstable": consensus_u,
            "union_unstable": union_u,
            "disagree": (ua != ub) if ok_both else None,
            "softest_qpoint_A": json.dumps(ra.get("softest_qpoint")),
            "softest_qpoint_B": json.dumps(rb.get("softest_qpoint")),
            "sg_initial": ra.get("sg_initial"),
            "sg_relaxed_A": ra.get("sg_relaxed"),
            "sg_relaxed_B": rb.get("sg_relaxed"),
            "energy_pa_A_ev": ra.get("energy_per_atom_ev"),
            "energy_pa_B_ev": rb.get("energy_per_atom_ev"),
        }
        if isinstance(ra.get("meta"), dict):
            for k, v in ra["meta"].items():
                row[f"meta_{k}"] = v
        rows.append(row)

    df = pd.DataFrame(rows)
    out_csv.parent.mkdir(parents=True, exist_ok=True)
    df.to_csv(out_csv, index=False)

    ok_df = df[df["ok_both"] == True]  # noqa: E712
    summary: dict[str, Any] = {
        "n_common": int(len(df)),
        "n_ok_both": int(len(ok_df)),
        "n_unstable_A": int(ok_df["unstable_A"].sum()) if len(ok_df) else 0,
        "n_unstable_B": int(ok_df["unstable_B"].sum()) if len(ok_df) else 0,
        "n_consensus_unstable": int(ok_df["consensus_unstable"].sum()) if len(ok_df) else 0,
        "n_union_unstable": int(ok_df["union_unstable"].sum()) if len(ok_df) else 0,
        "n_disagree": int(ok_df["disagree"].sum()) if len(ok_df) else 0,
    }
    if len(ok_df):
        summary["rate_consensus_unstable"] = round(float(ok_df["consensus_unstable"].mean()), 5)
        summary["rate_unstable_A"] = round(float(ok_df["unstable_A"].mean()), 5)
        summary["rate_unstable_B"] = round(float(ok_df["unstable_B"].mean()), 5)
        summary["rate_disagree"] = round(float(ok_df["disagree"].mean()), 5)

        by_thr_rates: dict[str, Any] = {}
        wa_arr = ok_df["omega_min_A_thz"].astype(float)
        wb_arr = ok_df["omega_min_B_thz"].astype(float)
        for thr in SENSITIVITY_THRESHOLDS_THZ:
            ua_t = wa_arr < thr
            ub_t = wb_arr < thr
            cons_t = ua_t & ub_t
            union_t = ua_t | ub_t
            by_thr_rates[str(thr)] = {
                "n_unstable_A": int(ua_t.sum()),
                "n_unstable_B": int(ub_t.sum()),
                "n_consensus_unstable": int(cons_t.sum()),
                "n_union_unstable": int(union_t.sum()),
                "rate_unstable_A": round(float(ua_t.mean()), 5),
                "rate_unstable_B": round(float(ub_t.mean()), 5),
                "rate_consensus_unstable": round(float(cons_t.mean()), 5),
                "rate_union_unstable": round(float(union_t.mean()), 5),
            }
        summary["rates_by_threshold_thz"] = by_thr_rates

    if is_gate and len(ok_df) and "meta_dft_stable" in ok_df.columns:
        yt = (~ok_df["meta_dft_stable"].astype(bool)).tolist()
        summary["gate_metrics_all"] = {
            "model_A": compute_gate_metrics(yt, ok_df["unstable_A"].astype(bool).tolist()),
            "model_B": compute_gate_metrics(yt, ok_df["unstable_B"].astype(bool).tolist()),
            "consensus_intersection": compute_gate_metrics(
                yt, ok_df["consensus_unstable"].astype(bool).tolist()
            ),
            "union": compute_gate_metrics(yt, ok_df["union_unstable"].astype(bool).tolist()),
        }
        prev = ok_df[ok_df["meta_gate_subset"] == "prevalence_500"]
        if len(prev):
            yt_p = (~prev["meta_dft_stable"].astype(bool)).tolist()
            summary["gate_metrics_prevalence_500"] = {
                "model_A": compute_gate_metrics(yt_p, prev["unstable_A"].astype(bool).tolist()),
                "model_B": compute_gate_metrics(yt_p, prev["unstable_B"].astype(bool).tolist()),
                "consensus_intersection": compute_gate_metrics(
                    yt_p, prev["consensus_unstable"].astype(bool).tolist()
                ),
            }

        # Multi-threshold confusion matrices across all pre-registered thresholds
        gate_by_thr: dict[str, Any] = {}
        wa_all = ok_df["omega_min_A_thz"].astype(float)
        wb_all = ok_df["omega_min_B_thz"].astype(float)
        for thr in SENSITIVITY_THRESHOLDS_THZ:
            ua_t = (wa_all < thr).tolist()
            ub_t = (wb_all < thr).tolist()
            cons_t = [a and b for a, b in zip(ua_t, ub_t)]
            union_t = [a or b for a, b in zip(ua_t, ub_t)]
            entry: dict[str, Any] = {
                "all_600": {
                    "model_A": compute_gate_metrics(yt, ua_t),
                    "model_B": compute_gate_metrics(yt, ub_t),
                    "consensus_intersection": compute_gate_metrics(yt, cons_t),
                    "union": compute_gate_metrics(yt, union_t),
                }
            }
            if len(prev):
                yt_p = (~prev["meta_dft_stable"].astype(bool)).tolist()
                ua_p = (prev["omega_min_A_thz"].astype(float) < thr).tolist()
                ub_p = (prev["omega_min_B_thz"].astype(float) < thr).tolist()
                cons_p = [a and b for a, b in zip(ua_p, ub_p)]
                union_p = [a or b for a, b in zip(ua_p, ub_p)]
                entry["prevalence_500"] = {
                    "model_A": compute_gate_metrics(yt_p, ua_p),
                    "model_B": compute_gate_metrics(yt_p, ub_p),
                    "consensus_intersection": compute_gate_metrics(yt_p, cons_p),
                    "union": compute_gate_metrics(yt_p, union_p),
                }
            gate_by_thr[str(thr)] = entry
        summary["gate_metrics_by_threshold_thz"] = gate_by_thr

    out_summary_json.write_text(json.dumps(summary, indent=2) + "\n")
    return summary


def run_soft_mode_distort_mode(
    engine: PotentialEngine,
    consensus_csv: Path,
    soft_modes_dir: Path,
    out_dir: Path,
    *,
    source_model_key: str = "orb_v3",
    max_items: int | None = None,
    time_budget_sec: float | None = None,
    max_disp_angstrom: float = 0.08,
    batch_crystals: int = 16,
) -> dict[str, Any]:
    """Distort & re-relax every consensus-unstable crystal along its softest eigenmode
    in batched GPU groups, saving lower-energy distorted CIFs and exact energy drop dE (meV/atom).
    """
    t0 = time.time()
    out_dir.mkdir(parents=True, exist_ok=True)
    cif_out_dir = out_dir / f"distorted_cifs_{engine.model_key}"
    cif_out_dir.mkdir(parents=True, exist_ok=True)
    jsonl_path = out_dir / f"soft_mode_distort_{engine.model_key}.jsonl"

    df = pd.read_csv(consensus_csv)
    unstable_df = df[df["consensus_unstable"] == True].reset_index(drop=True)  # noqa: E712
    if max_items is not None:
        unstable_df = unstable_df.iloc[:max_items].copy()

    done_ids = load_completed_ids(jsonl_path)
    pending = unstable_df[~unstable_df["material_id"].astype(str).isin(done_ids)].reset_index(drop=True)
    print(
        f"[SoftModeDistort] model={engine.model_key} total_consensus_unstable={len(unstable_df)} "
        f"already_done={len(unstable_df) - len(pending)} pending={len(pending)}"
    )

    processed = 0
    for start in range(0, len(pending), batch_crystals):
        if time_budget_sec is not None and (time.time() - t0) >= time_budget_sec:
            print(f"[SoftModeDistort] Reached --time-budget-sec={time_budget_sec}; stopping cleanly.")
            break
        sub = pending.iloc[start : start + batch_crystals]
        prep_items: list[dict[str, Any]] = []
        fail_recs: list[dict[str, Any]] = []
        for _, row in sub.iterrows():
            mid = str(row["material_id"])
            npz_path = soft_modes_dir / f"{mid}_{source_model_key}_softmode.npz"
            if not npz_path.exists():
                cands = sorted(soft_modes_dir.glob(f"{mid}_*_softmode.npz"))
                if not cands:
                    fail_recs.append(
                        {
                            "material_id": mid,
                            "model": engine.model_key,
                            "status": "failed",
                            "error": f"missing_softmode_npz({npz_path.name})",
                        }
                    )
                    continue
                npz_path = cands[0]
            try:
                d = np.load(npz_path)
                prim = Atoms(
                    numbers=d["numbers"],
                    positions=d["positions"],
                    cell=d["cell"],
                    pbc=True,
                )
                qpt = d["qpoint"]
                eig = d["eigvec_real"] + 1j * d["eigvec_imag"]
                _u, at_plus, at_minus, _disp, diag = generate_soft_mode_distorted_structures(
                    prim, qpt, eig, max_disp_angstrom=max_disp_angstrom
                )
                # Look up THIS model's own symmetry-relaxed energy per atom from consensus_csv
                # so delta_E is strictly same-model vs same-model (avoiding cross-geometry ref bias).
                ref_col = "energy_pa_A_ev" if engine.model_key.startswith("orb") else "energy_pa_B_ev"
                own_ref_e_pa: float | None = None
                if ref_col in row.index and pd.notna(row[ref_col]):
                    own_ref_e_pa = float(row[ref_col])
                prep_items.append(
                    {
                        "mid": mid,
                        "prim": prim,
                        "qpt": qpt,
                        "eig": eig,
                        "at_plus": at_plus,
                        "at_minus": at_minus,
                        "diag": list(diag),
                        "own_ref_e_pa": own_ref_e_pa,
                    }
                )
            except Exception as exc:
                fail_recs.append(
                    {
                        "material_id": mid,
                        "model": engine.model_key,
                        "status": "failed",
                        "error": f"distort_prep_error: {exc}",
                    }
                )

        batch_recs: list[dict[str, Any]] = list(fail_recs)
        if prep_items:
            try:
                # 1. Batched undistorted static energy under THIS engine
                undist_st = engine.static_batch([x["prim"] for x in prep_items])
                # 2. Batched unconstrained L-BFGS relaxation of ALL +/- distorted supercells together
                pm_atoms: list[Atoms] = []
                for x in prep_items:
                    pm_atoms.append(x["at_plus"])
                    pm_atoms.append(x["at_minus"])
                pm_rel = engine.relax_batch(pm_atoms, fmax=0.01, max_steps=300, preserve_symmetry=False)

                for i_item, x in enumerate(prep_items):
                    mid = x["mid"]
                    prim = x["prim"]
                    e_source_pa = float(undist_st[i_item]["energy"]) / len(prim)
                    e_ref_pa = x["own_ref_e_pa"] if x["own_ref_e_pa"] is not None else e_source_pa
                    rel_pair = [pm_rel[2 * i_item], pm_rel[2 * i_item + 1]]
                    valid = [
                        r
                        for r in rel_pair
                        if r["energy_per_atom"] is not None
                        and np.isfinite(r["energy_per_atom"])
                        and r["dmin"] is not None
                        and r["dmin"] >= 0.50
                    ]
                    if not valid:
                        batch_recs.append(
                            {
                                "material_id": mid,
                                "model": engine.model_key,
                                "formula": prim.get_chemical_formula(),
                                "undistorted_e_pa_ev": round(e_ref_pa, 6),
                                "own_sym_relaxed_e_pa_ev": round(e_ref_pa, 6),
                                "source_undistorted_e_pa_ev": round(e_source_pa, 6),
                                "distorted_e_pa_ev": None,
                                "softest_qpoint": [round(float(v), 6) for v in x["qpt"]],
                                "distorted_cif_relpath": None,
                                "status": "failed",
                                "soft_mode_distort_ok": False,
                                "soft_mode_dist_diag": x["diag"],
                                "soft_mode_delta_e_mev_atom": None,
                                "soft_mode_delta_e_vs_source_geom_mev_atom": None,
                                "soft_mode_new_sg": None,
                            }
                        )
                        continue
                    best = min(valid, key=lambda r: float(r["energy_per_atom"]))
                    e_dist_pa = float(best["energy_per_atom"])
                    delta_e_mev = (e_dist_pa - e_ref_pa) * 1000.0
                    delta_e_vs_src_mev = (e_dist_pa - e_source_pa) * 1000.0
                    sg_new = get_spacegroup_info(best["atoms"], symprec=0.01)
                    cfile = cif_out_dir / f"{mid}_distorted.cif"
                    cfile.write_text(atoms_to_cif_string(best["atoms"]))
                    batch_recs.append(
                        {
                            "material_id": mid,
                            "model": engine.model_key,
                            "formula": prim.get_chemical_formula(),
                            "undistorted_e_pa_ev": round(e_ref_pa, 6),
                            "own_sym_relaxed_e_pa_ev": round(e_ref_pa, 6),
                            "source_undistorted_e_pa_ev": round(e_source_pa, 6),
                            "distorted_e_pa_ev": round(e_dist_pa, 6),
                            "softest_qpoint": [round(float(v), 6) for v in x["qpt"]],
                            "distorted_cif_relpath": str(cfile.relative_to(out_dir)),
                            "status": "ok",
                            "soft_mode_distort_ok": True,
                            "soft_mode_dist_diag": x["diag"],
                            "soft_mode_delta_e_mev_atom": round(delta_e_mev, 4),
                            "soft_mode_delta_e_vs_source_geom_mev_atom": round(delta_e_vs_src_mev, 4),
                            "soft_mode_new_sg": sg_new["number"],
                            "soft_mode_new_sg_symbol": sg_new["symbol"],
                            "soft_mode_relaxed_fmax_ev_a": round(float(best["fmax"]), 6),
                        }
                    )
            except Exception as batch_exc:
                print(f"[Warn] Batched soft_mode_distort failed ({batch_exc}); falling back per crystal.")
                for x in prep_items:
                    mid = x["mid"]
                    try:
                        prim = x["prim"]
                        e_source_pa = engine.static_batch([prim])[0]["energy"] / len(prim)
                        e_ref_pa = x["own_ref_e_pa"] if x["own_ref_e_pa"] is not None else e_source_pa
                        dres = run_soft_mode_distortion_for_one(
                            engine, prim, e_ref_pa, x["qpt"], x["eig"], max_disp_angstrom=max_disp_angstrom
                        )
                        cif_rel_path: str | None = None
                        cif_text = dres.pop("soft_mode_distorted_cif", None)
                        if cif_text is not None:
                            cfile = cif_out_dir / f"{mid}_distorted.cif"
                            cfile.write_text(cif_text)
                            cif_rel_path = str(cfile.relative_to(out_dir))
                        de_ref = dres.get("soft_mode_delta_e_mev_atom")
                        e_dist_pa = (e_ref_pa + float(de_ref) / 1000.0) if de_ref is not None else None
                        batch_recs.append(
                            {
                                "material_id": mid,
                                "model": engine.model_key,
                                "formula": prim.get_chemical_formula(),
                                "undistorted_e_pa_ev": round(float(e_ref_pa), 6),
                                "own_sym_relaxed_e_pa_ev": round(float(e_ref_pa), 6),
                                "source_undistorted_e_pa_ev": round(float(e_source_pa), 6),
                                "distorted_e_pa_ev": round(float(e_dist_pa), 6) if e_dist_pa is not None else None,
                                "softest_qpoint": [round(float(v), 6) for v in x["qpt"]],
                                "distorted_cif_relpath": cif_rel_path,
                                "status": "ok" if dres.get("soft_mode_distort_ok") else "failed",
                                **dres,
                            }
                        )
                    except Exception as exc:
                        batch_recs.append(
                            {
                                "material_id": mid,
                                "model": engine.model_key,
                                "status": "failed",
                                "error": f"distort_error: {exc}",
                            }
                        )

        append_jsonl(jsonl_path, batch_recs)
        processed += len(sub)

    all_recs = load_all_jsonl(jsonl_path)
    ok = [r for r in all_recs if r.get("status") == "ok" and r.get("soft_mode_delta_e_mev_atom") is not None]
    lowered = [r for r in ok if float(r["soft_mode_delta_e_mev_atom"]) < -0.1]
    summary = {
        "model": engine.model_key,
        "n_recorded": len(all_recs),
        "n_ok": len(ok),
        "n_energy_lowered_gt_0p1_mev_atom": len(lowered),
        "median_delta_e_mev_atom": (
            round(float(np.median([r["soft_mode_delta_e_mev_atom"] for r in ok])), 4) if ok else None
        ),
        "processed_this_run": processed,
        "wall_sec": round(time.time() - t0, 2),
    }
    (out_dir / f"soft_mode_distort_{engine.model_key}_summary.json").write_text(
        json.dumps(summary, indent=2) + "\n"
    )
    return summary


def maybe_unassign_colab(enabled: bool) -> None:
    if not enabled:
        return
    try:
        from google.colab import runtime  # type: ignore

        print("[Colab] Calling runtime.unassign() to stop billing cleanly.")
        runtime.unassign()
    except Exception:
        pass


def main() -> None:
    parser = argparse.ArgumentParser(description="Module C Batched Phonon Pipeline")
    parser.add_argument(
        "--mode",
        required=True,
        choices=["controls", "gate_fixed", "gate_relaxed", "gnome_sample", "soft_mode_distort", "consensus"],
    )
    parser.add_argument(
        "--model",
        default="orb_v3",
        choices=["orb_v3", "orb_v3_mpa", "mattersim", "mattersim1m", "sevennet", "lj_mock", "emt_mock"],
    )
    parser.add_argument("--device", default="auto")
    parser.add_argument("--data-dir", type=Path, default=SRC_DIR.parent / "data")
    parser.add_argument("--out-dir", type=Path, default=SRC_DIR.parent / "results")
    parser.add_argument("--chunk-size", type=int, default=32)
    parser.add_argument("--start-rank", type=int, default=0)
    parser.add_argument("--max-items", type=int, default=None)
    parser.add_argument("--time-budget-sec", type=float, default=None)
    parser.add_argument("--no-mesh12", action="store_true", help="Skip 12x12x12 diagnostic mesh (now default for speed)")
    parser.add_argument("--with-mesh12", action="store_true", help="Compute optional 12x12x12 diagnostic mesh")
    parser.add_argument("--save-raw-up-to-rank", type=int, default=0, help="Save raw Phonopy YAML + forces for sample_rank < N")
    parser.add_argument("--unassign-colab", action="store_true")
    # For --mode consensus / soft_mode_distort
    parser.add_argument("--jsonl-a", type=Path, default=None)
    parser.add_argument("--jsonl-b", type=Path, default=None)
    parser.add_argument("--consensus-csv", type=Path, default=None)
    parser.add_argument("--soft-modes-dir", type=Path, default=None)
    parser.add_argument("--source-model-key", default="orb_v3")
    parser.add_argument("--is-gate", action="store_true")
    args = parser.parse_args()

    try:
        if args.mode == "consensus":
            if args.jsonl_a is None or args.jsonl_b is None:
                raise ValueError("--jsonl-a and --jsonl-b are required for --mode consensus")
            tag = "gate" if args.is_gate else "gnome_10k"
            summary = merge_dual_consensus(
                args.jsonl_a,
                args.jsonl_b,
                args.out_dir / f"{tag}_consensus.csv",
                args.out_dir / f"{tag}_consensus_summary.json",
                is_gate=args.is_gate,
            )
            print(json.dumps(summary, indent=2))
            return

        engine = PotentialEngine(args.model, device=args.device)
        if args.mode == "controls":
            run_controls_mode(engine, args.out_dir)
        elif args.mode == "gate_fixed":
            run_gate_mode(
                engine,
                args.data_dir,
                args.out_dir,
                do_relax=False,
                chunk_size=args.chunk_size,
                max_items=args.max_items,
                time_budget_sec=args.time_budget_sec,
            )
        elif args.mode == "gate_relaxed":
            run_gate_mode(
                engine,
                args.data_dir,
                args.out_dir,
                do_relax=True,
                chunk_size=args.chunk_size,
                max_items=args.max_items,
                time_budget_sec=args.time_budget_sec,
            )
        elif args.mode == "gnome_sample":
            run_gnome_sample_mode(
                engine,
                args.data_dir,
                args.out_dir,
                chunk_size=args.chunk_size,
                start_rank=args.start_rank,
                max_items=args.max_items,
                time_budget_sec=args.time_budget_sec,
                compute_mesh12=bool(args.with_mesh12 and not args.no_mesh12),
                save_raw_up_to_rank=args.save_raw_up_to_rank,
            )
        elif args.mode == "soft_mode_distort":
            cons_csv = args.consensus_csv or (args.out_dir / "gnome_10k_consensus.csv")
            sdir = args.soft_modes_dir or (args.out_dir / "soft_modes")
            summary = run_soft_mode_distort_mode(
                engine,
                cons_csv,
                sdir,
                args.out_dir,
                source_model_key=args.source_model_key,
                max_items=args.max_items,
                time_budget_sec=args.time_budget_sec,
            )
            print(json.dumps(summary, indent=2))
    finally:
        maybe_unassign_colab(args.unassign_colab)


if __name__ == "__main__":
    main()
