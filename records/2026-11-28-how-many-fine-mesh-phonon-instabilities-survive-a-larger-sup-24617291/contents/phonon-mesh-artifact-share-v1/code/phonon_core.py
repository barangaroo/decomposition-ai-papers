"""Core backend-agnostic phonon, acoustic-mode separation, soft-mode distortion,
and Gate calibration utilities for Module C (GNoME dynamical stability audit).

Implements the exact pre-registered rules in PROTOCOL.md using ASE, Phonopy,
Spglib, NumPy, and SciPy. Runs identically on CPU (unit tests) and Colab GPU.
"""

from __future__ import annotations

import bz2
import io
import math
import tempfile
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Sequence

import numpy as np
import spglib
from ase import Atoms
from ase.io import read as ase_read
from ase.io import write as ase_write
from phonopy import Phonopy, load as phonopy_load
from phonopy.harmonic.dynmat_to_fc import get_commensurate_points
from phonopy.physical_units import get_physical_units
from phonopy.structure.atoms import PhonopyAtoms

VASP_TO_THZ = float(get_physical_units().DefaultToTHz)
PRIMARY_THRESHOLD_THZ = -0.10
SENSITIVITY_THRESHOLDS_THZ = (-0.001, -0.10, -0.30, -1.00)


def ase_to_phonopy_atoms(atoms: Atoms) -> PhonopyAtoms:
    return PhonopyAtoms(
        symbols=atoms.get_chemical_symbols(),
        cell=atoms.get_cell().array.copy(),
        scaled_positions=atoms.get_scaled_positions().copy(),
        masses=atoms.get_masses().copy(),
    )


def phonopy_to_ase_atoms(ph_atoms: PhonopyAtoms) -> Atoms:
    return Atoms(
        symbols=list(ph_atoms.symbols),
        cell=np.array(ph_atoms.cell, dtype=float),
        scaled_positions=np.array(ph_atoms.scaled_positions, dtype=float),
        pbc=True,
    )


def atoms_to_cif_string(atoms: Atoms) -> str:
    buf = io.BytesIO()
    ase_write(buf, atoms, format="cif")
    return buf.getvalue().decode("utf-8")


def cif_bytes_to_atoms(payload: bytes) -> Atoms:
    with tempfile.NamedTemporaryFile(suffix=".cif", delete=True) as tmp:
        tmp.write(payload)
        tmp.flush()
        atoms = ase_read(tmp.name, format="cif")
    atoms.set_pbc(True)
    return atoms


def min_interatomic_distance(atoms: Atoms) -> float:
    """Return shortest periodic interatomic distance (Angstrom) using MIC."""
    n = len(atoms)
    if n < 2:
        # Single-atom cell: shortest lattice vector length
        lengths = atoms.cell.lengths()
        return float(np.min(lengths))
    dmat = atoms.get_all_distances(mic=True)
    np.fill_diagonal(dmat, np.inf)
    d_pair = float(np.min(dmat))
    # Also ensure self-images across short lattice vectors aren't closer
    d_self = float(np.min(atoms.cell.lengths()))
    return min(d_pair, d_self)


def get_spacegroup_info(atoms: Atoms, symprec: float = 0.01) -> dict[str, Any]:
    cell = (
        atoms.get_cell().array,
        atoms.get_scaled_positions(),
        atoms.get_atomic_numbers(),
    )
    dataset = spglib.get_symmetry_dataset(cell, symprec=symprec)
    if dataset is None:
        return {"number": -1, "symbol": "unknown", "hall": "unknown"}
    return {
        "number": int(dataset.number),
        "symbol": str(dataset.international),
        "hall": str(dataset.hall),
    }


def choose_supercell_matrix(
    atoms: Atoms,
    default_rep: int = 2,
    min_length_angstrom: float = 10.0,
    min_axis_for_default: float = 5.0,
    max_supercell_atoms: int = 512,
) -> tuple[np.ndarray, bool]:
    """Pre-registered supercell diagonal matrix selection (PROTOCOL.md Section 4).

    - Default: 2x2x2.
    - Adaptive lower bound: for tiny cells with |a_i| < 5.0 A, increase n_i up to
      ceil(10.0 / |a_i|) while keeping N_prim * n_a * n_b * n_c <= max_supercell_atoms.
    - Adaptive upper cap: if 2x2x2 exceeds max_supercell_atoms, reduce the longest
      axis/axes satisfying |a_i| >= 10.0 A from 2 to 1 (and if still over cap,
      reduce longest remaining axes to 1), flagging capped=True.
    """
    n_prim = len(atoms)
    lengths = np.array(atoms.cell.lengths(), dtype=float)
    reps = np.array([default_rep, default_rep, default_rep], dtype=int)

    # Expand very small unit cells (e.g. 2-atom Si, 5-atom cubic perovskites)
    for i in range(3):
        if lengths[i] < min_axis_for_default and lengths[i] > 0.1:
            target = max(default_rep, int(math.ceil(min_length_angstrom / lengths[i])))
            # Only grow axis i as much as max_supercell_atoms permits
            while reps[i] < target:
                candidate = reps.copy()
                candidate[i] += 1
                if n_prim * int(np.prod(candidate)) <= max_supercell_atoms:
                    reps[i] += 1
                else:
                    break

    capped = False
    if n_prim * int(np.prod(reps)) > max_supercell_atoms:
        capped = True
        # First try stepping down axes that are already >= 10 A, longest first
        for i in np.argsort(-lengths):
            if n_prim * int(np.prod(reps)) <= max_supercell_atoms:
                break
            if reps[i] > 1 and lengths[i] >= min_length_angstrom:
                reps[i] = 1
        # If still above cap, step down remaining longest axes
        for i in np.argsort(-lengths):
            if n_prim * int(np.prod(reps)) <= max_supercell_atoms:
                break
            while reps[i] > 1 and n_prim * int(np.prod(reps)) > max_supercell_atoms:
                reps[i] -= 1

    return np.diag(reps), capped


def build_phonopy_displacements(
    atoms: Atoms,
    supercell_matrix: np.ndarray | None = None,
    displacement: float = 0.01,
    is_plusminus: bool = True,
    symprec: float = 1e-3,
) -> tuple[Phonopy, list[Atoms], np.ndarray, bool]:
    """Generate Phonopy finite-displacement supercells (default 0.01 A, is_plusminus=True)."""
    if supercell_matrix is None:
        smat, capped = choose_supercell_matrix(atoms)
    else:
        smat = np.array(supercell_matrix, dtype=int)
        if smat.shape == (3,):
            smat = np.diag(smat)
        capped = False

    unitcell = ase_to_phonopy_atoms(atoms)
    # Explicitly set primitive_matrix="P" (identity) so ph.primitive has exact 1-to-1
    # atom ordering and lattice basis with `atoms` in Phonopy >= 4.x (avoiding 'auto' rotation/reduction).
    ph = Phonopy(unitcell, supercell_matrix=smat, primitive_matrix="P", symprec=symprec)
    ph.generate_displacements(distance=displacement, is_plusminus=is_plusminus)
    scells = ph.supercells_with_displacements
    if not scells:
        raise RuntimeError("Phonopy generated 0 displaced supercells.")
    disp_atoms = [phonopy_to_ase_atoms(sc) for sc in scells]
    return ph, disp_atoms, smat, capped


def _mass_weighted_translation_basis(masses: np.ndarray) -> np.ndarray:
    """Return 3 orthonormal rigid-translation vectors of shape (3*N, 3) in mass-weighted coords."""
    n = len(masses)
    sqrt_m = np.sqrt(np.asarray(masses, dtype=float))
    norm = float(np.linalg.norm(sqrt_m))
    basis = np.zeros((3 * n, 3), dtype=float)
    for alpha in range(3):
        basis[alpha::3, alpha] = sqrt_m / norm
    return basis


def _signed_thz_from_eigenvalues(eigvals: np.ndarray, factor: float = VASP_TO_THZ) -> np.ndarray:
    """Convert Phonopy dynamical-matrix eigenvalues to signed THz (negative = imaginary)."""
    e = np.real(eigvals)
    return np.sign(e) * np.sqrt(np.abs(e)) * factor


def analyze_phonons(
    ph: Phonopy,
    forces_list: Sequence[np.ndarray],
    *,
    subtract_mean_force: bool = True,
    symmetrize_fc: bool = True,
    compute_mesh12: bool = True,
    thresholds: Sequence[float] = SENSITIVITY_THRESHOLDS_THZ,
    primary_threshold: float = PRIMARY_THRESHOLD_THZ,
) -> tuple[dict[str, Any], dict[str, Any]]:
    """Construct force constants, diagonalize at all commensurate q-points, separate
    the 3 zone-center Gamma acoustic modes via exact translational projection, and
    return (summary_record, soft_mode_payload).
    """
    cleaned_forces: list[np.ndarray] = []
    max_drift_norm = 0.0
    for f in forces_list:
        arr = np.asarray(f, dtype=float)
        if not np.all(np.isfinite(arr)):
            raise ValueError("Non-finite forces encountered in displaced supercell.")
        mean_f = np.mean(arr, axis=0, keepdims=True)
        max_drift_norm = max(max_drift_norm, float(np.linalg.norm(mean_f)))
        if subtract_mean_force:
            arr = arr - mean_f
        cleaned_forces.append(arr)

    ph.forces = cleaned_forces
    ph.produce_force_constants()
    if symmetrize_fc:
        ph.symmetrize_force_constants()

    # Exact commensurate q-points of the supercell (zero Fourier interpolation error)
    smat = np.asarray(ph.supercell_matrix, dtype=int)
    comm_qpoints = np.asarray(get_commensurate_points(smat), dtype=float)
    # Normalize q-points into [0, 1) cleanly so Gamma = [0, 0, 0] is unambiguous
    comm_qpoints = np.mod(comm_qpoints + 1e-12, 1.0) - 1e-12
    comm_qpoints[np.abs(comm_qpoints) < 1e-10] = 0.0

    masses = np.asarray(ph.primitive.masses, dtype=float)
    trans_basis = _mass_weighted_translation_basis(masses)  # (3N, 3)

    all_raw_freqs: list[float] = []
    non_ac_freqs: list[float] = []

    gamma_ac_freqs = [float("nan"), float("nan"), float("nan")]
    gamma_ac_weights = [float("nan"), float("nan"), float("nan")]
    gamma_found = False

    softest_non_ac_freq = float("inf")
    softest_qpoint: np.ndarray | None = None
    softest_band_idx: int = -1
    softest_eigvec: np.ndarray | None = None

    # Vectorized exact diagonalization over ALL commensurate q-points (Phonopy 4.x API)
    ph.run_qpoints(comm_qpoints, with_eigenvectors=True)
    qp_obj = ph.qpoints
    all_qp_freqs = np.asarray(qp_obj.frequencies, dtype=float)
    all_qp_eigvecs = np.asarray(qp_obj.eigenvectors, dtype=np.complex128)

    for q_idx, qpt in enumerate(comm_qpoints):
        freqs = all_qp_freqs[q_idx]
        eigvecs = all_qp_eigvecs[q_idx]  # columns are eigenvectors
        all_raw_freqs.extend(freqs.tolist())

        is_gamma = bool(np.all(np.abs(qpt) < 1e-8))
        if is_gamma:
            gamma_found = True
            # Compute translational projection weights w_trans(nu) = sum_alpha |<t_alpha | e_nu>|^2
            proj = trans_basis.T @ eigvecs  # (3, 3N)
            weights = np.sum(np.abs(proj) ** 2, axis=0)  # (3N,)
            # Identify the 3 acoustic modes as those with largest translational weight
            # (tie-break by smallest |frequency| in case of degenerate 0 modes)
            order = sorted(
                range(len(freqs)),
                key=lambda idx: (-round(float(weights[idx]), 6), abs(float(freqs[idx]))),
            )
            ac_indices = set(order[:3])
            ac_sorted = sorted(ac_indices, key=lambda idx: float(freqs[idx]))
            gamma_ac_freqs = [float(freqs[i]) for i in ac_sorted]
            gamma_ac_weights = [float(weights[i]) for i in ac_sorted]

            for band_idx, fval in enumerate(freqs):
                if band_idx in ac_indices:
                    continue
                non_ac_freqs.append(float(fval))
                if float(fval) < softest_non_ac_freq:
                    softest_non_ac_freq = float(fval)
                    softest_qpoint = qpt.copy()
                    softest_band_idx = int(band_idx)
                    softest_eigvec = eigvecs[:, band_idx].copy()
        else:
            for band_idx, fval in enumerate(freqs):
                non_ac_freqs.append(float(fval))
                if float(fval) < softest_non_ac_freq:
                    softest_non_ac_freq = float(fval)
                    softest_qpoint = qpt.copy()
                    softest_band_idx = int(band_idx)
                    softest_eigvec = eigvecs[:, band_idx].copy()

    if not gamma_found:
        raise RuntimeError("Gamma point (0,0,0) was not found among commensurate q-points.")

    omega_min_raw = float(np.min(all_raw_freqs))
    omega_max = float(np.max(all_raw_freqs))
    # For a 1-atom primitive cell with 1x1x1 supercell, non_ac_freqs could be empty; guard safely
    omega_min_non_ac = float(np.min(non_ac_freqs)) if non_ac_freqs else omega_min_raw

    omega_min_mesh12: float | None = None
    if compute_mesh12:
        ph.run_mesh([12, 12, 12], is_gamma_center=False, is_mesh_symmetry=True)
        omega_min_mesh12 = float(np.min(ph.mesh.frequencies))

    summary: dict[str, Any] = {
        "n_prim_atoms": int(len(ph.primitive)),
        "n_super_atoms": int(len(ph.supercell)),
        "supercell_matrix": smat.tolist(),
        "n_displacements": int(len(cleaned_forces)),
        "n_commensurate_qpoints": int(len(comm_qpoints)),
        "max_mean_force_drift_ev_a": round(max_drift_norm, 6),
        "omega_min_non_ac_thz": round(omega_min_non_ac, 6),
        "omega_min_raw_thz": round(omega_min_raw, 6),
        "omega_max_thz": round(omega_max, 6),
        "omega_min_mesh12_non_gamma_thz": (
            round(omega_min_mesh12, 6) if omega_min_mesh12 is not None else None
        ),
        "gamma_acoustic_freqs_thz": [round(x, 6) for x in gamma_ac_freqs],
        "gamma_acoustic_weights": [round(x, 6) for x in gamma_ac_weights],
        "gamma_acoustic_max_abs_thz": round(max(abs(x) for x in gamma_ac_freqs), 6),
        "softest_qpoint": (
            [round(float(x), 6) for x in softest_qpoint] if softest_qpoint is not None else None
        ),
        "softest_band_index": int(softest_band_idx),
        "unstable_primary": bool(omega_min_non_ac < primary_threshold),
    }

    for thr in thresholds:
        key = f"unstable_lt_{str(thr).replace('-', 'm').replace('.', 'p')}thz"
        summary[key] = bool(omega_min_non_ac < thr)
        key_raw = f"raw_unstable_lt_{str(thr).replace('-', 'm').replace('.', 'p')}thz"
        summary[key_raw] = bool(omega_min_raw < thr)

    soft_payload = {
        "qpoint": softest_qpoint,
        "band_index": softest_band_idx,
        "omega_thz": softest_non_ac_freq,
        "eigenvector": softest_eigvec,
        "masses": masses,
    }
    return summary, soft_payload


def minimal_commensurate_supercell_diag(
    qpoint: Sequence[float], max_denom: int = 8
) -> tuple[int, int, int]:
    """Return minimal diagonal supercell repetitions (d1, d2, d3) commensurate with qpoint."""
    dims: list[int] = []
    for q in qpoint:
        q_mod = float(q) % 1.0
        if abs(q_mod) < 1e-6 or abs(q_mod - 1.0) < 1e-6:
            dims.append(1)
        else:
            frac = Fraction(q_mod).limit_denominator(max_denom)
            dims.append(int(frac.denominator))
    return (dims[0], dims[1], dims[2])


def generate_soft_mode_distorted_structures(
    prim_atoms: Atoms,
    qpoint: Sequence[float],
    eigenvector: np.ndarray,
    max_disp_angstrom: float = 0.08,
    max_denom: int = 8,
) -> tuple[Atoms, Atoms, Atoms, np.ndarray, tuple[int, int, int]]:
    """Construct the minimal commensurate supercell for qpoint and displace atoms
    along +/- delta of the mass-weighted real phonon eigenmode.

    Returns:
        (undistorted_supercell, atoms_plus, atoms_minus, disp_vectors, dist_diag)
        where disp_vectors has shape (N_super, 3) with max_i ||disp_vectors[i]|| == max_disp_angstrom.
    """
    q = np.asarray(qpoint, dtype=float)
    n_prim = len(prim_atoms)
    eig = np.asarray(eigenvector, dtype=np.complex128).reshape(n_prim, 3)
    masses = np.asarray(prim_atoms.get_masses(), dtype=float)
    inv_sqrt_m = 1.0 / np.sqrt(masses)[:, None]

    diag = minimal_commensurate_supercell_diag(q, max_denom=max_denom)
    nx, ny, nz = diag

    cell_prim = prim_atoms.get_cell().array
    pos_prim = prim_atoms.get_positions()
    scaled_prim = prim_atoms.get_scaled_positions()
    symbols_prim = prim_atoms.get_chemical_symbols()

    super_symbols: list[str] = []
    super_positions: list[np.ndarray] = []
    complex_disps: list[np.ndarray] = []

    for ix in range(nx):
        for iy in range(ny):
            for iz in range(nz):
                R_frac = np.array([ix, iy, iz], dtype=float)
                R_cart = R_frac @ cell_prim
                # Phonopy C-type dynamical matrix convention includes internal basis
                # coordinates x_j in the Bloch phase: exp(2*pi*i * q . (R_l + x_j)).
                phases = np.exp(2j * np.pi * ((R_frac[None, :] + scaled_prim) @ q))[:, None]
                u_cell = (eig * inv_sqrt_m) * phases  # (n_prim, 3)
                for j in range(n_prim):
                    super_symbols.append(symbols_prim[j])
                    super_positions.append(pos_prim[j] + R_cart)
                    complex_disps.append(u_cell[j])

    super_cell = np.vstack([nx * cell_prim[0], ny * cell_prim[1], nz * cell_prim[2]])
    undistorted = Atoms(
        symbols=super_symbols,
        positions=np.array(super_positions, dtype=float),
        cell=super_cell,
        pbc=True,
    )

    cdisp = np.array(complex_disps, dtype=np.complex128)
    # Choose real phase angle maximizing the L2 norm of Re(e^{i theta} * cdisp)
    real_disp = np.real(cdisp)
    imag_disp = np.imag(cdisp)
    if np.max(np.linalg.norm(real_disp, axis=1)) < np.max(np.linalg.norm(imag_disp, axis=1)):
        disp = imag_disp
    else:
        disp = real_disp

    # Remove any residual net center-of-mass translation
    super_masses = undistorted.get_masses()[:, None]
    disp = disp - np.sum(super_masses * disp, axis=0, keepdims=True) / np.sum(super_masses)

    max_norm = float(np.max(np.linalg.norm(disp, axis=1)))
    if max_norm < 1e-12:
        raise ValueError("Soft-mode displacement vector collapsed to zero norm.")
    disp = disp * (max_disp_angstrom / max_norm)

    atoms_plus = undistorted.copy()
    atoms_plus.set_positions(undistorted.get_positions() + disp)
    atoms_minus = undistorted.copy()
    atoms_minus.set_positions(undistorted.get_positions() - disp)

    return undistorted, atoms_plus, atoms_minus, disp, diag


def compute_rayleigh_ritz_mode_frequency(
    undistorted_supercell: Atoms,
    disp_vectors: np.ndarray,
    forces_plus: np.ndarray,
    forces_minus: np.ndarray,
    factor: float = VASP_TO_THZ,
) -> dict[str, float]:
    """Compute exact Rayleigh-Ritz projected harmonic frequency along a real supercell
    displacement vector u = disp_vectors (Angstrom) from central-difference DFT forces
    F(+u) and F(-u) (eV/Angstrom).

    In mass-weighted coordinates q_i = sqrt(m_i) u_i, the unit vector is e = q / ||q||.
    By central differences, D e = -(F(+u) - F(-u)) / (2 * ||q|| * sqrt(m)), so:
        omega^2_proj = e^T D e = - sum_i u_i . (F_i(+u) - F_i(-u)) / (2 * sum_i m_i ||u_i||^2)
    in units of eV / (Angstrom^2 * amu). Multiplying sqrt(|omega^2|) by VaspToTHz gives THz.

    By the Rayleigh-Ritz variational theorem for Hermitian dynamical matrices,
    omega^2_min(D_DFT) <= omega^2_proj, so omega_proj < 0 is a mathematically rigorous
    sufficient proof of harmonic dynamical instability.
    """
    u = np.asarray(disp_vectors, dtype=float)
    fp = np.asarray(forces_plus, dtype=float)
    fm = np.asarray(forces_minus, dtype=float)
    masses = np.asarray(undistorted_supercell.get_masses(), dtype=float)

    # Remove any mean-force drift from F(+u) and F(-u)
    fp = fp - np.mean(fp, axis=0, keepdims=True)
    fm = fm - np.mean(fm, axis=0, keepdims=True)

    # Numerator: - u . (F(+u) - F(-u)) / 2  [eV]
    num = -0.5 * float(np.sum(u * (fp - fm)))
    # Denominator: sum_i m_i ||u_i||^2  [amu * A^2]
    denom = float(np.sum(masses * np.sum(u ** 2, axis=1)))
    if denom <= 0.0:
        raise ValueError("Zero mass-weighted displacement norm.")

    eigval = num / denom  # eV / (A^2 * amu)
    signed_thz = float(math.copysign(math.sqrt(abs(eigval)) * factor, eigval))
    return {
        "rayleigh_ritz_eigval_ev_a2_amu": eigval,
        "rayleigh_ritz_omega_thz": signed_thz,
        "max_disp_angstrom": float(np.max(np.linalg.norm(u, axis=1))),
    }


def parse_loew_yaml_bz2(yaml_bz2_path: Path) -> tuple[Atoms, np.ndarray, Phonopy]:
    """Load a Loew et al. (2025) MDR PhononDB-PBE phonopy.yaml.bz2 file.

    Returns (primitive_ase_atoms, supercell_matrix, phonopy_obj).
    """
    raw_bytes = bz2.decompress(yaml_bz2_path.read_bytes())
    with tempfile.NamedTemporaryFile(suffix=".yaml", delete=True) as tmp:
        tmp.write(raw_bytes)
        tmp.flush()
        ph = phonopy_load(tmp.name, primitive_matrix="P", produce_fc=False)
    prim = phonopy_to_ase_atoms(ph.unitcell)
    smat = np.asarray(ph.supercell_matrix, dtype=int)
    return prim, smat, ph


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    """Exact Wilson score 95% confidence interval for binomial proportion k/n."""
    if n <= 0:
        return (float("nan"), float("nan"))
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = (z / denom) * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n))
    return (max(0.0, center - half), min(1.0, center + half))


def compute_gate_metrics(
    y_true_unstable: Sequence[bool], y_pred_unstable: Sequence[bool]
) -> dict[str, Any]:
    """Compute standardized confusion matrix & rates matching Loew 2025 / PhononBench / Crystoria.

    Convention (matching Table 7 of PhononBench & Table 3 of Loew et al. 2025):
      TS = True Stable / Total DFT-Stable (specificity / stable recall)
      FU = False Unstable / Total DFT-Stable (FPR for instability = 1 - TS)
      TU = True Unstable / Total DFT-Unstable (sensitivity / unstable recall)
      FS = False Stable / Total DFT-Unstable (FNR for instability = 1 - TU)
    """
    yt = np.asarray(y_true_unstable, dtype=bool)
    yp = np.asarray(y_pred_unstable, dtype=bool)
    assert len(yt) == len(yp) and len(yt) > 0

    n_total = int(len(yt))
    n_true_u = int(np.sum(yt))
    n_true_s = int(np.sum(~yt))

    tp_u = int(np.sum(yt & yp))       # True Unstable
    fn_u = int(np.sum(yt & ~yp))      # False Stable (missed instability)
    tn_s = int(np.sum(~yt & ~yp))     # True Stable
    fp_u = int(np.sum(~yt & yp))      # False Unstable (false alarm)

    ts_rate = tn_s / n_true_s if n_true_s else float("nan")
    fu_rate = fp_u / n_true_s if n_true_s else float("nan")
    tu_rate = tp_u / n_true_u if n_true_u else float("nan")
    fs_rate = fn_u / n_true_u if n_true_u else float("nan")
    acc = (tp_u + tn_s) / n_total
    bal_acc = 0.5 * (ts_rate + tu_rate)
    ppv_u = tp_u / (tp_u + fp_u) if (tp_u + fp_u) else float("nan")
    npv_s = tn_s / (tn_s + fn_u) if (tn_s + fn_u) else float("nan")

    return {
        "n_total": n_total,
        "n_dft_stable": n_true_s,
        "n_dft_unstable": n_true_u,
        "counts": {"TS": tn_s, "FU": fp_u, "TU": tp_u, "FS": fn_u},
        "TS_rate": round(ts_rate, 5),
        "FU_rate_FPR": round(fu_rate, 5),
        "FU_wilson_95ci": [round(x, 5) for x in wilson_ci(fp_u, n_true_s)],
        "TU_rate_recall": round(tu_rate, 5),
        "FS_rate_FNR": round(fs_rate, 5),
        "FS_wilson_95ci": [round(x, 5) for x in wilson_ci(fn_u, n_true_u)],
        "accuracy": round(acc, 5),
        "balanced_accuracy": round(bal_acc, 5),
        "unstable_precision_PPV": round(ppv_u, 5) if not math.isnan(ppv_u) else None,
        "stable_precision_NPV": round(npv_s, 5) if not math.isnan(npv_s) else None,
    }
