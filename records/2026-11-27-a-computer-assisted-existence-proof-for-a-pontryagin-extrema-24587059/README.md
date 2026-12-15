# A computer-assisted existence proof for a Pontryagin extremal of the global Rydberg-blockade CZ gate, with Ω₀T* ∈ [7.611389105, 7.611389110]

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-27 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24587059.svg)](https://doi.org/10.5281/zenodo.24587059)

- **Read:** [rydberg-cz-pontryagin-extremal.pdf](rydberg-cz-pontryagin-extremal.pdf) · [web page](https://decomposition.ai/papers/rydberg-cz-pontryagin-extremal/) · [Zenodo record](https://zenodo.org/records/24587059)
- **Cite:** [doi:10.5281/zenodo.24587059](https://doi.org/10.5281/zenodo.24587059) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Control & Optics
- **Keywords:** Rydberg blockade, controlled-Z gate, neutral atoms, quantum optimal control, time-optimal control, Pontryagin maximum principle, computer-assisted proof, interval arithmetic, Krawczyk test, validated numerics

## Abstract

The controlled-Z gate for two atoms driven by one global laser pulse under perfect Rydberg blockade is treated as a minimum-time control problem with bounded Rabi frequency $|\Omega|\le\Omega_0$ (the model of Jandura and Pupillo, Quantum 6, 712 (2022), arXiv:2202.00903, who found numerically a pulse with $\Omega_0 T\approx 7.612$).

What is proved:

- Theorem 1 (computer-assisted: exact rational interval arithmetic, validated Taylor integration, Krawczyk test, two separately written verifiers). The time-symmetric shooting equations of the Pontryagin maximum principle have exactly one solution in an explicit box of radius $2^{-15}$. It is an exact CZ gate up to single-qubit $z$-rotations, a normal Pontryagin extremal, and its duration satisfies $7.611389105\le\Omega_0T^*\le 7.611389110$.
- Theorem 2 (hand proof). The problem has no abnormal extremals, for any duration. This sharpens the statement of Astolfi, Jandura and Pupillo (arXiv:2512.13549) that abnormal candidates, when existent, are slower.
- Theorem 3 (computer-assisted). In the family of two equal constant-detuning segments with one phase jump (Levine et al., Phys. Rev. Lett. 123, 170503), every exact gate has $\Omega_0T>8.5$, and an exact gate exists with $8.58536\le\Omega_0T\le 8.58537$. The interval $(8.5,\,8.58536)$ is not excluded.

What is not proved: the extremal of Theorem 1 is not shown to be a local or a global minimum of the gate time. No second-order conditions are checked, other extremals are not excluded, and global time-optimality of the $7.61$ pulse remains open.

What rests on hand arguments: the reduction of the gate and extremal conditions to the shooting map, the second-derivative bounds used for the interval Jacobian, a sign estimate, and two elementary lemmas for the two-segment family are proved in the paper by hand and are not machine-checked. Both verifiers implement the same formulas from these lemmas, so they are independent as programs but not at that level.

Relation to Jandura and Pupillo: the enclosure is consistent with their $T^*=7.612$ and refines it. It lies $9.4\times10^{-5}$ (relative difference $1.2\times10^{-5}$) below the duration $7.6114828$ of the pulse in their Table 1, which is listed with infidelity $3.1\times10^{-10}$; the difference is within that tolerance and is physically negligible. Nothing here indicates an error in their work.

Files: the paper (PDF) and a zip with the LaTeX source, the certificate (exact rationals only), the Python verifier (standard library, `fractions.Fraction`), the C++20 verifier (own big-integer arithmetic), a one-command script that runs both, the floating-point generator of the certificate (not trusted by the verifiers), and the log of a verification run. The verifier output also lists checks inherited from the originating project (for example an oscillation-count bound $M\le 251$) that are not claimed in the paper; the README says which.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [rydberg-cz-pontryagin-extremal.pdf](rydberg-cz-pontryagin-extremal.pdf) | 202,568 | `dbba5d94845530ef92beed41742ca39a` |
| [rydberg-cz-pontryagin-extremal-v1.zip](rydberg-cz-pontryagin-extremal-v1.zip) | 300,413 | `d46bfe90a745309e36f5a6608d4df31e` |

## How to cite

```bibtex
@misc{pullagurla_rydberg_cz_pontryagin_extremal,
  author       = {Pullagurla, Aditya Reddy},
  title        = {A computer-assisted existence proof for a Pontryagin extremal of the global Rydberg-blockade CZ gate, with Ω₀T* ∈ [7.611389105, 7.611389110]},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24587059},
  url          = {https://doi.org/10.5281/zenodo.24587059}
}
```
