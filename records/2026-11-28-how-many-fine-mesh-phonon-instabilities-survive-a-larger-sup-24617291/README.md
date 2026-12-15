# How many fine-mesh phonon instabilities survive a larger supercell? A re-test of 240 cases from Crystoria and GNoME with two machine-learned potentials

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-11-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24617291.svg)](https://doi.org/10.5281/zenodo.24617291)

- **Read:** [phonon-mesh-artifact-share.pdf](phonon-mesh-artifact-share.pdf) · [web page](https://decomposition.ai/papers/phonon-mesh-artifact-share/) · [Zenodo record](https://zenodo.org/records/24617291)
- **Cite:** [doi:10.5281/zenodo.24617291](https://doi.org/10.5281/zenodo.24617291) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Formal Verification · Formal Audits & Bridges
- **Keywords:** phonons, dynamical stability, imaginary phonon modes, Fourier interpolation, supercell convergence, machine-learned interatomic potentials, Crystoria, GNoME, oxides, high-throughput materials screening

## Abstract

High-throughput phonon screens often compute force constants in a $2\times2\times2$ supercell and take the minimum frequency on a Fourier-interpolated $12\times12\times12$ mesh. A finite-displacement calculation is exact only at the $q$-points commensurate with the supercell, so an instability that appears only on the mesh may be an interpolation artifact. This note measures how often.

**What was done.** 1,000 crystals from Crystoria (arXiv:2610.38195) and 992 from GNoME were run with two machine-learned potentials, Orb-v3 and MatterSim. Every crystal that was stable on the exact commensurate $q$-points but below $-0.10$ THz on the mesh (169 crystals, 240 potential–crystal cases) was recomputed with an enlarged supercell, together with 80 stable and 48 unstable controls.

**Computational results.** 51 of the 240 mesh-only cases (21.2%, 95% CI 16.5–26.9) were unstable on the exact $q$-points of the enlarged supercell. For oxides the count was 4 of 83 (4.8%); for non-oxides 47 of 157 (29.9%). None of the stable controls became unstable. The two-model instability rate on coarse $q$-points, after this correction, and on the uncorrected mesh is 9.30%, 10.60%, 15.90% for the Crystoria subset and 2.02%, 2.82%, 5.34% for the GNoME subset.

**What this does not show.** No density-functional calculation was run: “unstable” means unstable for a machine-learned potential. EquFlashV2, the potential behind Crystoria's published labels, was not run, so the error of those labels is not measured. The corrected rates are lower bounds (13.5–28.9% of the cases stayed unresolved), and 48 of the 169 crystals could only be enlarged by one repetition per axis instead of a doubling. The two potentials seldom agree on which individual crystals are unstable. The difference between the two databases (a factor of 3.76 after correction) is reported, not explained. We do not claim priority: two related works (doi:10.1038/s41524-025-01650-1 and doi:10.26434/chemrxiv.15004632/v1) were not read in full. The note has not been refereed.

**How to verify.** `python3 verify/verify.py` (standard library only, under one second) recomputes every count in the note from the per-crystal tables; the last line is `== VERIFY COMPLETE ==` and the output must equal `logs/verify.log`. The archive also holds the raw per-crystal outputs and the code that produced them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [phonon-mesh-artifact-share-v1.zip](phonon-mesh-artifact-share-v1.zip) | 1,170,368 | `6c1eb602d9019b6b7c7a5ce9ff1b5f74` |
| [phonon-mesh-artifact-share.pdf](phonon-mesh-artifact-share.pdf) | 59,633 | `0f0a195336173a43d7346a949f860aa1` |

## How to cite

```bibtex
@misc{pullagurla_phonon_mesh_artifact_share,
  author       = {Pullagurla, Aditya Reddy},
  title        = {How many fine-mesh phonon instabilities survive a larger supercell? A re-test of 240 cases from Crystoria and GNoME with two machine-learned potentials},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24617291},
  url          = {https://doi.org/10.5281/zenodo.24617291}
}
```
