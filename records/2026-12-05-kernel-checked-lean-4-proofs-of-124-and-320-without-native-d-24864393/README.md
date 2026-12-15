# Kernel-checked Lean 4 proofs of χ(ℝ⁵) ≤ 124 and χ(ℝ⁶) ≤ 320 without native_decide (Lean 4 verified)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864393.svg)](https://doi.org/10.5281/zenodo.24864393)

- **Read:** [chi-r5-r6-kernel-lean.pdf](chi-r5-r6-kernel-lean.pdf) · [web page](https://decomposition.ai/papers/chi-r5-r6-kernel-lean/) · [Zenodo record](https://zenodo.org/records/24864393)
- **Cite:** [doi:10.5281/zenodo.24864393](https://doi.org/10.5281/zenodo.24864393) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number of Euclidean space, unit-distance graph, lattice colouring, Lean 4, Mathlib, formal verification, decide +kernel

## Abstract

Lean 4 proofs, with Mathlib, that the unit-distance graphs of $\mathbb{R}^5$ and $\mathbb{R}^6$ have chromatic number at most $124$ and $320$, in which every finite check of the certificate is evaluated by the Lean kernel (`decide +kernel`) and `native_decide` is not used. This is a formalization record: the bounds, the colourings and the certificates were published earlier in doi:10.5281/zenodo.24521413 ($\mathbb{R}^5$) and doi:10.5281/zenodo.24521608 ($\mathbb{R}^6$), and no new bound is claimed. Lean 4 verified; preprint, not peer reviewed. 

**Background.** The two earlier records describe the lattice colourings and give exact Python verifiers; they improved $\chi(\mathbb{R}^5)\le 132$ (Ivanov and Glushkova, arXiv:2609.20436) and $\chi(\mathbb{R}^6)\le 343$ (Arman, Bondarenko, Prymak and Radchenko, Electron. J. Combin. 31 (2024) P2.35, doi:10.37236/11794). That improvement is the work of the earlier records, not of this one. The same bounds are part of a journal manuscript by the author that is under review; it describes a Lean formalization in which the certificate check runs under `native_decide`, which trusts the Lean compiler. This record removes that dependency. A search of arXiv, Zenodo, GitHub and the web on 5 December 2026 (OpenAlex citing-works listing rate-limited that day) found no other formal proof of an upper bound on $\chi(\mathbb{R}^5)$ or $\chi(\mathbb{R}^6)$; the formal work we found concerns the plane. This is not a claim of priority. 

**Method.** A soundness theorem proved with Mathlib states that if four Boolean checks (header, Voronoi vertices, halfspaces, sublattice enumeration) return true on a certificate, then the corresponding colouring of $\mathbb{R}^n$ has no two points at distance $1$ with the same colour. The checks use only integer and list operations. For each dimension they are proved true by `decide +kernel`; for $\mathbb{R}^6$ they are split into smaller pieces that stay within Lean's default limits and are recombined by proved lemmas. 

**Verification.** Lean v4.34.1, Mathlib d13f23b7. Command: `lake build ChiLean.Kernel5 ChiLean.Kernel6 ChiLean.KernelTamper5`, then `lake env lean --run AuditAxioms.lean`, which exits with an error unless every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. Build time from a fresh unzip with Mathlib prebuilt: 952 s on an 18-core Apple M5 Max under heavy concurrent load. `tools/regen_check.py` regenerates the Lean data files from the published certificates and asserts byte equality. Tamper theorems show the checks reject five modified $\mathbb{R}^5$ certificates, and one-integer mutations of the data (a lattice entry; a colouring row) make the build fail. 

**Scope and limits.** The Lean statements say that there is a map from $\mathbb{R}^n$ to a set of $k$ colours with no monochromatic pair at distance exactly $1$, and that Mathlib's chromatic number of the unit-distance graph is at most $k$; whether this matches the informal statement is a matter of reading the definitions. The Lean kernel (including its GMP-accelerated natural-number arithmetic) and Mathlib are trusted. $\mathbb{R}^7$ and the interval and everywhere-dense corollaries of the earlier records are not covered. Code and data MIT, note CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chi-r5-r6-kernel-lean.pdf](chi-r5-r6-kernel-lean.pdf) | 73,124 | `27683e3d99268a59cf59efb0f3eb5d7e` |
| [chi-r5-r6-kernel-lean.zip](chi-r5-r6-kernel-lean.zip) | 893,478 | `f94c84868d9be462e7de648aad91e6d7` |

## How to cite

```bibtex
@misc{pullagurla_chi_r5_r6_kernel_lean,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Kernel-checked Lean 4 proofs of χ(ℝ⁵) ≤ 124 and χ(ℝ⁶) ≤ 320 without native_decide (Lean 4 verified)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24864393},
  url          = {https://doi.org/10.5281/zenodo.24864393}
}
```
