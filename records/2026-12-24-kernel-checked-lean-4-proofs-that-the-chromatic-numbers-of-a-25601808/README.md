# Kernel-checked Lean 4 proofs that the chromatic numbers of ℝ⁵, ℝ⁶ and ℝ⁷ are at most 124, 320 and 832

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25601808.svg)](https://doi.org/10.5281/zenodo.25601808)

- **Read:** [chi-kernel-lean.pdf](chi-kernel-lean.pdf) · [web page](https://decomposition.ai/papers/chi-r5-r6-kernel-lean/) · [Zenodo record](https://zenodo.org/records/25601808)
- **Cite:** [doi:10.5281/zenodo.25601808](https://doi.org/10.5281/zenodo.25601808) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Chromatic Number
- **Keywords:** chromatic number of Euclidean space, unit-distance graph, lattice colouring, Lean 4, Mathlib, formal verification, decide +kernel

## Abstract

Lean 4 proofs, with Mathlib, that the unit-distance graphs of $\mathbb{R}^5$, $\mathbb{R}^6$ and $\mathbb{R}^7$ have chromatic number at most $124$, $320$ and $832$, in which every finite check of the certificate is evaluated by the Lean kernel (`decide +kernel`) and `native_decide` is not used. This is a formalization record: the bounds, the colourings and the certificates were published earlier in doi:10.5281/zenodo.24521413 ($\mathbb{R}^5$), doi:10.5281/zenodo.24521608 ($\mathbb{R}^6$) and doi:10.5281/zenodo.24523816 ($\mathbb{R}^7$), and no new bound is claimed. Lean 4 verified; preprint, not peer reviewed.

**Background.** The three earlier records describe the lattice colourings and give exact Python verifiers; they improved $\chi(\mathbb{R}^5)\le 132$ and $\chi(\mathbb{R}^7)\le 1029$ (Ivanov and Glushkova, arXiv:2609.20436) and $\chi(\mathbb{R}^6)\le 343$ (Arman, Bondarenko, Prymak and Radchenko, Electron. J. Combin. 31 (2024) P2.35, doi:10.37236/11794). That improvement is the work of the earlier records, not of this one. The same bounds are part of a journal manuscript by the author that is under review; it describes a Lean formalization in which the certificate check runs under `native_decide`, which trusts the Lean compiler. This record removes that dependency. A search on 24 December 2026 of arXiv, OpenAlex, zbMATH Open, TheoremSearch, Zenodo and GitHub (including the pull requests and issues of google-deepmind/formal-conjectures for Erdős Problem 704) found formal proofs of other bounds: the repository daniel-munro/leaps-in-bounds has Lean proofs of $\chi(\mathbb{R}^5)\le 132$ and $\chi(\mathbb{R}^6)\le 343$ (added 10 December 2026, after version 1 of this record) and of bounds in dimensions $2, 3, 4, 8, 10, 11, 12$; an open formal-conjectures pull request (#8620) proves the cube-colouring bound $(2+\sqrt n)^n$ for every $n$; ZIB-IOL/lemmata has Lean files on colourings of $\mathbb{R}^3$. We found no earlier formal proof of the bounds $124$, $320$ or $832$, and no formal upper bound for $\mathbb{R}^7$ other than the general cube-colouring bound. Two arXiv queries and one author listing were refused for rate limiting that day. This is not a claim of priority.

**Method.** A soundness theorem proved with Mathlib states that if four Boolean checks (header, Voronoi vertices, halfspaces, sublattice enumeration) return true on a certificate, then the corresponding colouring of $\mathbb{R}^n$ has no two points at distance $1$ with the same colour. The checks use only integer and list operations. For each dimension they are proved true by `decide +kernel`; for $\mathbb{R}^6$ and $\mathbb{R}^7$ they are split into smaller pieces that stay within Lean's default limits and are recombined by proved lemmas ($\mathbb{R}^7$: 138 check modules, among them 64 vertex shards, 48 halfspace files and 24 sublattice files). A bridge file copies the definition `Erdos704.unitDistanceGraph` of the formal-conjectures repository verbatim and proves that it is $124$-, $320$- and $832$-colourable in dimensions $5$, $6$ and $7$; these three statements are ours, as the repository has no statement for a fixed dimension; the copy is compiled with Lean 4.34.1 and Mathlib d13f23b7, while the repository (commit 5f2098d5) uses Lean 4.36.0 and Mathlib fc4f59e5.

**Verification.** Lean v4.34.1, Mathlib d13f23b7. Command: `lake build ChiLean.Kernel5 ChiLean.Kernel6 ChiLean.Kernel7 ChiLean.UpstreamBridge ChiLean.KernelTamper5`, then `lake env lean --run AuditAxioms.lean`, which exits with an error unless every main theorem depends only on `propext`, `Classical.choice`, `Quot.sound`. The build was run in place with Mathlib prebuilt, on an 18-core Apple M5 Max, in two runs (19 and 24 December 2026; the second built the remaining 82 of 241 project modules in 820 s, exit code 0), after which `lake build --no-build` reported every target up to date, and the axiom audit exited with code 0. After this version was finalised, the project was rebuilt from a fresh unzip of the archive deposited with this record (Lean 4.34.1, Mathlib d13f23b7 prebuilt): all 241 project modules built ("Build completed successfully (9164 jobs)", 3386 s wall on 4 threads) and the axiom audit printed AUDIT OK with only `propext`, `Classical.choice` and `Quot.sound`. The paper's Section 4, written before that run, still says no such build had been done. `tools/regen_check.py` regenerates the Lean data files from the published certificates and asserts byte equality. `verify/check_data.py` checks outside Lean, in exact arithmetic, the published checksums, the index of the colouring sublattice, the colouring map and the vertex norms of the three certificates; `verify/stress.py` recomputes these by a second method and rejects five mutations of the $\mathbb{R}^7$ certificate. Tamper theorems show the checks reject five modified $\mathbb{R}^5$ certificates, and one-integer mutations of the $\mathbb{R}^5$ data make the build fail; no Lean mutation test was run on the $\mathbb{R}^7$ data.

**Scope and limits.** The Lean statements say that there is a map from $\mathbb{R}^n$ to a set of $k$ colours with no monochromatic pair at distance exactly $1$, and that Mathlib's chromatic number of the unit-distance graph is at most $k$; whether this matches the informal statement is a matter of reading the definitions. The Lean kernel (including its GMP-accelerated natural-number arithmetic) and Mathlib are trusted. The interval and everywhere-dense corollaries of the earlier records are not covered. The copied definition is from google-deepmind/formal-conjectures (Apache 2.0). Code and data MIT, note CC BY 4.0. Text and code were produced with substantial help from AI systems; the author directed the work.

**Version 2** (24 December 2026) adds $\mathbb{R}^7$ (theorems `chi_R7_le_832_kernel` and `chromaticNumber_R7_le_832_kernel`, their check modules and the certificate), the bridge file, the data checks in `verify/`, Figure 1 and Table 1. The $\mathbb{R}^5$ and $\mathbb{R}^6$ Lean files are those of version 1 (doi:10.5281/zenodo.24864393).

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [chi-kernel-lean.zip](chi-kernel-lean.zip) | 11,073,448 | `eb8c2ac8ade83cb0a74940a8a9e30965` |
| [chi-kernel-lean.pdf](chi-kernel-lean.pdf) | 111,348 | `ce4c4a7c9ee94b877a9ff6df514462ca` |

## How to cite

```bibtex
@misc{pullagurla_chi_r5_r6_kernel_lean,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Kernel-checked Lean 4 proofs that the chromatic numbers of ℝ⁵, ℝ⁶ and ℝ⁷ are at most 124, 320 and 832},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25601808},
  url          = {https://doi.org/10.5281/zenodo.25601808}
}
```
