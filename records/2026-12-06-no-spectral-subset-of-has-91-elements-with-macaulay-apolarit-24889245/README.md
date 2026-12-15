# No spectral subset of 𝔽₁₃³ has 91 elements, with Macaulay–apolarity compression for 𝔽ₚ³ and structural restrictions at sizes 39 and 78

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24889245.svg)](https://doi.org/10.5281/zenodo.24889245)

- **Read:** [alg2-f13-fuglede-apolarity.pdf](alg2-f13-fuglede-apolarity.pdf) · [web page](https://decomposition.ai/papers/f13-fuglede-apolarity/) · [Zenodo record](https://zenodo.org/records/24889245)
- **Cite:** [doi:10.5281/zenodo.24889245](https://doi.org/10.5281/zenodo.24889245) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Harmonic Analysis & Fuglede
- **Keywords:** Fuglede's conjecture, spectral sets, finite fields, Macaulay's theorem, apolarity, computer-assisted proof

## Abstract

**Result.** No subset of $\mathbb{F}_{13}^3$ with $91$ elements is spectral (Theorem 1, computer-assisted). In the same space, every spectral pair $(E,A)$ with $|E|=|A|=39$ satisfies four structural restrictions (neither set lies in three parallel planes; every projective line meets the uniform-normal sets in at most $8$ points; a unique centrally symmetric planar base $B_{39}$ when some line meets in $8$ points; all mixed moments through degree $5$ vanish), and every spectral pair with $|E|=|A|=78$ has all mixed moments through degree $7$ equal to zero (Theorems 3 and 4). For every prime $p\ge 5$, a characteristic-$p$ apolarity argument combined with Macaulay's growth bound gives, for sets in $\mathbb{F}_p^3$ whose mixed moments vanish through degree $p-3$ and which have $p(p+1)/2$ elements, $\operatorname{rank}\,\mathrm{Cat}_{(p-3)/2}(F_{p-2}) \le (3p-11)/2$ when $p\ge 13$ (Theorem 2). Preprint, not peer reviewed. Cardinalities $39$, $52$, $65$ and $78$ in $\mathbb{F}_{13}^3$ are not excluded.

**Background.** Fuglede's conjecture in $\mathbb{F}_p^3$ is known for $p\le 11$ (Aten et al., arXiv:1509.01090v1; Fallon, Mayeli and Villano, arXiv:1902.02936v2; Ferguson and Iosevich, arXiv:2610.30712v1), so $\mathbb{F}_{13}^3$ is the smallest open odd-prime case. Malikiosis (arXiv:2212.13592v1, Theorem 1.4) excludes the cardinalities $130$, $143$, $156$ there. The author's Zenodo preprint doi:10.5281/zenodo.24829811 excludes $104$, $117$, $130$, $143$, $156$ and, computer-assisted with one subcase resting on a single C program, $26$; its conditional Theorems 8 and 9 are used and strengthened here. The prior-work search (arXiv, Crossref, Semantic Scholar citers, Zenodo, web; 2026-12-06) found no earlier proof of Theorem 1, Theorem 2(1)-(3), Theorem 3(1),(3),(4) or Theorem 4; this is not a claim of priority.

**Method.** Weighted projective incidence, a fourth-moment identity and an exact expander-mixing inequality on $\mathrm{PG}(2,13)$ (building on Fallon-Mayeli-Villano and Ferguson-Iosevich), planar direction bounds in $\mathbb{F}_{13}^2$ by exhaustive search, a barycentric-grid check, a cyclotomic obstruction for three parallel layers (Ferguson-Iosevich), and, for Theorem 2, Macaulay's Hilbert-function theorem (doi:10.1112/plms/s2-26.1.531) applied to catalecticants of the first non-vanishing moment form.

**Verification.** Unzip, then run `bash run_all.sh` (needs Python 3, a C++17 compiler and Lean 4 via elan, toolchain v4.36.0). It runs a zero-float audit, regenerates the certificates, runs a Python standard-library verifier (14 mutation tests) and an independent C++17 verifier compiled with `-O3 -Wall -Wextra -Werror` (10 mutation tests), then builds the Lean file and prints the axioms of ten integer and polynomial inequalities (only `Classical.choice`, `Quot.sound`, `propext`). Runtimes and hardware are given in SELF_CHECK.md inside the archive.

**Scope and limits.** The Lean file formalises only the ten inequalities; the finite-field searches, Fourier orthogonality and Macaulay's theorem are checked by the two verifiers or proved in prose. Macaulay (1927) and Fuglede (1974) were not re-read in the original printings. The proofs were written with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [alg2-f13-fuglede-apolarity.pdf](alg2-f13-fuglede-apolarity.pdf) | 178,434 | `fbf1e92a48613107505e1ba37dbbbb32` |
| [alg2-f13-fuglede-apolarity-v1.zip](alg2-f13-fuglede-apolarity-v1.zip) | 253,716 | `d68185e4685cbe0e990eb96d45dd2a70` |

## How to cite

```bibtex
@misc{pullagurla_f13_fuglede_apolarity,
  author       = {Pullagurla, Aditya Reddy},
  title        = {No spectral subset of 𝔽₁₃³ has 91 elements, with Macaulay–apolarity compression for 𝔽ₚ³ and structural restrictions at sizes 39 and 78},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24889245},
  url          = {https://doi.org/10.5281/zenodo.24889245}
}
```
