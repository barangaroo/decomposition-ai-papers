# The Weak Lefschetz Property in Characteristic Zero for Codimension-Three Artinian Gorenstein Algebras of Socle Degree at Most Eight and Arbitrary-Sperner Slope-Two Peaks

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24908681.svg)](https://doi.org/10.5281/zenodo.24908681)

- **Read:** [wlp-codim3-gorenstein-socle8.pdf](wlp-codim3-gorenstein-socle8.pdf) · [web page](https://decomposition.ai/papers/wlp-codim3-gorenstein-socle8/) · [Zenodo record](https://zenodo.org/records/24908681)
- **Cite:** [doi:10.5281/zenodo.24908681](https://doi.org/10.5281/zenodo.24908681) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Algebra and Representation Theory · Algebra & Geometry
- **Keywords:** Weak Lefschetz Property, Artinian Gorenstein algebras, codimension three, Hilbert functions, syzygy bundles, Pfaffians, Sperner number

## Abstract

Let $K$ be a field of characteristic zero. This preprint proves that every standard graded Artinian Gorenstein algebra $A=K[x,y,z]/I$ of codimension three and socle degree $d\le 8$ has the Weak Lefschetz Property (WLP). Boij, Migliore, Miró-Roig, Nagel and Zanello (J. Algebra 403 (2014), Cor. 3.12) proved this for $d\le 6$. By their Cor. 2.6(1), the first half of every codimension-three Artinian level Hilbert function of socle degree $d\le 8$ is then differentiable. Preprint, not peer reviewed.

- **Theorem 1.** WLP for all codimension-three Artinian Gorenstein algebras with $d\le 8$ in characteristic $0$. By the BMMNZ reduction (Lemma 2.4, Cor. 2.5) it suffices to treat the compressed Hilbert function $H=(1,3,6,10,10,6,3,1)$; the non-compressed Sperner-9 case $(1,3,6,9,9,6,3,1)$ is also proved directly.
- **Theorems 2 and 3.** Of the three Betti strata for $H=(1,3,6,10,10,6,3,1)$, the maximal one is due to Ragusa and Zappalà (2013, Thm. 2.5). Theorem 2 handles the $7\times 7$ Buchsbaum–Eisenbud stratum by symplectic reduction of the syzygy bundle to a rank-$2$ bundle and local cyclicity of a Fitting cokernel. Theorem 3 handles the $5\times 5$ quadratic Pfaffian stratum: the rank-$4$ symplectic syzygy bundle is $\mu$-semistable with generic splitting $(1,0,0,-1)$, and each possible moving-kernel degree $a\in\{1,\dots,5\}$ is excluded (Clebsch–Gordan skew morphisms, a discriminant-quartic classification at $a=4$, and Kronecker form, Wronskian identities and residue obstructions at $a=5$).
- **Theorem 4.** For odd $d=2m+1\ge 7$, WLP holds whenever $\Delta H(m-1)=\Delta H(m)=2$, with no bound on the Sperner number $s(A)$. The statement fails in positive characteristic: $K[x,y,z]/(x^2,y^p,z^p)$ over $\mathbb{F}_p$.
- **Proposition 5 and Theorem 6.** WLP holds whenever $s(A)\le\lfloor(3d-4)/2\rfloor$, one more than the bound $\lfloor(3d-6)/2\rfloor$ implied by Migliore and Zanello (Illinois J. Math. 52 (2008), Thm. 3.6) for $d\ge 8$; in particular $s(A)\le d+3$ suffices for every $d\ne 9$. An explicit cubic example marks where the curve-splitting method stops at slope $2$.

**Background.** The WLP question for codimension-three Artinian Gorenstein algebras in characteristic zero is stated in Harima, Migliore, Nagel and Watanabe (2003). Other partial results: Migliore and Zanello (2008), Ragusa and Zappalà (2013), Boij, Migliore, Miró-Roig and Nagel (small Sperner number, $s(A)\le d+1$), Miró-Roig (2025) and Javadekar (arXiv:2608.27232, three consecutive peaks). Four Zenodo preprints by Ueoka, Nagi, Akari and Sui (August 2026) study the quadratic Pfaffian branch and do not claim WLP for $d=7$. A search of arXiv, Crossref, Zenodo and the web on 7 December 2026 found no earlier proof of Theorems 1–6. This is not a claim of priority.

**Verification.** The arguments are on paper. Four scripts in exact arithmetic (no floating point) check every rank, minor, Pfaffian, Gröbner-basis degree, polynomial cofactor and finite-field example used in the case analyses, each with mutation tests: `verify_unified_a2.py` and `verify_a4_a5_complete.py` (SymPy over $\mathbb{Q}$), `verify_cleanroom_stdlib.py` (Python standard library only, over $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{3})$) and `verify_sperner_theorems.py` (standard library, over $\mathbb{F}_{101},\mathbb{F}_3,\mathbb{F}_5$). Unzip and run `python3 verify/<script>.py`; all four exit $0$ in under $10$ s in total on an Apple Silicon Mac.

**Scope and limits.** The geometric and commutative-algebra steps (semistability, Grauert–Mülich splitting, purity, Hilbert–Burch exactness, the BMMNZ reduction) are not machine-checked. The general case $d\ge 9$ stays open; the first open Sperner-12 case is $(d,s)=(9,12)$. The proofs were written with substantial help from AI systems and reviewed by AI referees; no human specialist has read them.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [wlp-codim3-gorenstein-socle8.pdf](wlp-codim3-gorenstein-socle8.pdf) | 274,178 | `63adff6891be2c66051a9e5d0efb6cbc` |
| [wlp-codim3-gorenstein-socle8-v1.zip](wlp-codim3-gorenstein-socle8-v1.zip) | 353,980 | `1a2297a566272907313b84cffca3869b` |

## How to cite

```bibtex
@misc{pullagurla_wlp_codim3_gorenstein_socle8,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The Weak Lefschetz Property in Characteristic Zero for Codimension-Three Artinian Gorenstein Algebras of Socle Degree at Most Eight and Arbitrary-Sperner Slope-Two Peaks},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24908681},
  url          = {https://doi.org/10.5281/zenodo.24908681}
}
```
