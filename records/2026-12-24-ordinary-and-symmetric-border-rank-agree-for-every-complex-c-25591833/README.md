# Ordinary and symmetric border rank agree for every complex cubic form in at most six variables (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25591833.svg)](https://doi.org/10.5281/zenodo.25591833)

- **Read:** [border-comon-cubics-six-variables.pdf](border-comon-cubics-six-variables.pdf) · [web page](https://decomposition.ai/papers/border-comon-cubics-six-variables/) · [Zenodo record](https://zenodo.org/records/25591833)
- **Cite:** [doi:10.5281/zenodo.25591833](https://doi.org/10.5281/zenodo.25591833) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Tensor Rank and Algebraic Complexity · Tensor Rank
- **Keywords:** border rank, symmetric border rank, Waring rank, Comon's question, secant varieties, cubic forms, cubic fourfolds, smoothable algebras, computer-assisted proof, exact rational arithmetic

## Abstract

We prove that the ordinary border rank and the symmetric border rank agree for every complex cubic form in at most six essential variables, at every rank (Theorem A), and for every complex cubic form of ordinary border rank at most eight, in any number of variables (Theorem B). Here the ordinary border rank is the least number of products of three linear forms whose sums approximate the cubic, viewed as a symmetric tensor, and the symmetric border rank is the least number of cubes of linear forms with the same property. As a consequence, a cubic form in six variables has ordinary border rank at most $9$ exactly when it lies in the common zero set of two invariants of degrees $10$ and $28$ (Corollary C, closed points only). The case of ordinary border rank $9$ uses results of the author's companion preprint on the ninth secant variety of cubic fourfolds (doi:10.5281/zenodo.25570298), which has not been peer reviewed; Theorem B, and Theorem A at ordinary border rank at most $8$, do not. The proofs are written out; several steps use exact computer calculations (computer-assisted). Preprint, not peer reviewed.

**Background.** Whether the two border ranks of a symmetric tensor always agree (the border analogue of Comon's question) is open in the peer-reviewed literature; an unrefereed preprint of the author (doi:10.5281/zenodo.25287230) proposes a counterexample in $90$ variables. For cubics, Seigal (J. Symbolic Comput. 2020) proved equality in at most four variables and for symmetric border rank at most five; Mańdziuk and Ventura (Selecta Math. 2026) proved it for concise cubics of minimal border rank in at most five variables and for symmetric border rank at most six. As they note, equality at minimal border rank was already known for cubics with a nonsingular polar, in any number of variables (Landsberg, Geometry and Complexity Theory, 2017, Proposition 5.6.1.6); so for minimal border rank the new case here is the cubics with identically vanishing Hessian in six, seven and eight variables (six and seven also in Koide's preprint). Preprints of Li (arXiv:2610.24982, at most five variables) and Koide (doi:10.5281/zenodo.24102154, minimal border rank in at most seven variables) announce further cases; they are cited and not used. Earlier preprints of the author treat ordinary border rank one above the number of variables, for at most seven variables (doi:10.5281/zenodo.24864382), symmetric tensors of order $d$ and ordinary border rank at most $d+2$ (doi:10.5281/zenodo.25544780), and six-variable cubics in the smooth locus of the Iliev–Ranestad divisor (doi:10.5281/zenodo.25570298). We found no earlier statement of Theorem A or Theorem B (arXiv, OpenAlex, zbMATH Open, a theorem-statement search engine, Zenodo, GitHub, and the works citing Seigal, Mańdziuk–Ventura, Friedland, Shitov and Li; searched 5 December 2026 and 24 December 2026; the dated log is in the archive); this is not a claim of priority.

**Method.** Theorem B reduces to minimal border rank (results of Jelisiejew, Landsberg and Pal and of Mańdziuk and Ventura, and a classification of eight-variable cubics whose Hessian has generic corank at least two), the first rank above it (Strassen's normal form of an approximating decomposition), five variables (Ottaviani's equation of the seventh secant variety) and six variables at ordinary border rank $8$. For six variables at ordinary border rank $9$, removing two terms of a nine-term approximation leaves a four-dimensional space of polars whose restricted tensor has border rank at most $7$. If it contains a nonsingular polar, commuting extensions of the normalized polars and smoothings of finite algebras of length at most $7$ (Cartwright–Erman–Velasco–Viray) give nine cubes; if all its polars are singular, the geometry of their kernels gives a polar of rank at most $2$, nine cubes, or a cubic that is not stable. Nonstable cubics are treated with Laza's normal forms, exterior flattenings and the equations of the ninth secant variety from the companion preprint. Figure 1 of the paper shows which pairs (number of variables, ordinary border rank) are covered and by which step, Table 1 compares the results with earlier ones, and Table 2 maps the proofs.

**Verification.** The archive contains ten exact Python scripts (standard library only, rational arithmetic or arithmetic modulo primes) for the identities, ranks and determinants on explicit inputs that the proofs use; each success line is printed only after its assertions pass. A further program, `verify/stress.py`, recomputes several values by separately written code (secant dimensions by Terracini's lemma, Laza's weight-zero families, quadrics through the Grassmannian and the Veronese surface, and the projected exterior flattening implemented from its definition), checks boundary cases, and runs 13 mutation tests, each rejected; every script refuses `python3 -O`. Run on an Apple M5 Max (macOS, Python 3.9.6, standard library only, one process; times vary with machine load), each script takes at most a few seconds and the stress program 4 to 10 s. The scripts do not check the general arguments, and they do not check results quoted from the literature.

**Scope and limits.** The results concern border ranks (not ranks) of complex cubic forms and closed points of secant varieties. Cubics in seven or more variables of ordinary border rank at least $9$, the real field and forms of higher degree are not treated. Laza's Table 1 and the computer-assisted inputs of Chiantini, Hauenstein, Ikenmeyer, Landsberg and Ottaviani and of Jelisiejew, used through the companion preprint, are taken as published. The proofs were read by AI referees and have not been peer reviewed. The code is released by the author under the MIT licence; the text under CC BY 4.0.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [border-comon-cubics-six-variables.zip](border-comon-cubics-six-variables.zip) | 867,625 | `ab2b0dc692d3211d80be12dc4ecab585` |
| [border-comon-cubics-six-variables.pdf](border-comon-cubics-six-variables.pdf) | 710,915 | `f4ca1c0ec562fc2b70acc1289203b7b7` |

## How to cite

```bibtex
@misc{pullagurla_border_comon_cubics_six_variables,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Ordinary and symmetric border rank agree for every complex cubic form in at most six variables (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25591833},
  url          = {https://doi.org/10.5281/zenodo.25591833}
}
```
