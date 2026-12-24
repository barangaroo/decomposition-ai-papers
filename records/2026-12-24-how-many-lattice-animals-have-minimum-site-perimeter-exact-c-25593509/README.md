# How many lattice animals have minimum site perimeter? Exact counts, symmetries and subexponential growth on hexagonal and square grids

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25593509.svg)](https://doi.org/10.5281/zenodo.25593509)

- **Read:** [min-perimeter-animal-counts.pdf](min-perimeter-animal-counts.pdf) · [web page](https://decomposition.ai/papers/min-perimeter-animal-counts/) · [Zenodo record](https://zenodo.org/records/25593509)
- **Cite:** [doi:10.5281/zenodo.25593509](https://doi.org/10.5281/zenodo.25593509) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Symbolic Combinatorics
- **Keywords:** lattice animals, polyominoes, polyhexes, site perimeter, minimum perimeter, inflation chains, integer partitions, asymptotic enumeration, isoperimetric problem, symmetry classes, self-conjugate partitions, Wulff shape fluctuations

## Abstract

A lattice animal is a connected set of cells of a planar tiling, counted up to translation; its site perimeter is the number of empty cells adjacent to it. We give exact formulas, valid for every size $n$, for the number of $n$-cell animals of minimum site perimeter on the hexagonal grid (polyhexes) and the square grid (polyominoes). Every hexagonal minimizer is a lattice hexagon with six independent Young-diagram cuts at its corners, so the count is a sum over a coset of a three-dimensional lattice of coefficients of $\prod_j(1-q^j)^{-6}$; these minimizers are also exactly the polyhexes of minimum edge perimeter. On the square grid the minimizers were characterised by Gupta, Levcovitz, Margolis and Stark (doi:10.37236/10055); we show that their corners are four independent checkerboard ideals and count them by two eta quotients, one of which is Andrews' $\varphi_2$. From the formulas we derive the asymptotics of the counts. Barequet and Ben-Shachar proved that, beyond finitely many sizes, inflation maps minimizers of one size bijectively onto those of a larger size (doi:10.37236/10770) and asked whether the counts at the roots of these chains have a growth constant (EuroCG 2020, Section 4.3). They do, and it equals 1: the root counts are asymptotic to $(3\sqrt2/4)p^{-3/2}e^{\pi\sqrt{2p/3}}$ (hexagonal) and $(4\sqrt2/9)p^{-3/2}e^{(2\sqrt2\pi/3)\sqrt p}$ (square), where $p$ indexes the perimeter. We also give the Gaussian limit law of the bounding polygon of a uniformly random minimizer. **Version 2** adds three results. (i) For every group of lattice symmetries, the number of minimizers it fixes is a sum over invariant envelopes of coefficients of products of corner series; a corner whose cut must be transposed is counted by self-conjugate partitions (hexagonal grid) or by $\prod_{j\ \mathrm{odd}}(1+q^j+q^{2j})$ and $\prod_{j\ \mathrm{even}}(1+q^j+q^{2j})$ (the two corner types of the square grid). This gives the counts up to rotation and reflection. (ii) The total count $G$ and the number $J$ of minimizers with a nontrivial symmetry have expansions with exponentially small relative error, $G=C_GX^{-3/2}e^{2R}(1-\tfrac{3}{2R}+\tfrac{3}{4R^2}+O(e^{-cR}))$ and $J=D_JX^{-1}e^{R}(1-\tfrac1R+O(e^{-cR}))$ with $R=\sqrt{\mathcal{A}X}$; so a uniformly random minimizer is symmetric with probability asymptotic to $(D_J/C_G)\sqrt{H}e^{-\sqrt{\mathcal{A}H}}$, where $D_J$ takes three values on each grid according to the parities of $n$ and $p$. (iii) The largest regular hexagon inside a uniformly random polyhex minimizer has radius $(p-3)/6-(\log 2/\pi)\sqrt{H}+O(H^{1/4})$ in probability, with an explicit limit law for the $H^{1/4}$ term; Davoli, Piovano and Stefanelli (doi:10.1007/s00332-016-9346-1) determined the worst case. The proofs are on paper and have been read by AI referees. Preprint, not peer reviewed.

**Prior work.** Kurz counted the minimum-edge-perimeter polyominoes (arXiv:math/0506428) and, in arXiv:2612.18485, the polyhexes of minimum convex-hull area, which are the uncut minimum-perimeter lattice hexagons when such a hexagon exists. Barequet and Ben-Shachar gave counting algorithms (doi:10.1007/s00453-022-01008-9). A public machine-written repository (https://github.com/jhparkerb/polyplets, commit 92c508e) reported, as unproved measurements, the hexagonal corner factor $P(x)$, the two square corner series ($\varphi_2$ and OEIS A201077) and their independence, and stated without proof the hexagonal count as a sum of $P(x)^6$ coefficients over hulls found by computer search (checked for site perimeter up to 30). The proofs, the explicit description of the hulls, the square formula for every size, the site/edge equivalence and the asymptotics are new here. We found no earlier proved formula for every size, asymptotic formula or answer to the growth question (arXiv, OpenAlex, Semantic Scholar, Zenodo, GitHub, OEIS and the web, searched 2026-12-15). This is not a claim of priority. For version 2: symmetry classes are counted through fixed points and Möbius inversion, as Leroux, Rassart and Robitaille did for convex polyominoes (doi:10.1006/aama.1998.0601); since hexagonal minimizers are convex polyhexes, their symmetric counts are in principle coefficients of the generating functions of Gouyou-Beauchamps and Leroux (arXiv:math/0403168). The square-grid counts G_4(n) and the square-grid counts up to rotation and reflection appear for n ≤ 19, as the first nonzero entry of each row, in OEIS A338210 and A338211 (perimeter polynomials of fixed and free polyominoes, computed by enumeration); the hexagonal rows, the counts up to rotation, the counts J and the values for n ≥ 20 are not in the OEIS. Kurz (arXiv:math/0506428) counted minimum-edge-perimeter polyominoes up to symmetry with diagonally symmetric corner series. We found no earlier formula for these counts, no estimate of the probability of a symmetry and no law of the largest hexagon in a random minimizer (arXiv, OpenAlex, Semantic Scholar, Crossref, TheoremSearch, zbMATH Open, Zenodo, GitHub, OEIS and the web, searched 2026-12-24). This is not a claim of priority.

**Verification.** In `verify/`, five scripts (Python standard library and C) compare the formulas with an exhaustive census of all 239,119,557 polyhexes with at most 14 cells and all 141,787,644 polyominoes with at most 16 cells, with a brute-force count that does not use the corner structure up to 72 hexagonal cells (and at the single size 103) and 57 square cells, and with a second enumeration; they reject 9 deliberate corruptions. These checks reach cut sizes of at most 5 (hexagonal) and 5 (square); they do not check the proofs. Three further scripts (version 2) apply every lattice symmetry directly to all 122 polyhex minimizers with at most 14 cells and all 279 polyomino minimizers with at most 16 cells and recover the stabilizer counts of (i), do the same for all hexagonal minimizers with 22, 45 and 49 cells listed directly from lattice hexagons, check the six corner series against explicit ideals up to 18 cells, compare the constants of (ii) with exact counts at 24 sizes up to $n=9,720,002$ (relative errors at the largest sizes between $10^{-10.4}$ and $10^{-28.1}$ for $J$; a numerical test, not a proof), and reject 18 corruptions. Result (iii) has no finite check.

**Scope and limits.** The counts of the first version are up to translation; version 2 adds the counts up to rotation and reflection. Result (iii) is proved on paper only and concerns the uniform distribution on translation classes; the square-grid analogue is not treated. The full text of the Algorithmica paper of Barequet and Ben-Shachar was not available to us.

**Version 2** (2026-12-24) adds Section 5 (symmetries: Lemma 16, Theorems 17 and 18, Table 3), Section 6 (the largest regular hexagon: Theorem 19 with Lemmas 20 and 21), the remark that Theorem 18 proves the two-term expansion observed numerically in version 1, the scripts `minimizers.c`, `symmetry.py`, `symmetry_census.py`, `symmetry_asymptotics.py` and `symmetry_stress.py`, new rows in Table 1 and a search log dated 2026-12-24. The statements and proofs of version 1 are unchanged; statement numbers after Remark 15 have moved.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [min-perimeter-animal-counts.pdf](min-perimeter-animal-counts.pdf) | 349,558 | `3073116bd04fae7dcc4c201358b5be3e` |
| [min-perimeter-animal-counts.zip](min-perimeter-animal-counts.zip) | 439,133 | `1abb5677177be4f1d0380cfafba5e23f` |

## How to cite

```bibtex
@misc{pullagurla_min_perimeter_animal_counts,
  author       = {Pullagurla, Aditya Reddy},
  title        = {How many lattice animals have minimum site perimeter? Exact counts, symmetries and subexponential growth on hexagonal and square grids},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25593509},
  url          = {https://doi.org/10.5281/zenodo.25593509}
}
```
