# No spectral subset of 𝔽ₚ³ has (p − r)p elements when r ≥ 1 and 2r³ ≤ p² (p ≥ 7)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829811.svg)](https://doi.org/10.5281/zenodo.24829811)

- **Read:** [fuglede-fp3-nonspectral.pdf](fuglede-fp3-nonspectral.pdf) · [web page](https://decomposition.ai/papers/fuglede-fp3-nonspectral/) · [Zenodo record](https://zenodo.org/records/24829811)
- **Cite:** [doi:10.5281/zenodo.24829811](https://doi.org/10.5281/zenodo.24829811) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Harmonic Analysis & Fuglede
- **Keywords:** Fuglede's conjecture, spectral sets, finite fields, projective plane, Weil bound, exponential sums, caps, computer-assisted proof, SAT

## Abstract

We prove that for every prime $p \ge 7$ no subset $A \subset \mathbb{F}_p^3$ with $p^2 - 2^{-1/3}p^{5/3} \le |A| < p^2$ is spectral (equivalently, none of size $(p - r)p$ with $r \ge 1$ and $2r^3 \le p^2$), and that for every prime $p \ge 5$ no subset with $p^2 - p^{7/4} + \tfrac{7}{2}p^{3/2} \le |A| < p^2$ is spectral. These proofs are written out in full and do not depend on a computer search; the second uses Weil's bound for exponential sums. A second part treats $p = 13$, the smallest open case of Fuglede's conjecture in $\mathbb{F}_p^3$: with computer assistance, partly resting on a single implementation (see Verification), we show that no subset of $\mathbb{F}_{13}^3$ with $26$ elements is spectral. Preprint, not peer reviewed. doi:10.5281/zenodo.24829811.

**Background.** By Aten et al. (arXiv:1509.01090v1, Theorem 1.1), a spectral subset of $\mathbb{F}_p^3$ that does not tile has $kp$ elements with $2 \le k \le p - 1$. Fuglede's conjecture in $\mathbb{F}_p^3$ is proved for $p = 3$ (Aten et al.), $p = 5$ (Birklbauer, arXiv:1902.01916; Fallon, Mayeli and Villano, arXiv:1902.02936), $p = 7$ (Fallon, Mayeli and Villano) and $p = 11$ (Ferguson and Iosevich, arXiv:2610.30712), and is open for $p \ge 13$. For all primes, Malikiosis (arXiv:2212.13592v1, Theorem 1.4; doi:10.1007/s43670-023-00078-2) proved that no $A$ with $p^2 - p\sqrt{p} + \sqrt{p} < |A| < p^2$ is spectral, and in Section 6 of that paper (equation (6.1)) sketches the stronger range $r < 3(p - 1)/(\sqrt{3p - 5} + 1)$, $|A| = (p - r)p$, for sets not contained in parallel planes. Both have $r$ of order $\sqrt{p}$; ours have $r$ of order $p^{2/3}$ and $p^{3/4}$. In exact comparisons for 171 primes, our criterion excludes fewer values of $r$ than the sketched bound for $p = 5, 7$, the same values for $11 \le p \le 43$, and more for every tested prime $p \ge 47$. We found no earlier proof of either of our ranges for all primes and no earlier exclusion of size $26$ in $\mathbb{F}_{13}^3$ (arXiv, Zenodo, web, and works citing Aten et al., Malikiosis and Ferguson–Iosevich listed by Semantic Scholar, searched 4 and 5 December 2026); this is not a claim of priority.

**Method.** A fourth-moment identity on the projective plane $\mathrm{PG}(2, p)$ and the Cauchy–Schwarz inequality bound the number of non-uniform plane directions of a spectral set from above. Moment polynomials vanish on uniform and full directions; this gives linear factors and a lower bound in terms of a lower bound $d$ on the degree of a non-constant plane profile modulo $p$. The planar projection identity and the secant-pencil argument follow Ferguson and Iosevich; the upper bound $s - 2$ on the degree of projection polynomials (for $s$ special directions) is that of Kiss and Somlai (Des. Codes Cryptogr. 92 (2024)), extended to multisets by Adriaensen, Szőnyi and Weiner (arXiv:2411.19201) and combined with Weil's bound also by Ghidelli, Kiss and Somlai (arXiv:2609.21779); the lower bounds on the profile degree $d$ are ours. An elementary root-counting bound $d \ge \lceil p/(2r+1) \rceil$ gives the $p^{5/3}$ range; Weil's bound gives the $p^{7/4}$ range. For size $26$ in $\mathbb{F}_{13}^3$ we extend a lemma of Ferguson and Iosevich to all primes $p \ge 5$ (in a spectral pair of size $2p$, no member lies in two parallel planes or has $p$ points in a plane), then follow their strategy for size $22$ in $\mathbb{F}_{11}^3$: finite statements about caps and line-sum functions on $\mathbb{F}_{13}^2$ successively bound the uniform normals on each projective line and the plane occupancies, and a count of parallel secants ($325 > 7 \cdot 43$) gives the contradiction.

**Further results.** With 104 and 117 excluded by our criterion and 130, 143, 156 by Malikiosis's theorem, a spectral non-tile in $\mathbb{F}_{13}^3$ has 39, 52, 65, 78 or 91 elements. Under the vanishing-moment hypothesis of Ferguson and Iosevich (Proposition 13.1 of arXiv:2610.30712v1), a double-counting identity rules out size $p(p - 1)/2$ for $p = 7$ and every prime $p \ge 13$, and its companion for size $p(p + 1)/2$ extends their pair count for $p = 11$ (Lemma 13.5) to all primes; this is conditional and excludes no size in $\mathbb{F}_{13}^3$. A spectral set of size $39$ in $\mathbb{F}_{13}^3$ not contained in three parallel planes has at most $8$ uniform normals on every projective line (computer-assisted).

**Verification.** Run `bash reproduce.sh` (Python 3 and clang; the SAT check needs python-sat). For the first part, two separately written programs check the identities, finite-field examples of the lemmas and the comparison tables for 171 primes in exact integer and rational arithmetic; they do not check the general proofs. For $\mathbb{F}_{13}^3$, the finite statements are checked by an exhaustive search over caps and polynomial line profiles (Python and C11, integer arithmetic). The cap statements and the line-sum statements with $8$ or more uniform directions are checked again by separately written programs with different methods (a SAT formulation, PySAT with CaDiCaL, no proof certificates; and a direct column-by-column search in C). The line-sum statements with $5$ to $7$ uniform directions, on which the size-$26$ result also depends, rest on the C part of the exhaustive search only; the finite part of the $39$-point result on its C and Python parts (same method).

**Scope and limits.** The proofs have not been formalised or reviewed by specialists. Weil's 1948 paper, Lidl–Niederreiter and Blokhuis's blocking-set paper were not read; their standard statements are used. Theorem numbers for the arXiv papers were read in their LaTeX sources. For $p \le 11$ the small-prime exclusions in the paper reprove known cases. In $\mathbb{F}_{13}^3$ the sizes $39, 52, 65, 78, 91$ remain open.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [fuglede-fp3-nonspectral.pdf](fuglede-fp3-nonspectral.pdf) | 190,142 | `88fd3e71d137c660dc4dd945b2415331` |
| [fuglede-fp3-nonspectral-v1.zip](fuglede-fp3-nonspectral-v1.zip) | 282,184 | `a48dfbc8b6afe646396506674178d3c1` |

## How to cite

```bibtex
@misc{pullagurla_fuglede_fp3_nonspectral,
  author       = {Pullagurla, Aditya Reddy},
  title        = {No spectral subset of 𝔽ₚ³ has (p − r)p elements when r ≥ 1 and 2r³ ≤ p² (p ≥ 7)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829811},
  url          = {https://doi.org/10.5281/zenodo.24829811}
}
```
