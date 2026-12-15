# Largest subsets of Taylor's 344 equiangular lines lying in subspaces of dimension 39 to 42 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-05 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864376.svg)](https://doi.org/10.5281/zenodo.24864376)

- **Read:** [taylor-344-lines-sections.pdf](taylor-344-lines-sections.pdf) · [web page](https://decomposition.ai/papers/taylor-344-lines-sections/) · [Zenodo record](https://zenodo.org/records/24864376)
- **Cite:** [doi:10.5281/zenodo.24864376](https://doi.org/10.5281/zenodo.24864376) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Discrete Geometry
- **Keywords:** equiangular lines, two-graphs, Taylor two-graph, generalized Hamming weights, binary codes, computer-assisted proof

## Abstract

Let $X$ be the configuration of 344 equiangular lines in $\mathbb{R}^{43}$ with angle $\arccos(1/7)$ obtained from the unitary two-graph over $\mathbb{F}_{49}$ (Lin and Yu attribute these lines to Taylor), fixed by an explicit integer Gram matrix $M$. For $d<43$ let $m(d)$ be the largest number of lines of $X$ lying in a $d$-dimensional subspace. We prove $m(42)=248$, $m(41)=200$, $m(40)=168$ and $m(39)=152$. The proof is computer-assisted; this is a preprint, not peer reviewed. The result concerns this one configuration and gives no new bound on the maximum number of equiangular lines in these dimensions.

**Background.** Lin and Yu (arXiv:1801.04502v2, Section 3.1 and Table 3; Linear Algebra Appl. 588 (2020)) found subsets of these four sizes by randomized search among the 344 lines and compared them with the relative bounds 288, 246, 213, 187; they did not claim that their subsets are the largest. Barg and Yu state that the maximum number of equiangular lines is 276 in $\mathbb{R}^n$ for $24\le n\le 41$ and 344 in $\mathbb{R}^{43}$. On 5 December 2026 we searched arXiv, the web, Zenodo and the 16 works citing Lin and Yu listed by Semantic Scholar (13 screened by abstract or source, 3 by title only); In these sources we found no earlier upper bound on $m(d)$ for this configuration. OpenAlex records 18 citing works, but its list could not be retrieved that day (request limit), so works listed only by OpenAlex were not screened. This is not a claim of priority.

**Method.** The lattice $L$ of integer points in the rational column space of $M$ reduces modulo 2 to a binary code $C$ of length 344 and dimension 43. A subset of $X$ lying in dimension $43-r$ forces an $r$-dimensional subcode of $C$ to vanish on it, so $m(43-r)\le 344-d_r(C)$, where $d_r$ is the $r$-th generalized Hamming weight. Using fibre parity and coordinate permutations that preserve $C$, every codeword of weight at most 103 is normalised into one of two exhaustively enumerated families of 629,407,744 words. This gives $d_1=96$ and no weights 97 to 103; counting arguments plus exact searches over the 16,464 minimum words through a fixed coordinate (58,996 minimum words in all) give $d_2=144$, $d_3=176$, $d_4=192$. Four stored subsets of sizes 248, 200, 168, 152 with Gram ranks 42, 41, 40, 39 give the lower bounds.

**Verification.** All computations use exact integer and binary arithmetic. The enumerations and searches are each checked by assertions in two separately written programs (Python and C++); for the search over four minimum words the second check runs a small C++ test on Python-generated words, and that the coordinate permutations preserve $C$ is checked in Python only. Witness ranks are computed exactly by fraction-free elimination and, separately, modulo 22 primes with a Hadamard bound. `sh run_all.sh` in the archive runs everything in about one minute of CPU time on an Apple M5 Max; a fresh unzip run and mutation tests are logged in the archive.

**Scope and limits.** Only the explicit configuration $X$ is treated; we did not compare it with the Gram matrices of Lin and Yu or check whether all 344-line configurations in $\mathbb{R}^{43}$ are isometric to it. Dimensions 38 and below are not covered. The reduction lemmas and counting arguments are proved on paper and have not been checked by a specialist. Taylor's thesis and his 1977 paper were not read; the relative bound is quoted as stated by Lin and Yu.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [taylor-344-lines-sections.zip](taylor-344-lines-sections.zip) | 145,881 | `73d846b1d3d7cfe8c0b3c7ef268bc19a` |
| [taylor-344-lines-sections.pdf](taylor-344-lines-sections.pdf) | 112,517 | `dffa7759210b1e1e63eff81da6f417ed` |

## How to cite

```bibtex
@misc{pullagurla_taylor_344_lines_sections,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Largest subsets of Taylor's 344 equiangular lines lying in subspaces of dimension 39 to 42 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24864376},
  url          = {https://doi.org/10.5281/zenodo.24864376}
}
```
