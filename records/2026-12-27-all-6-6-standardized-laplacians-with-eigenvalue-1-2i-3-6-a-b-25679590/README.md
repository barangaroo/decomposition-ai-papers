# All 6×6 standardized Laplacians with eigenvalue (1+2i/√3)/6, a boundary point of their eigenvalue region

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-27 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25679590.svg)](https://doi.org/10.5281/zenodo.25679590)

- **Read:** [order-six-standardized-laplacians-at-a-threshold-point.pdf](order-six-standardized-laplacians-at-a-threshold-point.pdf) · [web page](https://decomposition.ai/papers/order-six-standardized-laplacians-at-a-threshold-point/) · [Zenodo record](https://zenodo.org/records/25679590)
- **Cite:** [doi:10.5281/zenodo.25679590](https://doi.org/10.5281/zenodo.25679590) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Combinatorics · Graphs and Networks
- **Keywords:** standardized Laplacian, digraph Laplacian, eigenvalue region, inverse eigenvalue problem, stochastic matrices, spectral graph theory, computer-assisted proof

## Abstract

A standardized Laplacian of order $n$ is a real $n\times n$ matrix with zero row sums and off-diagonal entries in $[-1/n,0]$; $\Lambda_n$ denotes the set of all their eigenvalues. Let $z=1+2i/\sqrt3$ and $\zeta=e^{-\pi i/3}$. We prove that every standardized Laplacian $L$ of order six with eigenvalue $z/6$ is, after a simultaneous permutation of rows and columns, of the form $6L=I-Q+\mathrm{diag}(w)(I-Q^2)$, where $Q$ is the cyclic shift and $w_j=h+2\,\mathrm{Re}(\eta\zeta^j)$, $h=\sqrt{1/9+|\eta|^2}$, $0\le w_j\le 1$, $\eta\in\mathbb{C}$; and that $z/6$ lies on the boundary of $\Lambda_6$. Computer-assisted: one step rests on an integer certificate checked by two independent exact programs. Preprint, not peer reviewed.

**Background.** P. Chebotarev and H. Manjunath (arXiv:2612.39068v1, Section 11) gave this two-parameter family, verified that each member has the eigenvalue $z/6$, credited one member to an unpublished manuscript of the second author, and asked whether the point lies on the boundary, whether the family exhausts its realizations up to relabeling, and whether continuation can start from such a family. Earlier, P. Chebotarev (arXiv:2611.02249v1, Section 7) computed numerically that the boundary of $\Lambda_6$ over the edge $[\lambda_1,\lambda_2]$ of the inscribed polygon returns to the edge at the parameter $0.3333\pm10^{-4}$; the local threshold of his Theorem 7 there is exactly $1/3$, and the parameter $1/3$ is the point $z/6$. We answer the first two questions; the third is not addressed. We found no earlier proof (arXiv, OpenAlex including works citing their paper, Semantic Scholar, Crossref, zbMATH, Zenodo, DataCite, TheoremSearch, Hexagon and GitHub, searched 27 December 2026); this is not a claim of priority.

**Method.** The coordinates of an eigenvector for the eigenvalue $z/6$ have zero inside their convex hull, and the sector bound of Chebotarev and Manjunath leaves hulls with five or six vertices. With six vertices, an oriented-area inequality in each row, summed over the discrete Fourier modes, forces a unit directed cycle, and comparing modes gives the family. With five vertices up to cyclic relabeling of the pentagon there are three generic sign tables, which cover every placement of the sixth coordinate through weak inequalities; for each, nonnegative integer combinations of the available quadratic inequalities are positive definite after at most five six-way case splits (28 positive definite matrices in all). A unit cycle edge in every realization rules out the points $tz/6$, $t>1$, which gives the boundary statement.

**Verification.** Three Python programs (standard library) run in under ten seconds on an Apple Silicon Mac. Two check the certificate independently, in exact integer arithmetic, with real $12\times12$ matrices and with Hermitian $6\times6$ matrices over $\mathbb{Z}[\sqrt{-3}]$. The third compares them, tests the geometric lemmas and fifteen exact family members, and confirms that both checkers reject nine corruptions of the certificate or the sign tables. Commands and expected output are in the archive's README.

**Scope and limits.** The result concerns the single point $z/6$ for order six. The proofs on paper were checked by AI referees, not peer reviewed or formalised. The unpublished manuscript of H. Manjunath was not read.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [order-six-standardized-laplacians-at-a-threshold-point.pdf](order-six-standardized-laplacians-at-a-threshold-point.pdf) | 131,979 | `e1935e7166930976ccf48d9b2e1235a1` |
| [order-six-standardized-laplacians-at-a-threshold-point.zip](order-six-standardized-laplacians-at-a-threshold-point.zip) | 192,027 | `1348e495b7eb06a7b14f749245fb1cc8` |

## How to cite

```bibtex
@misc{pullagurla_order_six_standardized_laplacians_at_a_threshold_point,
  author       = {Pullagurla, Aditya Reddy},
  title        = {All 6×6 standardized Laplacians with eigenvalue (1+2i/√3)/6, a boundary point of their eigenvalue region},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25679590},
  url          = {https://doi.org/10.5281/zenodo.25679590}
}
```
