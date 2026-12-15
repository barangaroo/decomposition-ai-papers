# The Klein quartic is a strict local maximum of the first Laplace eigenvalue on genus-3 Teichmüller space (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version 2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885814.svg)](https://doi.org/10.5281/zenodo.24885814)

- **Read:** [klein-quartic-lambda1-local-max-v2.pdf](klein-quartic-lambda1-local-max-v2.pdf) · [web page](https://decomposition.ai/papers/klein-quartic-lambda1-local-max/) · [Zenodo record](https://zenodo.org/records/24885814)
- **Cite:** [doi:10.5281/zenodo.24885814](https://doi.org/10.5281/zenodo.24885814) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Spectral Geometry
- **Keywords:** Klein quartic, Laplace eigenvalue, hyperbolic surfaces, Teichmüller space, spectral geometry, interval arithmetic, computer-assisted proof

## Abstract

**Version 2.** This version corrects Version 1. The per-cell quadrature rule of Version 1 omitted the mixed second-order Lagrange-remainder term $\int c_{11}(\xi)\,uw$, which is bounded by $\sup|c_{11}|\,h_s^2h_v^2$ per cell, so the quadrature of Version 1 was not rigorous. Version 2 adds that term in the C certifier and in the Python interval cross-check, adds a certificate that the closed-form representation matrices lie within $10^{-13}$ of an exact orthogonal representation (with all matrix intervals widened by $10^{-13}$), and replays everything. All conclusions of Version 1 still certify. Changed constants: the slope $0.1144279\to0.1144151$; $\lambda_1(X_3)\in[2.67742387,2.67844194]$ (lower end was $2.67742388$); $|c_+|\in[0.856204336,0.88226065]$ (was $[0.856299965,0.882165003]$); $|c_-|\in[1.95774703,1.98234612]$ (was $[1.95789447,1.98219865]$); smaller changes in the last digits of the other enclosures are listed in the paper and in `paper/CHANGES_V2.md`. The checks of Version 1 did not detect the omission; the second checks are not independent of the main code on the quadrature rule. Version 2 additionally compares the C certifier with the Python cross-check on the same grid, which would reject a missing mixed term; this is a consistency check, not an independent derivation. The prior-work search of 4 December 2026 was not repeated for Version 2.

We prove that the Klein quartic $X_3$, with its hyperbolic metric, is a strict local maximum of the first positive Laplace eigenvalue $\lambda_1$ on the $12$-dimensional Teichmüller space $\mathcal{T}_3$: some neighbourhood $U$ of $X_3$ satisfies $\lambda_1(X)<\lambda_1(X_3)$ for all $X\in U\smallsetminus\{X_3\}$, and in a real-analytic chart the decrease is at least linear with slope $0.1144151$. We also enclose $\lambda_1(X_3)\in[2.67742387,\,2.67844194]$. The multiplicity $8$ of $\lambda_1(X_3)$ was proved by Fortier Bourque and Petri (arXiv:2111.14699v4, Theorems 1.2 and 5.1); we re-prove it independently. Our lower bound $4.686011$ for the next eigenvalue is weaker than their $\lambda_9\ge5.5$. The proof is computer-assisted; this is a preprint and has not been peer reviewed.

**Background.** Kravchuk, Mazáč and Pal proved $\lambda_1<2.6784823893$ for every hyperbolic orbifold of genus $3$ (arXiv:2111.12716v2, Theorem 1.1(3)); Bonifacio obtained the numerical bootstrap bound $2.678483$ (arXiv:2111.13215v2); Ros proved $\lambda_1\le2(4-\sqrt7)$ for all metrics of area $8\pi$ (arXiv:2010.14857). Cook conjectured that the Klein quartic globally maximizes $\lambda_1$ in genus $3$ (arXiv:2108.11825v1, Conjecture 5.2). Fortier Bourque and Petri proved that it maximizes the multiplicity of $\lambda_1$ in genus $3$, with $m_1=8$, $\lambda_1>2.575$ and $\lambda_9\ge5.5$ (arXiv:2111.14699v4). Cook's finite-element value $\lambda_1\approx2.6767$ was recomputed as $2.6779$ by Kravchuk, Mazáč and Pal. We found no earlier proof of local maximality (arXiv, web, Zenodo, and the papers above, searched 4 December 2026; OpenAlex citer lists could not be retrieved that day); this is not a claim of priority. Global maximality remains open.

**Method.** The isometry group $\mathrm{PGL}_2(\mathbb{F}_7)$ acts on the tangent space by two inequivalent real representations $6^+\oplus6^-$, and both occur once in $\operatorname{Sym}^2(8^+)$, where $8^+$ is the first eigenspace. By Schur's lemma the first-order perturbation of the $8$ eigenvalues is a traceless matrix with $\operatorname{tr}M(v,w)^2=c_+^2\|v\|^2+c_-^2\|w\|^2$. We construct the eigenspace and the quadratic differentials from explicit equivariant polynomials glued by a partition of unity, bound the errors (quasimode residuals, a heat-trace bound for completeness of the spectrum, a Bochner-type estimate and the mean-value property for the differentials), and enclose $|c_+|\in[0.856204336,0.88226065]$, $|c_-|\in[1.95774703,1.98234612]$. Kato's analytic perturbation theory in an Ahlfors chart gives the theorem.

**Verification.** Run `bash verify/run_klein.sh` (needs clang and Python 3 with SymPy and mpmath). It compiles an integer-only fixed-point interval certifier (C99, scale $2^{56}$, outward rounding, no floating point or libm), runs the main verifier (SymPy for exact algebra, `mpmath.iv` intervals, a Python cross-check of the C integrals, and nine mutation tests, all rejected, one of which removes the mixed term from the C certifier), first runs a certificate that the closed-form representation matrices lie within $10^{-13}$ of an exact orthogonal representation (every matrix interval is widened by that amount), and also runs two check scripts written separately from the main code. From a clean copy on an Apple M5 Max this took about $3$ to $3.5$ minutes (machine dependent; $209$ s under heavy load). The witness file contains only candidate eigenvalues and polynomial coefficients; all bounds are recomputed. One check script uses high-precision floating-point quadrature without error bounds and is a numerical cross-check only; the Python interval cross-check of the C integrals shares the per-cell quadrature rule with the C program, so the second checks are not independent of the main code on that rule.

**Scope and limits.** The result is local; the neighbourhood size is not computed. The final reduction (Ahlfors chart, curvature equation, Kato reduction), the heat-kernel majorant, the mean-value step and the two representation-stability lemmas are proved on paper and are not formalized. The correctness of the programs, compiler and hardware is assumed. The work was checked by an internal reviewer who replayed the code; specialists have not reviewed it. Some cited papers were read only as abstracts (listed in the paper).

This record is Version 2 of the record with Version 1 doi:10.5281/zenodo.24829801. Companion records using the same method: Bolza surface (genus $2$), doi:10.5281/zenodo.24829799; Bring's curve (genus $4$), doi:10.5281/zenodo.24829803; Macbeath's surface (genus $7$), doi:10.5281/zenodo.24829807.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [klein-quartic-lambda1-local-max-v2.pdf](klein-quartic-lambda1-local-max-v2.pdf) | 155,678 | `2ef956d0d21c236f2b42a99e34b106ea` |
| [klein-quartic-lambda1-local-max-v2.zip](klein-quartic-lambda1-local-max-v2.zip) | 258,753 | `8e633dc9aea2f0851586eaf241341c9e` |

## How to cite

```bibtex
@misc{pullagurla_klein_quartic_lambda1_local_max,
  author       = {Pullagurla, Aditya Reddy},
  title        = {The Klein quartic is a strict local maximum of the first Laplace eigenvalue on genus-3 Teichmüller space (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {2},
  doi          = {10.5281/zenodo.24885814},
  url          = {https://doi.org/10.5281/zenodo.24885814}
}
```
