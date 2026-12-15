# Bring's curve is a strict local maximum of the first Laplace eigenvalue on genus-4 Teichmüller space (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version 2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885815.svg)](https://doi.org/10.5281/zenodo.24885815)

- **Read:** [bring-curve-lambda1-local-max.pdf](bring-curve-lambda1-local-max.pdf) · [web page](https://decomposition.ai/papers/bring-curve-lambda1-local-max/) · [Zenodo record](https://zenodo.org/records/24885815)
- **Cite:** [doi:10.5281/zenodo.24885815](https://doi.org/10.5281/zenodo.24885815) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Spectral Geometry
- **Keywords:** Bring's curve, Laplace eigenvalue, hyperbolic surfaces, Teichmüller space, spectral geometry, interval arithmetic, computer-assisted proof

## Abstract

**Version 2.** This version corrects the quadrature rule of version 1 (4 December 2026). Version 1 integrated each cell by the midpoint value plus the $c_{20}$ and $c_{02}$ terms of the Taylor remainder and omitted the mixed remainder term $\int c_{11}(\xi)\,uw$; the rule was therefore not rigorous. Version 2 adds the bound $\pm\sup|c_{11}|\,h_s^2h_v^2$ per cell in the C certifier, the Python cross-check and the C++ program of the independent checks, adds a certificate that the closed-form representation matrices lie within $10^{-13}$ of an exact orthogonal representation (the programs widen them by that amount), and reruns everything. All conclusions of version 1 still certify, with slightly changed constants: the enclosures of $\lambda_1(X_4)$ and of the next two eigenvalues, the slope (now at least $0.081258143$) and the second-order coefficients (now at most $-0.064187666$ and $-0.047850362$). The second checker shared the quadrature omission and is not independent on that point. The files of version 1 are unchanged in the earlier version of the record.

We prove that Bring's curve $X_4$, with its hyperbolic metric, is a strict local maximum of the first positive Laplace eigenvalue $\lambda_1$ on the $18$-dimensional Teichmüller space $\mathcal{T}_4$: some neighbourhood $U$ of $X_4$ satisfies $\lambda_1(X)<\lambda_1(X_4)$ for all $X\in U\smallsetminus\{X_4\}$. We also prove $\lambda_1(X_4)\in[1.91569978,\,1.91809397]$ with multiplicity exactly $6$, and that the next eigenvalue lies in $[2.78981785,\,2.79351452]$ with multiplicity exactly $5$. Previously $m_1(X_4)\ge4$ was proved (Fortier Bourque and Petri, arXiv:2302.02540v3, §9.2) and the multiplicities $6$ and $5$ were suggested by Cook's finite-element computations (arXiv:2108.11825v1, Table E.1). The proof is computer-assisted; this is a preprint and has not been peer reviewed.

**Background.** The strongest known upper bound in genus $4$ is $\lambda_1\le2$ (Yang–Yau with the improvement of El Soufi–Ilias, listed as the best genus-$4$ bound in arXiv:2111.12716v2, Table 4); the bootstrap bounds $2.1545041334$ (arXiv:2111.12716v2) and $2.17$ (arXiv:2111.13215v2) and the linear programming bound $2.173806$ (arXiv:2302.02540v3) are weaker here. The non-rigorous finite-element value $\lambda_1(X_4)\approx1.91556$ is listed in arXiv:2302.02540v3, Table 3. Cook conjectured that the surface with the largest automorphism group maximizes $\lambda_1$ in each genus (arXiv:2108.11825v1, Conjecture 5.3). We found no earlier proof of local maximality and no earlier rigorous enclosure of $\lambda_1(X_4)$ (arXiv, web, Zenodo, and the papers above, searched 4 December 2026; OpenAlex citer lists could not be retrieved that day); this is not a claim of priority. Global maximality remains open.

**Method.** The isometry group $S_5\times C_2$ contains a central orientation-reversing involution $J$ that splits the tangent space into $Q_+\cong4^+\oplus5^+$ and $Q_-\cong4^-\oplus5^-$; the first eigenspace is $6^-$. Along $Q_+$ the first-order perturbation of the $6$ eigenvalues is traceless and nonzero, giving a linear decrease with slope at least $0.081258143$. Along $Q_-$ it vanishes by $J$-symmetry; we bound the second-order change of the mean eigenvalue by $-0.064187666\|w_4\|^2-0.047850362\|w_5\|^2$, using a maximum-principle bound for the curvature correction and a variational bound for the resolvent term built from the $5^+$ and $5'^+$ eigenfunctions. A two-case argument in Kato's reduced $6\times6$ matrix combines the two halves.

**Verification.** Run `bash verify/run_all.sh` (needs clang, clang++ and Python 3 with SymPy and mpmath). It first certifies the representation matrices (exact integer arithmetic), then compiles an integer-only fixed-point interval certifier (C99, scale $2^{56}$, outward rounding, no floating point or libm), runs the main verifier (exact algebra in SymPy, `mpmath.iv` intervals, a Python cross-check of 17 C integrals, a runtime check that every printed bound is rounded outward, and ten mutation tests, all rejected), and runs a second check written separately, followed by regression pins on the printed constants: algebra and geometry in Python, plus a second integer-only interval certifier in C++17 (scale $2^{52}$, different grids, six further mutation tests). The two certifiers use the same corrected per-cell quadrature rule and are not independent on that rule. A replay from a fresh copy on an Apple M5 Max with other jobs running took about 5 minutes (301 s); other machines will differ. The witness contains only candidate eigenvalues and coefficients; all bounds are recomputed.

**Scope and limits.** The result is local; the neighbourhood size is not computed. The decrease is linear along half of the directions and only quadratic along the other half. The second-order expansion, the final reduction (Ahlfors chart, curvature equation, Kato reduction), the heat-kernel majorant and the mean-value step are proved on paper and are not formalized; the second-order argument is the part most in need of expert checking. The correctness of the programs, compiler and hardware is assumed. Specialists have not reviewed it.

Version 1 of this record: doi:10.5281/zenodo.24829803. Companion records using the same method: Bolza surface (genus $2$), doi:10.5281/zenodo.24829799; Klein quartic (genus $3$), doi:10.5281/zenodo.24829801; Macbeath's surface (genus $7$), doi:10.5281/zenodo.24829807.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [bring-curve-lambda1-local-max-v2.zip](bring-curve-lambda1-local-max-v2.zip) | 269,416 | `b47ee4934733e55033eb1ace4c4830e6` |
| [bring-curve-lambda1-local-max.pdf](bring-curve-lambda1-local-max.pdf) | 144,308 | `b2b30b528177211806a1cbeac42163fc` |

## How to cite

```bibtex
@misc{pullagurla_bring_curve_lambda1_local_max,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Bring's curve is a strict local maximum of the first Laplace eigenvalue on genus-4 Teichmüller space (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {2},
  doi          = {10.5281/zenodo.24885815},
  url          = {https://doi.org/10.5281/zenodo.24885815}
}
```
