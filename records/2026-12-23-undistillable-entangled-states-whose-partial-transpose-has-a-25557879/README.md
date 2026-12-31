# Undistillable entangled states whose partial transpose has a fraction of negative eigenvalues tending to one, conditional on Faisal's two-qutrit theorem

Aditya Reddy Pullagurla ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-23 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25557879.svg)](https://doi.org/10.5281/zenodo.25557879)

- **Read:** [undistillable-npt-negative-eigenvalues.pdf](undistillable-npt-negative-eigenvalues.pdf) · [web page](https://decomposition.ai/papers/undistillable-npt-negative-eigenvalues/) · [Zenodo record](https://zenodo.org/records/25557879)
- **Cite:** [doi:10.5281/zenodo.25557879](https://doi.org/10.5281/zenodo.25557879) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Quantum Information
- **Keywords:** bound entanglement, negative partial transpose, distillability, partial transpose spectrum, Werner states, logarithmic negativity, conditional result

## Abstract

**Conditional record.** The undistillability and zero-key conclusions assume Theorem 2(c) and the zero-key statement of Section IX of I. Faisal, *Bound Entanglement with Negative Partial Transpose Exists in Every Local Dimension at Least Three*, arXiv:2611.34921v2, an unrefereed preprint. The matrix and eigenvalue statements are unconditional. Preprint, not peer reviewed.

**Result.** Unconditionally: for every $n\ge1$ there is a positive definite state $\rho_n$ on $\mathbb{C}^{3^n}\otimes\mathbb{C}^{3^n}$, prepared by local operations and shared randomness from $n$ copies of Faisal's two-qutrit Werner state $\tau=(1579\,I-543\,F)/12582$, whose partial transpose has exactly $9^n-8^n$ negative eigenvalues; for any Werner seed $(I-tF)/(d_0^2-td_0)$ with $1/d_0<t<1$ the count is $d_0^{2n}-(d_0^2-1)^n$. Mixtures with $\tau^{\otimes k}\otimes\pi^{\otimes(n-k)}$ keep at least a fraction $1-(8/9)^{n-k}$ of negative eigenvalues and have logarithmic negativity at least $k\log_2(1+50/6291)-1$. Local compression gives at least $d^2-8^{\lceil\log_3 d\rceil}$ negative eigenvalues in local dimension $d$. A state undistillable from one copy has at most $(d-2)^2$ negative eigenvalues, by a known corollary of Johnston and Kribs. Conditionally on the input from Faisal's preprint, all these states are NPT, undistillable and have zero distillable secret key, so the largest number of negative partial-transpose eigenvalues of an undistillable state on $\mathbb{C}^d\otimes\mathbb{C}^d$ is $d^2-o(d^2)$ and at most $(d-2)^2$.

**Background.** Rana (arXiv:1304.6775v2, Theorem 1) bounds the number of negative eigenvalues of a partial transpose by $(d-1)^2$, and Johnston (arXiv:1305.0257v2, Theorem 2) shows this is attained. The NPT bound entangled states in Faisal's preprint are Werner states, or are obtained from one copy of a Werner state by a local filter and separable noise; the partial transpose of each has at most one negative eigenvalue. For two qutrits, Chen and Đoković (arXiv:1602.04416v1, Corollary 6) show that a one-copy-undistillable NPT state has exactly one negative eigenvalue. Searches on 23 December 2026 covered arXiv, OpenAlex with fallbacks, TheoremSearch, Zenodo, GitHub and the web; zbMATH Open timed out. We found no earlier construction of undistillable NPT states with a fraction of negative eigenvalues tending to one. This is not a claim of priority.

**Method.** Mixing $\tau$ with the maximally mixed state reproduces the separable Werner state $\pi=(3I-F)/24$. In the $n$-th tensor power we remove the term with no copy of $\tau$; the kernel of the partial transpose of $\pi^{\otimes n}$, of dimension $9^n-8^n$, becomes a negative eigenspace. The upper bound is Corollary 5.4 of Johnston and Kribs (arXiv:0909.3907v4) with $k=2$, which rests on the dimension bound of Cubitt, Montanaro and Winter (arXiv:0706.0705v1), together with the distillability criterion of Dür, Cirac, Lewenstein and Bruß.

**Verification.** Run `python3 verify/check.py`, `python3 verify/spectrum.py` and `python3 verify/stress.py` in the unpacked archive; they took about 2 s, 14 s and 4 s on an Apple M5 Max. The first evaluates the formulas of the proofs in exact rational arithmetic; the second, independently, builds the matrices from their definitions and finds their exact spectra from characteristic polynomials; the third recomputes small cases by Sylvester inertia and rejects 10 mutations. All refuse to run without assertions.

**Scope and limits.** The conditional conclusions depend on an unrefereed preprint whose certificate program we did not rerun. The programs check finite cases ($n\le3$ explicitly); the general statements are proved on paper, checked by AI referees and not peer reviewed. The lower and upper bounds on the largest count differ for every $d\ge4$, and the compression bound is vacuous for some $d$ (for example $10\le d\le22$). The code is MIT licensed.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [undistillable-npt-negative-eigenvalues.pdf](undistillable-npt-negative-eigenvalues.pdf) | 125,259 | `481de28336935e4613dfb9f2a3adc9c1` |
| [undistillable-npt-negative-eigenvalues.zip](undistillable-npt-negative-eigenvalues.zip) | 189,558 | `cc1c452ae9117a9d588a990a2e1d44f8` |

## How to cite

```bibtex
@misc{pullagurla_undistillable_npt_negative_eigenvalues,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Undistillable entangled states whose partial transpose has a fraction of negative eigenvalues tending to one, conditional on Faisal's two-qutrit theorem},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25557879},
  url          = {https://doi.org/10.5281/zenodo.25557879}
}
```
