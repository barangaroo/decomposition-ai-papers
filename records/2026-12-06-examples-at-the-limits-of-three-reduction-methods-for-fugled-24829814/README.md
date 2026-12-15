# Examples at the limits of three reduction methods for Fuglede's conjecture over 𝔽₂⁸ and 𝔽₂⁹ (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829814.svg)](https://doi.org/10.5281/zenodo.24829814)

- **Read:** [fuglede-f2-9-method-limits.pdf](fuglede-f2-9-method-limits.pdf) · [web page](https://decomposition.ai/papers/fuglede-f2-9-method-limits/) · [Zenodo record](https://zenodo.org/records/24829814)
- **Cite:** [doi:10.5281/zenodo.24829814](https://doi.org/10.5281/zenodo.24829814) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Harmonic Analysis & Fuglede
- **Keywords:** Fuglede's conjecture, spectral sets, tiling, finite vector spaces, Walsh-Hadamard transform, orthogonal character families, computer-assisted proof, linear programming bound

## Abstract

Three explicit examples marking where three reduction methods for Fuglede's conjecture over $\mathbb{F}_2^8$ and $\mathbb{F}_2^9$ stop working, in the setting of Ferguson and Iosevich (arXiv:2610.30712v1). (1) Computational: an aperiodic $64$-point spectral set $\Lambda^{**} \subset \mathbb{F}_2^9$ whose Fourier support ($101$ points, full affine span) contains no $8$-point set $T$ with $T+T$ in the support; the largest such $T$ has $6$ points, so the support test of their Lemma 2.1 cannot give a tiling complement for any spectral partner of $\Lambda^{**}$. $\Lambda^{**}$ itself tiles by $112$ three-dimensional subgroups, so it is not a counterexample. (2) A triply-even $64$-point set $Q^* \subset \mathbb{F}_2^8$ with the Fourier properties recorded in their Section 6.12 (the listed conditions on $c = W_{Q^*}/16$, three of the four hold for every $64$-point set, and no $3$-dimensional subspace in $\operatorname{supp} c$) that has no $4$-point tiling complement; its largest orthogonal character family has exactly $32$ members (a coset bound and an explicit family), and a nonnegative dual function of linear-programming type gives the weaker bound $42$. (3) Examples showing that their Theorem 6.10 fails with eighth-integral instead of quarter-integral Fourier coefficients, and that the triply-even hypothesis in the plane-complement question of their Section 6.12 cannot be replaced by doubly even, even with $48$ orthogonal characters. Computer-assisted; preprint, not peer reviewed.

**Background.** Kadowaki proved Fuglede's conjecture in $\mathbb{F}_2^7$ (arXiv:2610.24022). Ferguson and Iosevich proved it in $\mathbb{F}_2^8$ and showed that in $\mathbb{F}_2^9$ every spectral set of size other than $64$ tiles (arXiv:2610.30712v1, Theorems 1.1 and 1.2; also arXiv:2610.36417); they left open the uniform four-fiber case (Section 6.12) and gave a $64$-point tile without a subspace complement (arXiv:2610.42005). Z. Lin's unrefereed, AI-produced preprint (aiXiv:2611.03171v1, 28 November 2026; code version 1.2, doi:10.5281/zenodo.24626405) claims that every $64$-point spectral set in $\mathbb{F}_2^9$ tiles. Our partial results on the uniform four-fiber case, which the claim if correct would supersede, are not included. None of the examples contradicts the claim: $Q^*$ has $32 < 37$ orthogonal characters, so it is consistent with Lin's Theorem 3.1, and it shows that the threshold $37$ there cannot be lowered to $32$; the example in (3) shows that "triply even" there cannot be replaced by "doubly even". On 2026-12-06 we read Lin's preprint in full and searched arXiv, Zenodo and the web (OpenAlex and Semantic Scholar on 2026-12-04); we found none of these examples elsewhere. This is not a claim of priority.

**Method.** Explicit witness sets checked exactly; the bound $32$ by counting family members in the cosets of a $5$-dimensional subspace (the coset method also appears in Lin's Section 6); a nonnegative dual function (a linear-programming dual certificate); hand proofs for the half-density example.

**Verification.** `bash verify/run_all.sh` runs two separately written verifiers: `verify_all.py` (standard library only, exact integer arithmetic) and `independent_check.py` (direct character sums; clique numbers by Bron–Kerbosch search and by SAT through PySAT/CaDiCaL 1.5.3), a witness-file consistency check, a mutation test (six one-value changes, each must exit nonzero), and a check that all programs refuse to run under `python -O`. Each verifier runs in under one second on one core of an Apple M5 Max (Python 3.9.6). The SAT calls emit no DRAT/LRAT proofs; the clique numbers are also found by two exhaustive searches that do not use SAT. The short hand-written arguments are not checked by the programs.

**Scope and limits.** These are examples about methods; they do not prove or disprove Fuglede's conjecture in $\mathbb{F}_2^9$ and do not test the correctness of Lin's preprint, whose proof we have not checked. Statements of Ferguson–Iosevich are cited from the LaTeX source of arXiv:2610.30712v1, a preprint. Whether a set as in (2) can carry $33$ to $36$ orthogonal characters is open. No proof-assistant formalization; no outside expert has checked the arguments. Code under MIT licence; PySAT and CaDiCaL (MIT) are not included.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [fuglede-f2-9-method-limits.pdf](fuglede-f2-9-method-limits.pdf) | 99,895 | `490dc511ebf946e37095b1babe8ebcd4` |
| [fuglede-f2-9-method-limits-v1.zip](fuglede-f2-9-method-limits-v1.zip) | 137,172 | `1a528a133f67be01b5e7a8372e82eb62` |

## How to cite

```bibtex
@misc{pullagurla_fuglede_f2_9_method_limits,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Examples at the limits of three reduction methods for Fuglede's conjecture over 𝔽₂⁸ and 𝔽₂⁹ (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829814},
  url          = {https://doi.org/10.5281/zenodo.24829814}
}
```
