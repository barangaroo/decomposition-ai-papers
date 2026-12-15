# Macbeath's genus-7 Hurwitz surface is a strict local maximum of the first Laplace eigenvalue in the Teichmüller space 𝒯₇ (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version 2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885816.svg)](https://doi.org/10.5281/zenodo.24885816)

- **Read:** [macbeath-lambda1-local-max.pdf](macbeath-lambda1-local-max.pdf) · [web page](https://decomposition.ai/papers/macbeath-lambda1-local-max/) · [Zenodo record](https://zenodo.org/records/24885816)
- **Cite:** [doi:10.5281/zenodo.24885816](https://doi.org/10.5281/zenodo.24885816) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Spectral Geometry
- **Keywords:** Laplace eigenvalue, hyperbolic surfaces, Hurwitz surface, Macbeath surface, Teichmüller space, spectral geometry, perturbation theory, interval arithmetic, computer-assisted proof

## Abstract

**Version 2 (correction).** Version 1 (doi:10.5281/zenodo.24829807) computed each quadrature cell as the midpoint value plus $c_{20}\int u^2+c_{02}\int w^2$ and omitted the mixed Lagrange-remainder term $\int c_{11}(\xi)\,uw$, bounded by $\sup|c_{11}|\,h_s^2h_v^2$ per cell, so that quadrature rule was not rigorous. Version 2 adds the term in the C certifier, the Python recomputation of the integrals and the second implementation; the second implementation had the same omission and is therefore not independent of the main certifier on the quadrature rule. Version 2 also certifies that the closed-form representation matrices lie within $10^{-13}$ of an exact orthogonal representation and widens them by that amount. All conclusions of version 1 remain certified, with slightly changed constants: $\lambda_1(X_7) \in [1.24005191, 1.24016715]$, the Theorem 4 slope $0.0068775955$, and $\tau_{9_2^-} \le -0.014087166$, $\tau_{9_3^-} \le -0.010341534$ (version 1: $[1.24005192, 1.24016714]$, $0.0068789007$, $-0.014101157$, $-0.010354417$). The theorem statements are not stronger than in version 1.

We prove that Macbeath's genus-7 Hurwitz surface $X_7$ (the Fricke–Macbeath surface, with its hyperbolic metric) is a strict local maximum of the first positive Laplace eigenvalue $\lambda_1$ on the 36-dimensional Teichmüller space $\mathcal{T}_7$: there is an open neighbourhood $U$ of $X_7$ with $\lambda_1(X) < \lambda_1(X_7)$ for all $X \in U \setminus \{X_7\}$. The neighbourhood is not quantified and global maximality is not addressed. We also prove that $\lambda_1(X_7)$ has multiplicity $7$, that its eigenspace carries the representation $7_1^-$ of $\mathrm{PSL}_2(\mathbb{F}_8) \times C_2$, and that $\lambda_1(X_7) \in [1.24005191, 1.24016715]$. The proof is computer-assisted. Preprint, not peer reviewed.

**Background.** Lee (arXiv:2311.02632v2, Theorem 4.1) proved that $\lambda_1(X_7)$ has multiplicity $7$ and lies in $[1.23, 1.26]$. For all closed hyperbolic surfaces of genus $7$, Table 4 of Kravchuk, Mazáč and Pal (arXiv:2111.12716v3, doi:10.1090/cams/26) lists the bound $\lambda_1 < 1.51326783$; Bonifacio (arXiv:2111.13215v2, Section 4.2) reports the numerical bound $1.55$ for $g \ge 7$. These bounds leave global maximality of $X_7$ open. We found no earlier statement or proof that $X_7$ is a local maximum or saddle point of $\lambda_1$ on $\mathcal{T}_7$ (arXiv; works citing Lee, Kravchuk–Mazáč–Pal and Bonifacio; Zenodo; web; searched 4 December 2026); this is not a claim of priority.

**Method.** Representation theory of the isometry group splits the tangent space as $Q_+ \oplus Q_- \cong (9_2^+ \oplus 9_3^+) \oplus (9_2^- \oplus 9_3^-)$. On $Q_+$ the first-order splitting matrix $M(v)$ of the 7-fold eigenvalue is traceless with $\lambda_{\min}(M(v)) \le -0.0068775955\,\|v\|$. On $Q_-$ the first-order term vanishes, and the average second-order shift is at most $-0.010341534\,\|w\|^2$, bounded without solving a PDE (maximum principle and a variational bound with explicit trial functions). Evenness of the reduced $7\times 7$ operator in the $Q_-$ variable, which follows from the central orientation-reversing isometry, combines the two estimates. The eigenvalue enclosures come from explicit quasimodes and a heat-trace bound at $t = 9/10$ that uses the exact systole $2\operatorname{arccosh}(1+4\eta+2\eta^2)$, $\eta = 2\cos(2\pi/7)$.

**Verification.** `bash verify/run_all.sh` (needs clang, clang++, Python with SymPy and mpmath). The group-theoretic inputs are checked in exact symbolic arithmetic. The numerical inequalities are certified by an integer-only C99 interval program (fixed point $2^{56}$, no floating point, no libm) and by outward-rounded `mpmath.iv` interval arithmetic. The main verifier rejects 10 mutated inputs. A second implementation (integer C++17, scale $2^{52}$, different grids; separate code, but the same witness file, the same formulas and the same quadrature rule) recomputes the eigenvalue, heat-trace, splitting and second-order enclosures and rejects 6 mutations; it checks the code, not the mathematics. A replay of the archive from a clean copy took $341$ s on an Apple M5 Max (about five times longer on a heavily loaded machine).

**Scope and limits.** The code does not check the analytic framework, which is proved on paper: the heat-kernel formula and an upper bound for it, the pre-trace and ball-counting argument, the mean-value and maximum principles, the variational bound, the second-order perturbation formula (derived on paper in Section 3.5; this is the step most in need of independent checking) and the Ahlfors chart / Kato reduction. The homomorphism property of the explicit representation matrices follows from their construction; the code checks it only in interval arithmetic, and a stability lemma, proved on paper with its hypotheses checked in exact integer arithmetic, gives an exact orthogonal representation within $10^{-13}$ of them. The second certifier was written in the same project, is not an external check, and uses the same quadrature rule as the main certifier. Specialists have not reviewed the proof.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [macbeath-lambda1-local-max-v2.zip](macbeath-lambda1-local-max-v2.zip) | 289,226 | `3867bb1e310722fa9f9a25d0deed167d` |
| [macbeath-lambda1-local-max.pdf](macbeath-lambda1-local-max.pdf) | 165,245 | `16346e493bf7980e33832d8a8977cbfd` |

## How to cite

```bibtex
@misc{pullagurla_macbeath_lambda1_local_max,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Macbeath's genus-7 Hurwitz surface is a strict local maximum of the first Laplace eigenvalue in the Teichmüller space 𝒯₇ (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {2},
  doi          = {10.5281/zenodo.24885816},
  url          = {https://doi.org/10.5281/zenodo.24885816}
}
```
