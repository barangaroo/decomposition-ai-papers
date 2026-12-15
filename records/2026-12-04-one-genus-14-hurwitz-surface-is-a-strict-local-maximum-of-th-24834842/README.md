# One genus-14 Hurwitz surface is a strict local maximum of the first Laplace eigenvalue on Teichmüller space 𝒯₁₄, and another is a saddle point (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-04 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24834842.svg)](https://doi.org/10.5281/zenodo.24834842)

- **Read:** [genus14-hurwitz-lambda1-dichotomy.pdf](genus14-hurwitz-lambda1-dichotomy.pdf) · [web page](https://decomposition.ai/papers/genus14-hurwitz-lambda1-dichotomy/) · [Zenodo record](https://zenodo.org/records/24834842)
- **Cite:** [doi:10.5281/zenodo.24834842](https://doi.org/10.5281/zenodo.24834842) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Spectral Geometry
- **Keywords:** Laplace eigenvalue, hyperbolic surfaces, Hurwitz surfaces, genus 14, Teichmüller space, spectral geometry, perturbation theory, interval arithmetic, computer-assisted proof

## Abstract

There are three closed Hurwitz surfaces of genus 14, the principal congruence quotients attached to the prime ideals $(13,\eta-r)$, $r\in\{7,8,10\}$, $\eta=2\cos(2\pi/7)$. Let $X^{(1)}$ ($r=7$, isometry group $\mathrm{PGL}_2(\mathbb{F}_{13})$) and $X^{(3)}$ ($r=10$, isometry group $\mathrm{PSL}_2(\mathbb{F}_{13})\times C_2$) carry their hyperbolic metrics, and let $\lambda_1$ be the first positive Laplace eigenvalue. We prove: (i) there is an open neighbourhood $U$ of $X^{(1)}$ in the 78-dimensional Teichmüller space $\mathcal{T}_{14}$ with $\lambda_1(X) < \lambda_1(X^{(1)})$ for all $X \in U \setminus \{X^{(1)}\}$; (ii) every neighbourhood of $X^{(3)}$ contains surfaces $X_\pm$ with $\lambda_1(X_-) < \lambda_1(X^{(3)}) < \lambda_1(X_+)$, so $X^{(3)}$ is neither a local maximum nor a local minimum of $\lambda_1$ (this is what "saddle point" in the title means). The neighbourhood in (i) is not quantified, global maximality is not addressed, and the surface with $r=8$ is not treated. We also prove that $\lambda_1(X^{(1)}) \in [0.9097659, 0.9106417]$ has multiplicity $12$ (representation $12_{c1}$) and $\lambda_1(X^{(3)}) \in [0.7467653, 0.7473788]$ has multiplicity $7$ (representation $7_a^-$). The proof is computer-assisted. Preprint, not peer reviewed. DOI: 10.5281/zenodo.24834842.

**Background.** For all closed hyperbolic surfaces of genus 14, Fortier Bourque and Petri (arXiv:2302.02540v3, Table 3) prove $\lambda_1 \le 1.049217$ by linear programming, improving $1.077385$ of Kravchuk, Mazáč and Pal (arXiv:2111.12716, doi:10.1090/cams/26, Table 4); they also list a systole-based lower bound $0.287470$ for $\lambda_1$ of a genus-14 surface of systole $6.887905$, and state that the genus-14 $(2,3,7)$-triangle surface labelled T14.1 in Conder's list has $m_1 \ge 12$ by representation theory (Section 9.2). Fortier Bourque, Gruda-Mediavilla, Petri and Pineault (arXiv:2312.03504v2) report numerical values of $\lambda_1$ and $m_1$ for all triangle surfaces of genus 2 to 20 and announce rigorous multiplicity results; their Figure 1 shows 12 as the largest numerically observed multiplicity among genus-14 triangle surfaces, consistent with our $m_1(X^{(1)}) = 12$; the idea of determining $m_1$ through representations of the isometry group goes back to Fortier Bourque and Petri (arXiv:2111.14699, doi:10.4310/jdg/1727712888). We found no earlier statement or proof that a genus-14 Hurwitz surface is, or is not, a local maximum of $\lambda_1$ on $\mathcal{T}_{14}$, and no earlier rigorous enclosure of $\lambda_1$ for these surfaces (arXiv; works citing the papers above via Semantic Scholar; Zenodo; web; searched 4 December 2026; one related master's thesis could not be accessed); this is not a claim of priority.

**Method.** Representation theory of the isometry group splits the tangent space. At $X^{(1)}$, a 53-dimensional subspace carries first-order splitting of the 12-fold eigenvalue with $\lambda_{\min}(M(v)) \le -0.0057570\,\|v\|$, and on the complementary 25-dimensional subspace the average second-order shift is negative ($\tau_{13^+} \le -0.0006077$, $\tau_{12_{c2}} \le -0.0007267$, from a primal variational bound). At $X^{(3)}$, the first-order splitting map is an isomorphism from a 27-dimensional subspace onto the traceless symmetric matrices on the eigenspace, and on a 12-dimensional subspace the average second-order shift is positive ($\tau_{12_3^+} \ge 0.0015633$, from a complementary variational bound with approximate solutions of seven inhomogeneous equations); a second-order correction along parabolic curves then raises all seven eigenvalues. Eigenvalue enclosures come from explicit quasimodes and heat-trace bounds based on the systole.

**Verification.** `bash verify/run_all.sh` (needs clang, Python with SymPy and mpmath). Group-theoretic inputs are checked in exact arithmetic; numerical inequalities are certified by an integer-only C99 interval program (fixed point $2^{56}$, no floating point, no libm) and outward-rounded `mpmath.iv` arithmetic; the main verifier rejects 12 mutated inputs. A second, independently written checker reproduces the algebraic and systole inputs, the $\mathrm{PSL}_2(\mathbb{F}_{13})$-level decompositions and the heat-trace bounds (separate code, same method); it does not check the $\mathrm{PGL}_2(\mathbb{F}_{13})$-level splitting at $X^{(1)}$, nor the quasimode, quadratic-differential, splitting and second-order bounds, which rest on one implementation. Printed totals are computed from unrounded intervals. From a fresh unzip of the archive the full run took $174$ s on an Apple M5 Max.

**Scope and limits.** The code does not check the analytic framework, which is proved on paper: the heat-kernel bound and ball counting, the triangle eigenvalue bounds, the second-order trace formula, the variational bounds, the Bochner identity (proved in the paper) and mean-value inequality, the maximum principle, and the Ahlfors chart with the Rellich/Kato reduction. These lemmas were written for this version; one independent referee checked them (the Bochner lemma was added after that review). The homomorphism property of the explicit representation matrices follows from their construction; the code checks it in interval arithmetic only. The second checker was written in the same project and is not an external check. Specialists have not reviewed the proof.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [genus14-hurwitz-lambda1-dichotomy-v1.zip](genus14-hurwitz-lambda1-dichotomy-v1.zip) | 1,706,149 | `eb857def5946a869a7968fddf67314c0` |
| [genus14-hurwitz-lambda1-dichotomy.pdf](genus14-hurwitz-lambda1-dichotomy.pdf) | 156,139 | `53e4d926e01741d5798be7c19e12265f` |

## How to cite

```bibtex
@misc{pullagurla_genus14_hurwitz_lambda1_dichotomy,
  author       = {Pullagurla, Aditya Reddy},
  title        = {One genus-14 Hurwitz surface is a strict local maximum of the first Laplace eigenvalue on Teichmüller space 𝒯₁₄, and another is a saddle point (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24834842},
  url          = {https://doi.org/10.5281/zenodo.24834842}
}
```
