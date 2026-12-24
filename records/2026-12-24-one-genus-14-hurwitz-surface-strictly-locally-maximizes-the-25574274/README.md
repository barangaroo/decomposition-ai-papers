# One genus-14 Hurwitz surface strictly locally maximizes the first Laplace eigenvalue on Teichmüller space; another is a saddle point (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v2 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25574274.svg)](https://doi.org/10.5281/zenodo.25574274)

- **Read:** [genus14-hurwitz-lambda1-dichotomy-v2.pdf](genus14-hurwitz-lambda1-dichotomy-v2.pdf) · [web page](https://decomposition.ai/papers/genus14-hurwitz-lambda1-dichotomy/) · [Zenodo record](https://zenodo.org/records/25574274)
- **Cite:** [doi:10.5281/zenodo.25574274](https://doi.org/10.5281/zenodo.25574274) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Spectral Geometry
- **Keywords:** Hurwitz surfaces, Laplace eigenvalues, Teichmüller space, hyperbolic surfaces, representation theory, interval arithmetic, computer-assisted proof

## Abstract

We prove that the genus-14 Hurwitz surface $X^{(1)}$, the quotient of the hyperbolic plane by the principal congruence subgroup of the $(2,3,7)$ triangle group for the prime $(13,\eta-7)$ of $\mathbb{Z}[\eta]$, $\eta=2\cos(2\pi/7)$, is a strict local maximum of the first positive Laplace eigenvalue $\lambda_1$ on the Teichmüller space $\mathcal{T}_{14}$. The surface $X^{(3)}$ for the prime $(13,\eta-10)$ is neither a local maximum nor a local minimum: every neighbourhood contains surfaces with larger and with smaller $\lambda_1$. On the way we prove $\lambda_1(X^{(1)})\in[0.9097654,0.9106422]$ with multiplicity 12 and $\lambda_1(X^{(3)})\in[0.7467653,0.7473788]$ with multiplicity 7. The neighbourhood is not quantified, global maximality is not addressed, and the third genus-14 Hurwitz surface is not treated. Computer-assisted proof; preprint, not peer reviewed.

**Changes in version 2.** Version 1 (doi:10.5281/zenodo.24834842) had one gap in its certification: it treated closed-form representation matrices as exact representations, and for four representations of $\mathrm{PGL}_2(\mathbb{F}_{13})$ they are not (defects up to $7\times10^{-16}$, cause unknown). Its conclusions hold, but its printed constants were not certified as stated. Version 2 proves that every closed-form matrix used lies within $10^{-12}$ of an exact orthogonal representation (a stability lemma) and widens all intervals accordingly. The per-cell quadrature rule of version 1 had no written derivation; it is valid, and version 2 derives it. Version 2 itself uses a more conservative rule with an extra mixed-term enclosure. All constants were recomputed: for example $\lambda_1(X^{(1)})\in[0.9097654,0.9106422]$ (was $[0.9097659,0.9106417]$), cone slope $0.0057530$ (was $0.0057570$), $\tau_{12_3^+}\ge0.0015604$ (was $0.0015633$), and one quadratic-differential bound grew from $3.3789\times10^{-5}$ to $8.4462\times10^{-5}$. Version 2 also adds a figure, a comparison table, a self-test of the cell rule, a regression check of the printed constants, stress tests and a dated literature search, and shortens the title.

**Background.** For all closed hyperbolic surfaces of genus 14, Fortier Bourque and Petri (arXiv:2302.02540) prove $\lambda_1\le1.049217$ by linear programming and note that one triangle surface of genus 14 has multiplicity at least 12. Fortier Bourque, Gruda-Mediavilla, Petri and Pineault (arXiv:2312.03504) computed $\lambda_1$ and multiplicities of triangle surfaces numerically. Searches on 4 and 23 December 2026 (arXiv, OpenAlex, Semantic Scholar, TheoremSearch, zbMATH Open, Zenodo, GitHub and the web) found no earlier statement or proof of local maximality, or of its failure, for these surfaces, and no rigorous enclosure of their $\lambda_1$. This is not a claim of priority.

**Method.** First- and second-order perturbation theory of a multiple eigenvalue, organised by the representation theory of the isometry groups $\mathrm{PGL}_2(\mathbb{F}_{13})$ and $\mathrm{PSL}_2(\mathbb{F}_{13})\times C_2$. Eigenvalues and multiplicities are certified by glued equivariant quasimodes and a heat-trace bound; holomorphic quadratic differentials by a Bochner identity; the second-order terms by variational bounds. The idea of splitting eigenspaces into irreducible representations follows Fortier Bourque and Petri.

**Verification.** Run `PY=python3 bash verify/run_all.sh` and `cd verify && python3 stress.py` from the unpacked archive (clang with POSIX threads; Python 3 with NumPy, SymPy and mpmath). The numerical inequalities are certified by an integer-only C99 interval program and outward-rounded interval arithmetic in Python; the group theory is checked exactly. The recorded runs took 318 s and 25 s on an Apple M5 Max. The main verifier rejects 12 corrupted inputs and the stress file 7 mutations of the new safeguards. The second checker shares no code with the main verifier but covers only the algebra, systoles, group theory and heat-trace bounds; the quadratures rest on one implementation.

**Scope and limits.** The analytic framework (spectral and perturbation theory, the derivations of the cell rules, the stability and widening lemmas) is proved on paper and not formalised. The new parts of version 2 were checked by AI review only, not by an independent human referee. Some cited works were read only in part; the paper lists what was read. Text CC BY 4.0, code and data MIT. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [genus14-hurwitz-lambda1-dichotomy-v2.pdf](genus14-hurwitz-lambda1-dichotomy-v2.pdf) | 207,298 | `b8fdcd252f85e7baffd22b211be3f766` |
| [genus14-hurwitz-lambda1-dichotomy-v2.zip](genus14-hurwitz-lambda1-dichotomy-v2.zip) | 1,803,989 | `e2bb544819e871557e617c28013fd27f` |

## How to cite

```bibtex
@misc{pullagurla_genus14_hurwitz_lambda1_dichotomy,
  author       = {Pullagurla, Aditya Reddy},
  title        = {One genus-14 Hurwitz surface strictly locally maximizes the first Laplace eigenvalue on Teichmüller space; another is a saddle point (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v2},
  doi          = {10.5281/zenodo.25574274},
  url          = {https://doi.org/10.5281/zenodo.25574274}
}
```
