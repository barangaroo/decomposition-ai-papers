# Bolza surface: an independent proof of strict local maximality of λ₁ on genus-2 Teichmüller space (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829799.svg)](https://doi.org/10.5281/zenodo.24829799)

- **Read:** [bolza-lambda1-local-max.pdf](bolza-lambda1-local-max.pdf) · [web page](https://decomposition.ai/papers/bolza-lambda1-local-max/) · [Zenodo record](https://zenodo.org/records/24829799)
- **Cite:** [doi:10.5281/zenodo.24829799](https://doi.org/10.5281/zenodo.24829799) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Spectral Geometry
- **Keywords:** Bolza surface, first eigenvalue, Laplacian, Teichmüller space, hyperbolic surfaces, spectral geometry, interval arithmetic, computer-assisted proof, heat kernel

## Abstract

We give a computer-assisted proof, independent of the earlier one described below, that the Bolza surface $X_0$ is a strict local maximum of the first positive Laplace eigenvalue $\lambda_1$ on the Teichmüller space $\mathcal{T}_2$ of closed hyperbolic surfaces of genus 2: some neighbourhood $U$ of $X_0$ has $\lambda_1(X) < \lambda_1(X_0)$ for all $X \in U \setminus \{X_0\}$. On the way we certify $\lambda_1(X_0) \in [3.83756822, 3.8402063]$ with multiplicity 3 and $\lambda_2(X_0) \in [5.3507791, 5.3564236]$ with multiplicity 4. Preprint, not peer reviewed. 

**Background.** **The earlier computer-assisted proof of this theorem is due to G. Speagle**, in the software package bolzakit (version 0.3.1, 10 October 2026, MIT licence, github.com/speagleg/bolzakit); it is conditional on quoted inputs, has not been peer reviewed, and uses finite-element Rayleigh–Ritz and Lehmann–Goerisch eigenvalue bounds, a Selberg trace-formula count and a chart given by traces of group elements. Our proof was found and written without using bolzakit; its certificate and code were written independently, and it relies on neither bolzakit nor the results of Fortier Bourque–Petri or Strohmaier–Uski. We make no priority claim. Strohmaier and Uski (arXiv:1110.2150) computed $\lambda_1(X_0) \approx 3.8388872588$ and conjectured that $X_0$ maximises $\lambda_1$ in genus 2; Strohmaier (arXiv:1604.02722) states local maximality on numerical grounds. Kravchuk, Mazáč and Pal (arXiv:2111.12716v3, Theorem 1.1) proved $\lambda_1 < 3.8388976481$ in genus 2, which does not decide local or global maximality. Fortier Bourque and Petri (arXiv:2111.14699v4, Theorem 7.1) proved $m_1(X_0) = 3$. We searched arXiv, Zenodo, GitHub and the web on 4 December 2026 (bolzakit's repository metadata re-read on 5 December; search repeated on 6 December 2026) and found no proof other than bolzakit's; this is not a claim of priority. 

**Method.** The symmetry group splits $T_{X_0}\mathcal{T}_2 = Q_+ \oplus Q_- \cong T_{2g} \oplus T_{2u}$ under $O_h$, and the $\lambda_1$-eigenspace is of type $T_{1u}$. Local maximality follows from two certified inequalities: the first-order splitting constant on $Q_+$ satisfies $c_1 \in [1.99160371, 2.01000049]$, and the second-order trace on $Q_-$ satisfies $\alpha + \beta/3 \le -0.10943825$ (Ahlfors–Bers normalisation). The enclosures use quasimodes glued from local polynomial solutions, a heat-trace upper bound at $t = 7/20$ that needs only the systole (no closed geodesics are enumerated), a Bochner-type estimate for holomorphic quadratic differentials, a maximum-principle bound and an explicit variational trial function. A real-analytic Kato reduction in the conformal chart and a two-case argument finish the proof. The paper proves the supporting lemmas (heat-kernel bound and its monotonicity, isolation of the Weierstrass lifts, projection estimates, quadrature remainder). 

**Verification.** Algebraic steps are exact (SymPy over $\mathbb{Q}(i,\sqrt2,\sqrt3)$). Numerical steps use outward-rounded interval arithmetic: a pure-integer C certifier (128-bit fixed point, no floating point) and `mpmath.iv`. `PY=python3 bash verify/reproduce.sh` runs everything with 9 mutation tests (276 s wall clock on a shared Apple M5 Max, one thread). Two independently written scripts recheck the algebra, geometry and heat-trace bound with interval arithmetic and cross-check the 10 integrals by 45-digit Gauss–Legendre quadrature (not an interval method; this check uses the author's C binary, and both verifiers share the integrand formulas for $c_1$ and the second-order terms). A floating-point finite-element computation of the deformed surfaces, which uses neither the perturbation formulas nor the certifier, gives $\alpha+\beta/3 \approx -0.207$ and $c_1 \approx 2.001$; it is a sanity check, not part of the proof. The heat-kernel integral formula is cited (Grigor'yan–Noguchi); the analytic framework is proved in the paper, not by the code. 

**Scope and limits.** The neighbourhood $U$ is not explicit, and global maximality is open. Our enclosure of $\lambda_1(X_0)$ is wider than those of Strohmaier–Uski and bolzakit. An independent second read checked Lemmas 2.1–2.4 and §§3.4–3.6; no specialist in spectral geometry has read the paper. We did not check the bolzakit proof. Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [bolza-lambda1-local-max.pdf](bolza-lambda1-local-max.pdf) | 153,200 | `1384ee1f68f013dc53bd644a6924d2af` |
| [bolza-lambda1-local-max-v1.zip](bolza-lambda1-local-max-v1.zip) | 253,718 | `922407c61d37c7b6ed8a4a69044cb182` |

## How to cite

```bibtex
@misc{pullagurla_bolza_lambda1_local_max,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Bolza surface: an independent proof of strict local maximality of λ₁ on genus-2 Teichmüller space (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829799},
  url          = {https://doi.org/10.5281/zenodo.24829799}
}
```
