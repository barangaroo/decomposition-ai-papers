# Only finitely many Stokes-wave instability bands have vanishing leading-order size at each finite depth: unconditional for algebraic e²ʰ, otherwise assuming Schanuel's conjecture

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-24 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25589909.svg)](https://doi.org/10.5281/zenodo.25589909)

- **Read:** [water-waves-finite-depth-exceptions.pdf](water-waves-finite-depth-exceptions.pdf) · [web page](https://decomposition.ai/papers/water-waves-finite-depth-exceptions/) · [Zenodo record](https://zenodo.org/records/25589909)
- **Cite:** [doi:10.5281/zenodo.25589909](https://doi.org/10.5281/zenodo.25589909) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Quantum Information and Physics · Mathematical Physics
- **Keywords:** water waves, Stokes waves, spectral instability, high-frequency isolas, finite depth, transcendence, Schanuel's conjecture, Gelfond-Schneider theorem

## Abstract

Small-amplitude Stokes waves of pure gravity on water of finite depth $h$ are spectrally unstable to longitudinal perturbations near infinitely many eigenvalue collisions indexed by an integer $p\ge2$. Berti, Corsi, Maspero and Ventura (arXiv:2405.05854) showed that the $p$-th unstable isola has horizontal semiaxis $|\beta_1^{(p)}(h)|\varepsilon^p+O(\varepsilon^{p+2})$, where $\beta_1^{(p)}$ is a nonzero analytic function of the depth; a depth with $\beta_1^{(p)}(h)=0$ is called degenerate for the order $p$: there the $p$-th instability band (isola) has vanishing leading-order size. We prove that if $e^{2h}$ is algebraic, only finitely many orders $p$ are degenerate at depth $h$ (Theorem A, unconditional). Conditionally on Schanuel's statement for three real numbers, only finitely many orders are degenerate at every depth $h>0$ (Theorem B); conditionally on it for two real numbers, none at all is degenerate at an algebraic depth (Proposition C). Consequences: at every depth covered by Theorem A or B, all sufficiently high isolas exist for small amplitude, and any prescribed number of them at once; and, conditionally also on arXiv:2612.24996v1, the exceptional set of wavenumbers in the arbitrary-amplitude instability theorem of Rodrigues, Sun and Yang is empty. Preprint, not peer reviewed.

**Conditional inputs.** Schanuel's conjecture is claimed to be proved in an unrefereed OpenAI preprint, "Schanuel's conjecture" (Theorem 1.1; edition dated 9 December 2026, added to github.com/openai/math on 12 December 2026). Corollary E also assumes results of the unrefereed preprint arXiv:2612.24996v1 (Rodrigues, Sun and Yang, 15 December 2026), including their choice of the discrete exceptional sets. The paper states each input exactly and labels every statement that uses one. Theorem A uses neither.

**Background.** Finiteness of degenerate depths for each fixed order was conjectured by Berti, Corsi, Maspero and Ventura (item 6(a) of arXiv:2405.05854; Conjecture 2.2 of arXiv:2501.01390, proved there for $p=2,3,4$) and is claimed for every $p$ in a 2026 preprint of Z. He. We do not claim that direction. We found no earlier statement of the fixed-depth results (arXiv, OpenAlex with citing works, a theorem-statement index, zbMATH Open, Zenodo, GitHub and the web; searched 24 December 2026; two arXiv queries failed and were repeated by hand). This is not a claim of priority.

**Method.** The coefficient is rewritten as a sum of $2\times2$ matrix products without interior square roots. Its expansion on an auxiliary branch of the collision curve shows that it is a nonzero element of a quadratic function field, so a cancellation forces the collision point and its exponential to be algebraic over $\mathbb Q(e^{2h})$. For algebraic $e^{2h}$, the Gelfond–Schneider theorem makes these points rational with bounded denominators, and an exponentially small nonzero algebraic integer gives a contradiction. In general, Schanuel's statement bounds the rational rank of the collision points by two, and saturation of real-analytic algebraic branches at three points forces three independent vectors into a plane.

**Verification.** Exact rational, symbolic and high-precision programs check the matrix form, the branch expansion and the identities used, and two independent programs (integer interval arithmetic, and ball arithmetic with recomputed Stokes coefficients) enclose 13 values of $\beta_1^{(p)}$ for $p\le4$, consistent with the zeros reported by Berti et al. A stress suite rejects seven mutated formulas, 26 damaged table entries and two perturbed cited coefficients, and every program refuses `python -O`. The infinite statements are written proofs.

**Scope and limits.** No finiteness of the whole degenerate set, no uniformity in the depth, and no statement about the isolas at degenerate pairs (item 6(b) of arXiv:2405.05854) is claimed. Nothing is formalized in a proof assistant. There has been no human peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [water-waves-finite-depth-exceptions.zip](water-waves-finite-depth-exceptions.zip) | 213,965 | `3484e60b303120ddceb33f341f41de8a` |
| [water-waves-finite-depth-exceptions.pdf](water-waves-finite-depth-exceptions.pdf) | 164,703 | `86aff58a06808eda7aa6285b44472430` |

## How to cite

```bibtex
@misc{pullagurla_water_waves_finite_depth_exceptions,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Only finitely many Stokes-wave instability bands have vanishing leading-order size at each finite depth: unconditional for algebraic e²ʰ, otherwise assuming Schanuel's conjecture},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25589909},
  url          = {https://doi.org/10.5281/zenodo.25589909}
}
```
