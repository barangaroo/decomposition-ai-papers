# Discrete convexity of logistic matroid indirect utility and rank bounds for rounded matrices with modular errors

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-28 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25701269.svg)](https://doi.org/10.5281/zenodo.25701269)

- **Read:** [atg-economics.pdf](atg-economics.pdf) · [web page](https://decomposition.ai/papers/atg-economics/) · [Zenodo record](https://zenodo.org/records/25701269)
- **Cite:** [doi:10.5281/zenodo.25701269](https://doi.org/10.5281/zenodo.25701269) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Optimization and Machine Learning · Optimization & Dynamics
- **Keywords:** matroid demand, random utility, gross substitutes, L-natural convexity, perturbed utility, tensor rank, two-error rank, red-blue pebbling, coarse correlated equilibrium, communication complexity

## Abstract

We prove four groups of results about economic models. (1) For a buyer who chooses a basis of a matroid of goods under a rotationally invariant shock with standard logistic projections, duplicating a good as a parallel element with identical characteristics and surplus leaves expected welfare unchanged, welfare at zero surplus is $\ln 2$ times the mean width of a projected base polytope, and in one dimension welfare has a closed form along an upper convex hull. Aggregate indirect utility of any finite population is an $L^\natural$-convex function of prices; under a separation hypothesis on characteristics it is $C^1$, expected demand satisfies gross substitutes, and every relative-interior supply is the expected demand at some price. For unit demand, a perturbed-utility entropy lies between two multiples of a Gaussian hyperplane cut entropy, whose limit at uniform shares on the standard-basis simplex is $C_\infty\approx 2.26397985357628642$ while the perturbed-utility entropy diverges. Across matroidal demand families, the Fano and Vámos matroids witness two strict inclusions among three classes. (2) For integers $L\ge1$ and $M\ge2$, if $Y=Z+G+E$ with $Z\in L^{-1}\mathbb Z^{m\times n}$ of rank $R$, $G\in M\mathbb Z^{m\times n}$ and $E$ small in Frobenius norm, then $R$ is bounded below by singular values of $Y$. (3) Mixed derivatives of Bellman, Leontief, network and Gibbs computations contain matrix multiplication tensors, giving segment decompositions of fixed real executions in a red-blue pebble model under stated regularity conditions. (4) Near-efficient coarse correlated equilibria of a coordination game, and market-clearing verification rules with positive clearing completeness, have explicit lower bounds on their cosines with the consensus diagonal and the clearing indicator. Theorems 1D(2), 3B and 4B are conditional on stated outside hypotheses; Theorem 3B uses two separate sets of hypotheses for its $M^{-1/2}$ and $M^{-1/8}$ bounds, and the wire bounds of 4B hold unconditionally for a single branch with no broadcast. Preprint, not peer reviewed; the proofs were checked by independent AI referees and are not formalized in Lean.

**Background.** The conditional parts assume statements of the unrefereed preprint *Arithmetic tensor geometry* (OpenAI, repository openai/math, commit 25d68c07): Theorem B.1 and the color-block projection in the proof of Lemma B.2 for Theorem 1D(2), and Theorems 5.8 and 8.3 for Theorem 4B. In Theorem 3B the $M^{-1/2}$ bounds assume a lower bound on real asymptotic tensor rank (which would imply $\omega_{\mathbb R}\ge 9/4$) and the square-root bound of ZIB-IOL/lemmata, while the $M^{-1/8}$ bounds separately assume tripod estimates over algebraic closures of finite fields from the author's earlier preprint (doi:10.5281/zenodo.25643113). The minor grid in Theorem 2 is in Gao (arXiv:2612.36054v1); the option butterfly goes back to Breeden and Litzenberger (doi:10.1086/296025); on the option grid Nilsson's theorem gives the stronger bounds 257 and 356 in place of our 253 and 354. Searches on 27 December 2026 covered arXiv, OpenAlex (with Crossref and Semantic Scholar fallbacks), zbMATH Open, Zenodo, DataCite, GitHub and other indexes. A targeted search on 28 December 2026 of GitHub, Zenodo and Hexagon for extensions of Arithmetic tensor geometry found related two-error rank bounds, including a Walsh–Hadamard bound of Wu and Peng, but, within the works read, no treatment of logistic matroid demand, of the jet reductions of Theorem 3, or of the coordination and clearing bounds of Theorem 4. No priority is claimed.

**Method.** Theorem 1 uses the normal variance mixture representation of the logistic shock, the Lovász rank integral, Fenchel duality and convex order, and exact rank computations for exterior-power tensors. Theorem 2 combines the arithmetic minor divisibility with Eckart–Young, Cauchy interlacing and Mirsky's inequality. Theorem 3 uses real perturbations that stay in the constraint sets (for the resolvents, their cube vanishes in a truncated polynomial ring; for the Gibbs partition, a mixed third derivative is read off), and the segment method of the earlier preprint. Theorem 4 uses no-regret inequalities and a Fourier transform at each site.

**Verification.** From the extracted archive run `python3 verify/micro_test.py --verify-mutants --check-metrics` and the other commands in the README. Each finished in under 120 seconds on an Apple M5 Max. Three programs use only the Python standard library; the independent program also needs NumPy, SciPy, mpmath and SymPy. They check finite instances, mostly in exact arithmetic, and reject 14, 7 and 8 altered cases. Quadrature, numerical singular values, linear programming and BFGS are diagnostics.

**Scope and limits.** The general statements rest on proofs on paper. The finite programs do not test the outside hypotheses of Theorems 1D(2), 3B and 4B. The code is MIT licensed and the text CC BY 4.0. The AI checks are not peer review.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [atg-economics.zip](atg-economics.zip) | 518,716 | `587fe823b356e3b43c5474a5111930ab` |
| [atg-economics.pdf](atg-economics.pdf) | 371,615 | `32259e25a5ddcfc43edc189053d11ab0` |

## How to cite

```bibtex
@misc{pullagurla_atg_economics,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Discrete convexity of logistic matroid indirect utility and rank bounds for rounded matrices with modular errors},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.25701269},
  url          = {https://doi.org/10.5281/zenodo.25701269}
}
```
