# Sharp reverse Minkowski inequality for the Gaussian mass of weakly stable lattices in dimensions n ≤ 12 (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24885570.svg)](https://doi.org/10.5281/zenodo.24885570)

- **Read:** [rsd-weak-stability-n12.pdf](rsd-weak-stability-n12.pdf) · [web page](https://decomposition.ai/papers/rsd-weak-stability-n12/) · [Zenodo record](https://zenodo.org/records/24885570)
- **Cite:** [doi:10.5281/zenodo.24885570](https://doi.org/10.5281/zenodo.24885570) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Geometry, Lattices and Coverings · Lattice Coverings
- **Keywords:** reverse Minkowski, Gaussian mass, stable lattices, theta function, computer-assisted proof, lattices

## Abstract

**Preprint, not peer reviewed; computer-assisted.** For every dimension $1\le n\le 12$, every full-rank lattice $L\subset\mathbb{R}^n$ with $\det(L')\ge 1$ for all nonzero sublattices $L'\subseteq L$, and every $t>0$, we prove $\Theta_L(t)=\sum_{v\in L}e^{-\pi t\|v\|^2}\le\Theta_{\mathbb{Z}^n}(t)$, with equality for some $t>0$ if and only if $L\cong\mathbb{Z}^n$. The reduction lemmas and Fourier identities are proved on paper; a finite domain of $406$ boxes is certified by exact rational identities. Three all-dimension companion statements (Theorems 2–4 in the paper) are proved on paper.

**Background.** Regev and Stephens-Davidowitz (Ann. of Math. 199 (2024); arXiv:1611.05979v6, Theorem 1.6 and the remark at the end of Section 7) proved this inequality for $n\le 4$, because their two regimes $t\ge (n+2)/(2\pi)$ and $t\le 2\pi/(n+2)$ overlap there; for $n\ge 5$ the window $t\in[1,(n+2)/(2\pi))$ (up to duality) was open. For integral unimodular lattices the inequality is known for ranks $n\le 32$ (Kominers, arXiv:2606.01347v1) with unrefereed Zenodo claims through rank $44$ (Uygun, doi:10.5281/zenodo.24602692). Searches of arXiv, OpenAlex (including works citing the key papers), Zenodo and the web dated 6 December 2026 found no earlier proof for general lattices with $n\ge 5$; this is not a claim of priority.

**Method.** We combine an $O(1)\times O(n-1)$ axisymmetric Poisson-summation criterion along a shortest vector with first and second variations, the $\mathrm{SL}_n(\mathbb{R})$ Laplacian, rank-2 stability, a dual-layer induction, and the boundary-splitting reduction of Regev and Stephens-Davidowitz; the stability-to-critical-point step uses the log-concave lattice lift of Letwin–Reis–Rothvoss (arXiv:2610.29238v2).

**Verification.** From the archive root, `python3 verify_axisym_proof.py --test-mutations` and `python3 verify_axisym_independent.py` (Python standard library, exact `Fraction` arithmetic) re-check all $406$ certificates in about $4$ s each on an Apple M5 Max (two implementations of the same checker, sharing one certificate format); the first also rejects its built-in mutations. Logs are in `logs/`.

**Scope and limits.** The result is for $n\le 12$ only; no general-$n$ proof is claimed. The verifiers check the finite box certificates; the reduction to those boxes is a paper proof, reviewed by one independent AI referee (REFEREE.md in the archive), not by a human referee. Journal versions of cited works were not read; theorem numbers are from the arXiv versions named. Floating-point numerical searches in the paper (no counterexample found for $n=5$–$16$) are evidence only. Prepared with substantial help from AI assistants (Claude, Anthropic); the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [rsd-weak-stability-n12.pdf](rsd-weak-stability-n12.pdf) | 199,133 | `5b61474ea2edc4e92aa6e2f849763950` |
| [rsd-weak-stability-n12-v1.zip](rsd-weak-stability-n12-v1.zip) | 1,503,564 | `dd3815d546eeae86517e85dcda6b44b9` |

## How to cite

```bibtex
@misc{pullagurla_rsd_weak_stability_n12,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Sharp reverse Minkowski inequality for the Gaussian mass of weakly stable lattices in dimensions n ≤ 12 (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24885570},
  url          = {https://doi.org/10.5281/zenodo.24885570}
}
```
