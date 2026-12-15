# Upper bounds on the first Laplace eigenvalue of closed hyperbolic 3-manifolds (λ₁ < 46.992) and 3-orbifolds (λ₁ < 325.2), and bounds in terms of the first Betti number (computer-assisted)

**Aditya Reddy Pullagurla** ([ORCID 0009-0005-2870-4637](https://orcid.org/0009-0005-2870-4637)) · 2026-12-06 · version v1 · CC-BY-4.0

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24829795.svg)](https://doi.org/10.5281/zenodo.24829795)

- **Read:** [hyperbolic-3d-spectral-bounds.pdf](hyperbolic-3d-spectral-bounds.pdf) · [web page](https://decomposition.ai/papers/hyperbolic-3d-spectral-bounds/) · [Zenodo record](https://zenodo.org/records/24829795)
- **Cite:** [doi:10.5281/zenodo.24829795](https://doi.org/10.5281/zenodo.24829795) (the Zenodo record is the version of record)
- [Unpacked archive contents](contents/)
- **Field:** Analysis and Spectral Geometry · Spectral Geometry
- **Keywords:** spectral gap, Laplace-Beltrami operator, hyperbolic 3-manifolds, hyperbolic orbifolds, Selberg trace formula, conformal bootstrap, Betti number, computer-assisted proof, exact rational arithmetic

## Abstract

Let $\lambda_1(M)$ be the first positive eigenvalue of the Laplacian on functions. We prove: (A) $\lambda_1(M) < 5874/125 = 46.992$ for every closed oriented hyperbolic 3-manifold; (B) $\lambda_1(M) < 1626/5 = 325.2$ for every closed oriented hyperbolic 3-orbifold; (C) on a closed Riemannian $n$-manifold, or closed oriented hyperbolic $n$-orbifold, with Weitzenböck operator $\mathcal{R}_p \ge -K_p$ on $p$-forms and $b_p > \binom{n}{p}$, $\lambda_1 \le 2K_p b_p/(b_p - \binom{n}{p})$, strictly above an explicit threshold, so $\lambda_1 \le 4b_1/(b_1-3)$ for hyperbolic 3-orbifolds with $b_1 \ge 4$; (D) for closed oriented hyperbolic 3-orbifolds with $b_1 \ge b$, $b \in \{2,\dots,8,10\}$, the bounds $\lambda_1 < 18.816, 14.942, 12.489, 9.854, 7.990, 6.959, 6.305, 5.547$, which give $\lambda_1 < 4b_1/(b_1-3)$ for every $b_1 \ge 4$. A, B and D are computer-assisted; C is proved by hand. We also give the exact $O_h$ structure of the second-order perturbation of $\lambda_1$ at the genus-2 Bolza surface, with floating-point numerical observations (not proofs) of its constants. Preprint, not peer reviewed (doi:10.5281/zenodo.24829795). The interval-arithmetic proof of local maximality at the Bolza surface is in the companion record doi:10.5281/zenodo.24829799.

**Background.** The strongest earlier bounds we know are those of Bonifacio, Mazáč and Pal (arXiv:2308.11174v1, doi:10.1007/s00220-024-05222-0), namely $\lambda_1 < 193785/4096 \approx 47.3108$ for 3-manifolds (Theorem 1.2), $\lambda_1 < 400$ for 3-orbifolds (Theorem 7.3), and $\lambda_1 < 252549/8000 \approx 31.569$ for 3-orbifolds with $b_1 \ge 1$ (Theorem 1.1). We searched arXiv, OpenAlex (works citing that paper, partly), Zenodo and the web on 4 December 2026 and found no stronger or equal bound for A or B and no earlier statement of D; for C (for $n \ge 3$) we found no statement either, but the argument is elementary and the search was partial, so it may be known. This is not a claim of priority.

**Method.** A and B use the Selberg trace formula criterion of Bonifacio–Mazáč–Pal (Proposition 7.2) unchanged, with smaller Gaussian widths ($\omega = 1/6$ and $\omega = 1/24$ near the minimal volume) and a partition of the volume range $[V_{\min},\infty)$ into rational patches, each with its own functional; the minimal volumes come from Milley's theorem that the Weeks manifold is the smallest closed orientable hyperbolic 3-manifold (completing Gabai–Meyerhoff–Milley) and from Gehring–Martin and Marshall–Martin for orbifolds (as cited by Bonifacio–Mazáč–Pal). D applies their spectral identities (Theorem 4.12) to $b$ orthonormal harmonic 1-forms jointly; the paper derives the resulting singlet, symmetric-traceless and antisymmetric channel identities and their positivity in a lemma, following their suggestion in §8, with cutoff $N = 4$. C uses the functions $\langle\omega_a,\omega_{a'}\rangle$ of harmonic forms as test functions with the Bochner formula.

**Verification.** The certificates for A, B and D are checked in exact rational arithmetic (Python standard library; positivity on half-lines by Sturm sequences) by the author's verifier (`python3 verify/verify_all_theorems.py`, 23 s, 23 mutation tests) and by two independently written verifiers (115 s and 9 s, 59 mutation tests in total); the exact representation theory is checked twice in SymPy. Times are for one run on an Apple M5 Max, one thread, and depend on the machine; the SymPy checks need the `sympy` package. The code does not check the cited results of Bonifacio–Mazáč–Pal, the minimum-volume theorems, or the hand proof of C.

**Scope and limits.** D is certified only for $b \in \{2,\dots,8,10\}$; other $b_1 \ge 9$ use C. For $b_1 \ge 1$ we did not improve Theorem 1.1 of Bonifacio–Mazáč–Pal (arXiv:2308.11174v1). The minimum-volume papers were not read in full (cited as in Bonifacio–Mazáč–Pal). The Bolza-surface numbers in §5 are floating-point observations without error control. Nothing here concerns the global maximum of $\lambda_1$ in genus 2. Text and code were produced with substantial help from AI systems; the author directed the work.

## Files

Byte-identical to Zenodo (MD5 checked).

| File | Bytes | MD5 |
|---|---|---|
| [hyperbolic-3d-spectral-bounds-v1.zip](hyperbolic-3d-spectral-bounds-v1.zip) | 271,925 | `f049d61be63933077663387a55a2ebc9` |
| [hyperbolic-3d-spectral-bounds.pdf](hyperbolic-3d-spectral-bounds.pdf) | 123,605 | `fbbff1f81078ea95bc0b0e13c2302f94` |

## How to cite

```bibtex
@misc{pullagurla_hyperbolic_3d_spectral_bounds,
  author       = {Pullagurla, Aditya Reddy},
  title        = {Upper bounds on the first Laplace eigenvalue of closed hyperbolic 3-manifolds (λ₁ < 46.992) and 3-orbifolds (λ₁ < 325.2), and bounds in terms of the first Betti number (computer-assisted)},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {v1},
  doi          = {10.5281/zenodo.24829795},
  url          = {https://doi.org/10.5281/zenodo.24829795}
}
```
