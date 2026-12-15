# Strict local optimality of the Grimmer–Shu–Wang stepsize schedules for gradient descent with N = 3, 4, 5 steps: a computer-assisted proof

**DOI:** [10.5281/zenodo.24586801](https://doi.org/10.5281/zenodo.24586801)  
**Zenodo record:** https://zenodo.org/records/24586801  
**Authors:** Pullagurla, Aditya Reddy  
**Published:** 2026-11-27  
**Version:** v1  
**License:** cc-by-4.0

The Zenodo record is the version of record; cite the DOI. Files here are byte-identical copies (MD5 checked against Zenodo).

## Files

- [gd-obsf-local-optimality-v1.zip](gd-obsf-local-optimality-v1.zip) (502,167 bytes, md5 `aa49e750001c931dde3b118412a44fbb`)
- [gd-obsf-local-optimality.pdf](gd-obsf-local-optimality.pdf) (145,862 bytes, md5 `e5ad2886f83ad52283e8dcb03593c51d`)

## Description

Gradient descent $x_{k+1}=x_k-h_k\nabla f(x_k)$ with $N$ steps on convex functions with $1$-Lipschitz gradient. For a stepsize schedule $h=(h_0,\dots,h_{N-1})$ let $\Phi_N(h)$ be the worst case of $(f(x_N)-f(x_\star))/\|x_0-x_\star\|^2$. Grimmer, Shu and Wang (arXiv:2410.16249) constructed the OBS-F schedules and conjectured that they minimise $\Phi_N$. This record studies the schedules with $N\le 5$.
Proved.
- Known rates, re-certified. For $N=1,2,3,5$ and for two schedules $h_A,h_B$ with $N=4$ (same rate), $\Phi_N(h)$ equals the rate of Grimmer–Shu–Wang, for example $C_3=(3-2\sqrt{2})/4$, $C_4\approx 0.0311697790$, $C_5\approx 0.0240706922$. These rates are theirs and are not new. Here they are checked in exact arithmetic over number fields; the upper bounds are also proved in Lean 4.
- New result (computer-assisted). The schedules with $N=3$, $N=4$ (both $h_A$ and $h_B$) and $N=5$ are strict local minimisers of $\Phi_N$: every schedule $h\ne h^*$ with $\|h-h^*\|_\infty\le\rho$ has $\Phi_N(h)>\Phi_N(h^*)$, where $\rho=1/256$ for $N=3$ and $\rho=1/512$ for $N=4,5$. The proof uses $32$ exact cone certificates, one for each coordinate-sign cone around each schedule, checked by two separately written exact-arithmetic programs, together with the interpolation theorem of Taylor, Hendrickx and Glineur (cited, not formalised). The paper proves that a cone certificate implies the bound on its cone. This part is not checked in Lean.
Evidence only, not a theorem. At $N=4$ a first-order computation and a numerical search suggest that one-dimensional functions alone do not make $h_A$ locally optimal. Two gaps remain: the slope is computed with a single multiplier vector while the one-dimensional multipliers are not unique, and the list of candidate one-dimensional worst cases is not verified to be complete.
Open. Global optimality is not proved for any $N$. For $N=4$ a certificate file excludes most of the nonnegative orthant by one-dimensional test functions; the region left is $2230$ boxes of side $1/8$ (total volume $1115/2048$) around $h_A$ and $h_B$, outside the two certified balls.
Files: the paper (PDF) and a zip with the LaTeX source, the four exact certificate files (JSON), two verifiers (Python 3 standard library; C++20) with a one-command run script, the Lean 4 sources (Lean 4.34.1, Mathlib pinned), and logs of a verification run and of the Lean build with axiom audit.
