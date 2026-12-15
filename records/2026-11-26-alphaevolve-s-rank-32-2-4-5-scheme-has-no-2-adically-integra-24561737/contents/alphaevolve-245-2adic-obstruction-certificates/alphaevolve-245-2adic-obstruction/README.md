# Intrinsic 2-Adic Non-Integrality of AlphaEvolve's $\langle 2,4,5\rangle:32$ Matrix Multiplication Scheme

Self-contained dual-verified proof artifact establishing that AlphaEvolve's rank-32 decomposition of $2\times 4$ by $4\times 5$ matrix multiplication over $\frac{1}{2}\mathbb{Z}$ is **intrinsically non-integral at the prime $2$**: no scheme in its entire de Groote orbit (arbitrary $\mathrm{GL}_2(K)\times\mathrm{GL}_4(K)\times\mathrm{GL}_5(K)$ change of basis, arbitrary per-term diagonal scaling $\alpha_r\beta_r\gamma_r = 1$, term permutation, and transpose) over **any** algebraic extension $K/\mathbb{Q}_2$ has entries in $\mathcal{O}_K$.

## Prior work
Moran, Schwartz and Yuan (arXiv:2602.13171, February 2026) introduced trace invariants of this kind and state that a rank-32 $\langle 2,4,5\rangle$ scheme over $\mathbb{Z}[1/2]$ has no integer equivalent. The main conclusion here should be credited to them. This package is an independent exact verification for the scheme published by AlphaEvolve, stated for every extension of $\mathbb{Q}_2$ and using crossed two-term invariants, with two verifiers that share no code.

## Theorem Witness
Using the de Groote and scaling-invariant 2-term trace
$$I(r,s) = \operatorname{tr}(U_r V_r W_s U_s V_s W_r),$$
exact computation on `data/alphaevolve_245_exact.json` yields **80** unordered pairs $\{r,s\}$ with $v_2(I(r,s)) < 0$ (**16** with $v_2 = -2$, **64** with $v_2 = -1$), beginning with $I(0,11) = 1/4$ ($v_2 = -2$).

## Reproducing Verification
Requires only Python 3 (standard library) and a C++20 compiler:

```sh
sh verify/run_all.sh
```

Both independent zero-shared-code verifiers check all 1,600 Brent equations exactly, compute all $\binom{32}{2}=496$ balanced trace invariants exactly, execute positive controls (Strassen $\langle 2,2,2\rangle:7$ over $\mathbb{Z}$ and explicit non-unimodular rational de Groote invariance), and run tamper tests (`+1/2` perturbation catches 24 Brent errors).
