# Bilinear Complexity of 6-Dimensional Division Algebras over $\mathbb{F}_3$: $R_{\mathbb{F}_3}(D) \ge 14$, $\mu_3(6) \in [14, 15]$, and $R_{\mathbb{F}_3}(C_7^\pm) \in [15, 16]$

Self-contained, triple-verified proof artifact establishing:
- **Theorem 1:** Every $6$-dimensional division algebra $D/\mathbb{F}_3$ (with no associativity, commutativity, or unit assumed — covering $\mathbb{F}_{3^6}$ and all $6\mathrm{D}$ semifields of order $729$) satisfies **$R_{\mathbb{F}_3}(D) \ge 14$**.
- **Corollary 1:** **$\mu_3(6) = R_{\mathbb{F}_3}(\mathbb{F}_{3^6}) \in [14, 15]$** (gap $1$; improves DLS `arXiv:2602.09577v1` `[12, 15]` and Zenodo `24528655` `[13, 15]`).
- **Corollary 2:** **$R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^7 - 1)) = R_{\mathbb{F}_3}(\mathbb{F}_3[x]/(x^7 + 1)) \in [15, 16]$** (gap $1$; improves Wang `arXiv:2603.07280v11` Tables 5 & 7 `[13, 16]` and Zenodo `24528655` `[14, 16]`).

## Triple Zero-Shared-Code Verification
1. **`verify/solve_f3_6_full_asym_lb14.cpp` (Verifier A, C++20, ~231 s on 4 threads):** Self-contained Golay LB-13 exclusion of $d^\perp=1$; exact 10-class classification of $[13,6,\ge 6]_3$ (`347,136` unpruned completions, 10/10 exact Orbit-Stabilizer mass identities); exact `235` 2-mode double cosets (`165,347,274` $S_{13}$ MI permutations); depth-13 Step-3 DFS + Weight-7 Cauchy–Binet sieve across `19,874` 3-mode triples / `81,403,904` projective sign scalings $\to$ **`0` 6D division algebras**.
2. **`verify/verify_f3_6_lb14_independent_b.cpp` (Verifier B1, C++20, zero shared code, ~55 s on 4 threads):** Independent plain-integer classification + exact 2-mode right-coset set intersection (`326,223` cosets $\to$ `20,036` hits $\to$ `14,682` `Stab`-orbits) + **direct $6\times 6$ $\mathbb{F}_3$ Gaussian elimination with NO Cauchy–Binet sieve** across `60,137,472` scalings $\to$ **`0` 6D division algebras**.
3. **`verify/verify_f3_6_lb14_py.py` (Verifier B2, pure Python 3 stdlib, ~11 s):** Independently checks the `[10,5,5]_3` positive control (`12/512` genuine 5D division algebras, `242/242` invertible slices, tamper rejected), Golay LB-13 (`144` cosets, `0` triples), 6-orbit `[13,6,\ge 6]_3` enumeration (`29,504` sols, `10` weight enumerators), all 9 exported $d^\perp \ge 2$ classes, and irreducibility of $\Phi_7(x)$ over $\mathbb{F}_3$.

## Reproducing Verification
```sh
sh verify/run_all.sh          # runs B2 (11s) + B1 (55s)
RUN_FULL_A=1 sh verify/run_all.sh   # also runs Verifier A (231s)
```
