# Polynomial Prime Thresholds for Generalized Alon–Jaeger–Tarsi Matrix Choosability via Elimination of $N_k$-Type Sets

Preprint, not peer reviewed.  
Author: Aditya Reddy Pullagurla (`decomposition.ai`)  
Date: 2026-12-06

## Contents

- `paper.md` — Main manuscript containing Theorems 1–4, complete proofs, dated prior-work check, verification details, scope and limits, and references.
- `verify/verify_python.py` — Pure Python 3 standard-library exact verifier (`int` and `fractions.Fraction`).
- `verify/verify_cpp.cpp` — Standalone C++17 exact verifier (`__int128_t`), sharing no code with the Python verifier.
- `logs/verify_python.log` — Captured output from running `verify/verify_python.py`.
- `logs/verify_cpp.log` — Captured output from compiling and running `verify/verify_cpp.cpp`.
- `REFEREE.md` — Independent mathematical referee reports (Rounds 1–3).
- `SELF_CHECK.md` — Record of revisions, automated claim check, citation checks, and verification logs.

## Summary of Main Results

1. **Theorem 1 (Asymmetric elimination of $N_k(p)$):** For any prime $p$ and integers $k_1, k_2 \ge 1$ with $p \ge 2\max(k_1, k_2) + 1$ and $S_{k_1}(p) S_{k_2}(p) < p$, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ satisfies $\prod_{i=1}^n (1 - g^{e_i})^{k_1} \prod_{i=1}^n (1 - g^{a_i})^{k_2} \neq 0$ in $\mathbb{F}_p[\mathbb{F}_p^n]$ and is $(p - k_1, p - k_2)$-choosable. This removes the $N_k(p)$ factor from the condition $N_k(p) S_k(p) < p - 1$ of Nagy and Pach (J. Eur. Math. Soc., DOI: 10.4171/JEMS/1640, arXiv:2107.03956v1).
2. **Theorem 2 (Polynomial symmetric and near-quadratic asymmetric thresholds):**
   - For all $k \ge 1$ and primes $p \ge 85{,}000\, k^7 (k + 1)^2$, every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - k, p - k)$-choosable (improving the super-exponential threshold $p > k^{K k}$ with $K \ge 32$ in Nagy–Pach Theorem B to $O(k^9)$).
   - For all $k \ge 1$ and primes $p \ge \max(500,\, 36 k^2 \lfloor \log_2 p \rfloor^2)$ (in particular, all $p \ge 1{,}000\, k^2 (\lfloor \log_2(k + 1) \rfloor + 4)^2$), every $M \in \mathrm{GL}_n(\mathbb{F}_p)$ is $(p - 1, p - k)$-choosable.
3. **Theorem 3 ($N_k(p)$ lower bound and general $L$-level $S_k(p)$ construction):** $N_k(p) \ge \lceil \sqrt{p} \rceil$ for all $k \ge 2$ and primes $p \ge 2k + 1$; explicit centrally symmetric $L$-level $S_k$-type sets yield $S_k(p) \le \exp(3 \sqrt{\log p \cdot \log(4(k + 1))})$ for all $k \ge 1$ and primes $p \ge (4(k + 1))^9$.
4. **Theorem 4 (Classical $k_1 = k_2 = 1$ obstructions and energy identity):** Minimal-dimension mod-$p$ group-ring counterexamples satisfy $d_{\min}(K^\perp) \ge p$ (sharp at $p = 3$, tetracode) and any counterexample to $(p - 1, p - 1)$-choosability or the Alon–Jaeger–Tarsi conjecture satisfies $n \ge p - 1$; characteristic-2 parity equivalence in $\mathbb{F}_2[\mathbb{F}_p^n]$; and the exact MacWilliams unique-sum energy criterion $\mathbb{E}[E(S(\lambda), T(\mu)) / 4^n] = W_K(1/(p - 1)) = (4/p)^n W_{K^\perp}((p - 2)/(2(p - 1)))$.

## How to Verify

Tested on Apple M5 Max (macOS), Python 3.9.6, Apple clang 21.0.0:

```bash
python3 verify/verify_python.py
clang++ -O3 -std=c++17 -Wall -Wextra verify/verify_cpp.cpp -o verify/verify_cpp && ./verify/verify_cpp
```

### Expected Output and Runtimes

- `verify/verify_python.py` (~`0.05s`–`0.06s`): verifies 10 concrete $L$-level $S_k$-type sets (`|A| = 173, 395, 585, 557, 1309, 1179, 2915, 6501, 5433, 5231`), exact rational threshold inequalities for Theorem 2(a) (`max ub^2/p = 0.888269 < 1`) and Theorem 2(b) (`max S1*Sk/p = 0.596501 < 1`), direct finite group-ring non-vanishing at $(7,1,2), (7,2,2), (11,2,2)$ and vanishing at the $p = 3$ tetracode, Theorem 4 checks (tetracode $d_{\min} = 3$ with 8 nonempty multiplicities all equal to $2$, $\mathbb{F}_3$/$\mathbb{F}_5$ parity, MacWilliams exact value `41/32`), exhaustive square-plus-one prime checks ($S_1(5) > 2, S_1(17) > 4, S_1(37) > 6$), and mutation tests. Ends with `All assertions succeeded`.
- `verify/verify_cpp.cpp` (compiles with zero warnings; ~`0.00s`–`0.01s`): independently checks the same 10 concrete $S_k$-type sets with identical cardinalities, Theorem 2(a) (`k = 1..40`, `max ub^2/p = 0.889706 < 1`), Theorem 2(b) (`k = 1..5000`, `max S1*Sk/p = 0.596501 < 1`), group-ring non-vanishing and tetracode vanishing, all Theorem 4 algebraic checks, exhaustive square-plus-one prime checks, and mutation tests. Ends with `All C++17 assertions succeeded`.

**Scope of computational verification:** The verifiers check concrete finite instances, exact integer/rational threshold inequalities on the tested ranges of $k$, and explicit algebraic identities. They do not formally machine-check the general proofs of Theorems 1–4.

## AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
