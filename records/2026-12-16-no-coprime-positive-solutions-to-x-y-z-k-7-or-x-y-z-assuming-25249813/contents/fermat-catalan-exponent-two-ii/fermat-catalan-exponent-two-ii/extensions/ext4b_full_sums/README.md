# Exact Classification of Primitive $(2\text{-full}, 7\text{-full}, 7\text{-full})$ Sums (`extensions/ext4b_full_sums/`)

Clean-room, strictly exact 128-bit integer C++17 enumerator, brute-force Python cross-checker + mutation tester, and complete certification log proving that **no primitive sum $A + B = C$ (in any of the three orientations) exists with one $2$-full positive integer and two $7$-full positive integers below $2^{95}$**.

Combined with the baseline certified Theorem B cutoff for one $2$-full and two $7$-full integers ($M < 2^{94.9393} < 2^{95}$, recorded in `covers/certified_cutoffs.json` under `Theorem_B.jk_ge_7`, conditional on Hypothesis (H) of the paper (cited statements of two unrefereed OpenAI preprints of 14 December 2026)), this establishes an exact classification of integral Campana points on $(\mathbb{P}^1, \frac{1}{2}[0] + \frac{6}{7}[1] + \frac{6}{7}[\infty])$: **0 nontrivial primitive solutions**.

## Algorithm: Exact Dual-$(a^2, b^3)$ Decomposition + Montgomery DFS

Every $2$-full positive integer $z < L$ has a unique representation $z = a^2 b^3$ with $b \ge 1$ squarefree and $a \ge 1$. Choosing integer thresholds $(A_0, B_0)$ with $A_0^2 B_0^3 \ge L$ (verified at runtime in exact 256-bit arithmetic; mutation-tested in `crosscheck_full.py`), every $2$-full $z < L$ satisfies either $1 \le b \le B_0$ ($b$ squarefree) or $1 \le a \le A_0$.

For any primitive sum with two $r$-full terms $x, y \in F_r(L)$ ($\gcd(x, y) = 1$) and $m \mid (x \pm y)$ ($m = b^3$ or $m = a^2$), any prime $p \mid m$ dividing $x$ also divides $y$, contradicting $\gcd(x, y) = 1$; hence $\gcd(x, m) = 1$.

The search executes four exhaustive passes over $F_r(L)$ (generated uniquely via exact prime-power DFS):
1. **Pass 1 (small squarefree $1 \le b \le B_{\mathrm{small}}$)**: exact bucketing modulo $b^3 \cdot Q_{\mathrm{ex}}$ + QR-filtered exact 128-bit integer square test on $(x \pm y)/b^3$.
2. **Pass 2 (small $1 \le a \le A_{\mathrm{small}}$)**: exact bucketing modulo $a^2 \cdot Q_{\mathrm{ex}}$ + cubic-residue-filtered exact 128-bit integer cube test on $(x \pm y)/a^2$.
3. **Pass 3 (large squarefree $B_{\mathrm{small}} < b \le B_0$, $m = b^3 < 2^{62}$)**: exact 64-bit Montgomery DFS traversal of $F_r(L)$ (pruning entire subtrees at primes $p \mid m$), canonical negation-invariant key packing `(k_odd << e) | k_2 < m`, 7-bit register-blocked Bloom filter (0 false negatives), and full $k$-way chained open-addressing fallback verification on any Bloom hit, testing exact `is_square_u128((x +/- y) / b^3)` and `gcd(x, y) == 1`.
4. **Pass 4 (large $A_{\mathrm{small}} < a \le A_0$, $m = a^2 < 2^{62}$)**: identical exact Montgomery DFS + collision detection testing exact `is_cube_u128((x +/- y) / a^2)` and `gcd(x, y) == 1`.

Zero floating-point arithmetic is used anywhere.

## Certified Result: $(2\text{-full}, 7\text{-full}, 7\text{-full})$ below $2^{95}$

Recorded in `full_2_7_7_H95.log` (Apple M5 Max, 18 threads, `clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread`):
- Domain: all unordered pairs $\{x, y\} \subseteq F_7(2^{95})$ with $\gcd(x, y) = 1$ ($|F_7(2^{95})| = 358{,}436$, $64{,}238{,}362{,}366$ pairs; largest prime $p = 12{,}173$, $1{,}457$ primes), checking both $x + y < 2^{95}$ and $|x - y| > 0$ for $2$-fullness.
- Exact cover thresholds: $A_0 = 310{,}000$, $B_0 = 750{,}000$ ($A_0^2 B_0^3 = 4.0542 \times 10^{28} > 3.9614 \times 10^{28} = 2^{95}$), $A_{\mathrm{small}} = 20$, $B_{\mathrm{small}} = 8$.
- Pass 1 ($b \le 8$, 6 squarefree): $0$ hits ($11.060\text{ s}$).
- Pass 2 ($a \le 20$): $0$ hits ($158.521\text{ s}$).
- Pass 3 ($8 < b \le 750{,}000$, $455{,}936$ squarefree moduli): $56{,}745{,}300{,}250$ DFS nodes, $206{,}718{,}143$ collisions checked, $0$ hits ($498.328\text{ s}$).
- Pass 4 ($20 < a \le 310{,}000$, $309{,}980$ moduli): $24{,}586{,}770{,}766$ DFS nodes, $1{,}867{,}801{,}627$ collisions checked, $0$ hits ($256.097\text{ s}$).
- **Total: `0` primitive solutions (`924.041 s`).**

## Scaling Estimate for $(2\text{-full}, 6\text{-full}, 6\text{-full})$ below $2^{98}$

- Exact counts: $|F_6(2^{97})| = 1{,}685{,}317$, $|F_6(2^{98})| = 1{,}907{,}971$ (at exact Theorem B cutoff $2^{97.312}$, $|F_6| \approx 1.75 \times 10^6$, $\sim 1.53 \times 10^{12}$ pairs).
- Cover thresholds: $B_0 = 1{,}500{,}000$ ($912{,}000$ squarefree, $B_0^3 = 3.375 \times 10^{18} < 2^{62}$), $A_0 = 242{,}000$.
- Projected runtime with the current `full_2_r_r` binary: ~2.5–3 hours on 18 cores (reducible to ~60–90 minutes with SoA Pass 2 + direct compact hash on birthday-dense $a$).

## Independent Verification & Replay

```sh
shasum -a 256 -c SHA256SUMS
clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread full_2_r_r.cpp -o full_2_r_r
clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread full_2_r_r.cpp -o full_2_r_r_ubsan
./full_2_r_r_ubsan selftest
python3 crosscheck_full.py
./full_2_r_r search 7 95 310000 750000 20 8 18
```
