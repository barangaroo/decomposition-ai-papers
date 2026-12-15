# Exact Classification of All Primitive $\{2, 5, k\}$ Sums for $k \ge 7$ (`extensions/ext2_25k/`)

Clean-room, strictly exact 128-bit/256-bit integer C++17 CRT siever (`fc_25k_sieve.cpp`), independent brute-force Python cross-checker (`crosscheck_25k.py`), and complete certification log (`fc_25k_exact.log`) proving that **no primitive positive integer solution exists to any of the three $\{2, 5, k\}$ orientations**
$$(\text{O1})\;\; x^2 + y^5 = z^k, \qquad (\text{O2})\;\; x^2 + z^k = y^5, \qquad (\text{O3})\;\; y^5 + z^k = x^2$$
with $x, y, z \ge 1$, $\gcd(x, y, z) = 1$, and **any integer exponent $k \ge 7$ (odd or even)** below the interval-certified cutoffs in `extensions/covers_ext/certified_ext.json` (`Target_2_25k`):
- $k \ge 11$: $M < 2^{88.3104} < 2^{89}$,
- $k \in \{9, 10\}$: $M < 2^{96.2074} < 2^{97}$,
- $k \in \{7, 8\}$: $M < 2^{124.9523} < 2^{125}$.

Combined with the $D_2 + F_{12}$ height cutoffs in `extensions/covers_ext/certified_ext.json` (conditional on Hypothesis (H) of the paper (cited statements of two unrefereed OpenAI preprints of 14 December 2026)), this establishes an exact classification of all primitive positive integer solutions to $\{2, 5, k\}$ across **all** $k \ge 7$ and **all three** orientations: **0 solutions**.

## Completeness Over All $k \ge 7$

- **$z = 1$**: since $1^k = 1$ is independent of $k$, orientation (O1) $x^2 + y^5 = 1$ has no $x, y \ge 1$ solutions, while (O2) $x^2 + 1 = y^5$ and (O3) $y^5 + 1 = x^2$ are checked explicitly for all $y^5 < 2^{125}$ ($y \le 33{,}554{,}431$) in `single 7 125` (and also below $2^{89}$ in `sweep 11 0 89`).
- **$z \ge 2$**: for $k \ge 89$, $z^k \ge 2^{89} > 2^{88.3104}$, so no solutions exist above $k = 88$. Every integer $7 \le k \le 88$ is covered by one of the four certified runs below.
- **$y = 1$**: included in all three orientation intervals ($y \ge 1$ for O1/O3, $y > z^{k/5}$ for O2).

## Algorithm

For each fixed $z$ and each of the three orientations, `fc_25k_sieve.cpp` sieves $y$ over the exact valid interval using:
1. **Adaptive division-free CRT**: moduli $Q_4 = 32 \cdot 9 \cdot 5 \cdot 11 = 15{,}840$, $Q_5 = Q_4 \cdot 31 = 491{,}040$, and $Q_6 = Q_5 \cdot 7 = 3{,}437{,}280$ (exploiting $11, 31 \equiv 1 \pmod 5$ for strong 5th-power pruning), enforcing $\gcd(y, z, p) = 1$ at every prime $p \mid Q_L$.
2. **L1-resident incremental secondary QR filters**: $S_1 = 17 \cdot 41$ (697 bytes) and $S_2 = 19 \cdot 61$ (1,159 bytes) maintained incrementally without divisions, plus lazy checks mod $S_3 = 23 \cdot 29$, $S_4 = 37 \cdot 43$, $S_5 = 47 \cdot 53$, $S_6 = 59$.
3. **Exact integer square test**: 8-prime QR pre-filter (`67..101`) followed by exact `unsigned __int128` (for $H \le 127$) or exact 256-bit (`u256`) Newton `isqrt` and exact `gcd(y, z) == 1`. Zero floating-point arithmetic is used anywhere.

## Certified Runs (`fc_25k_exact.log`, 18 threads, M5 Max)

`clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread`:

| Command | Covered cutoff in `certified_ext.json` | $z$ values | Effective pairs | CRT steps | Exact tests | Solutions | Wall time |
|---|---|---:|---:|---:|---:|---:|---:|
| `sweep 11 0 89 18` | `k_ge_11` ($H \le 88.3104 < 89$) | $1{,}066$ | $4.819 \times 10^8$ | $1.233 \times 10^7$ | $9{,}045$ | **$0$** | $0.017\text{ s}$ |
| `sweep 9 10 97 18` | `k_ge_9` ($H \le 96.2074 < 97$) | $2{,}585$ | $3.526 \times 10^9$ | $5.281 \times 10^7$ | $51{,}195$ | **$0$** | $0.025\text{ s}$ |
| `single 8 125 18` | `k_ge_7` ($H \le 124.9523 < 125$) | $50{,}535$ | $3.336 \times 10^{12}$ | $3.292 \times 10^{10}$ | $2.238 \times 10^7$ | **$0$** | $5.734\text{ s}$ |
| `single 7 125 18` | `k_ge_7` ($H \le 124.9523 < 125$) | $237{,}430$ | $1.564 \times 10^{13}$ | $9.429 \times 10^{10}$ | $6.413 \times 10^7$ | **$0$** | $22.210\text{ s}$ |
| **Total** | **All $k \ge 7$, all 3 orientations** | **$291{,}616$** | **$1.898 \times 10^{13}$** | **$1.273 \times 10^{11}$** | **$8.657 \times 10^7$** | **$0$** | **$27.986\text{ s}$** |

## Verification & Self-Tests

- Compiles with `-Wall -Wextra -Werror` and passes UBSan+ASan (`-fsanitize=undefined,address`) `selftest` (catching all three orientations: $7^2 + 2^5 = 3^4$ [O1], $38^2 + 41^2 = 5^5$ [O2], $3^5 + 11^4 = 122^2$ [O3], $1^5 + 2^3 = 3^2$ [O3, $y=1$], plus $>128$-bit `u256` square test and $k = 7, H = 45$).
- `python3 crosscheck_25k.py` (refuses `python -O`) verifies exact brute-force Python match (both `eff_pairs` and solution set) on $k = 2$ ($H = 13$, 4 hits), $k = 3$ ($H = 15$, 2 hits), $k = 4$ ($H = 17$, 2 hits), $k = 6$ ($H = 24$, 0 hits), $k = 7$ ($H = 30$, 0 hits), $k = 9$ ($H = 32$, 0 hits), sweep $k \in [7, 29], H = 30$, and nonzero exit under `python3 -O`.

## Replay Commands

```bash
clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread fc_25k_sieve.cpp -o fc_25k_sieve
clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread fc_25k_sieve.cpp -o fc_25k_sieve_ubsan
./fc_25k_sieve_ubsan selftest
python3 crosscheck_25k.py
./fc_25k_sieve sweep 11 0 89 18
./fc_25k_sieve sweep 9 10 97 18
./fc_25k_sieve single 8 125 18
./fc_25k_sieve single 7 125 18
shasum -a 256 -c SHA256SUMS
```
