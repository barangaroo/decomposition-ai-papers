# Finite Enumeration and Algebraic Descents (`finite/`)

Clean-room, strictly exact 128-bit integer C++17 enumerators, algebraic descent proofs, independent brute-force Python cross-checks, and reproducible replay logs closing every locked single-exponential height cutoff in `covers/certified_cutoffs.json` for **Theorems A, B, and C**.

Zero floating-point arithmetic is used anywhere. Every square, cube, fourth-power, and higher-power test uses exact integer arithmetic (`unsigned __int128` / signed `__int128`, with 256-bit comparison helpers for $H > 126$) and exact integer verification. All three C++17 sources compile with zero warnings under `clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread` and pass all calibration self-tests under `-fsanitize=undefined,address`.

## Scope Closed by These Enumerations

- **Theorem A**: All primitive positive integer solutions to $\{2, 2r, k\}$ ($r \ge 3, k \ge 5$, all three orientations) — **0 solutions**, via algebraic descents (`DESCENTS.md`, Lemma D1 and Proposition D2(a),(b),(d)) to $b^k \pm a^k = 2 y^r$ over $\mathbb{Z}$ (Case A1) and $u\alpha^k - \bar{u}\bar{\alpha}^k = 2i y^r$ over $\mathbb{Z}[i]$ (Case A2).
- **Theorem B**: All primitive positive integer solutions to $\{2, j, k\}$ ($j, k \ge 6$, all three orientations) — **0 solutions**, closing $M = \max(x^2, y^j, z^k) < 2^{98}$ via direct quadratic-residue-bucketed search up to $M < 2^{100}$.
- **Theorem C**: All primitive positive integer solutions to $x^2 + y^3 = z^k$ and to signed $x^2 \pm y^3 = z^k$ with $|y^3| \le z^k$ and $z^k > 0$, for every integer $k \ge 13$ — **0 solutions** (both $x^2 + y^3 = z^k$ and signed $x^2 \pm y^3 = z^k$ with $|y^3| \le z^k$ have **0** primitive solutions for $k \ge 13$; the sole primitive solution found in the unconstrained finite superset $\max(x^2, y^3, z^k) < 2^H$ across all three orientations is $1^k + 2^3 = 3^2$, which has $y^3 = 8 > 1 = z^k$ and therefore lies outside $|y^3| \le z^k$).
  - **Signed $+1$-bit accounting**: For $x^2 + y^3 = z^k$ ($b = y^3/z^k \in (0, 1)$), $M = \max(x^2, y^3, z^k) = z^k < 2^{H_{\mathrm{pos}}(k)}$. For signed $x^2 - y^3 = z^k$ ($y, z > 0$, $b = -y^3/z^k \in [-1, 0)$ with $y^3 \le z^k$), `covers/certified_cutoffs.json` bounds $z^k < 2^{H_{\mathrm{sgn}}(k)}$, so $M = x^2 = z^k + y^3 < 2 z^k < 2^{H_{\mathrm{sgn}}(k) + 1}$. Every finite run below certifies a strict superset — all three orientations $\max(x^2, y^3, z^k) < 2^H$ with $H > H_{\mathrm{sgn}}(k) + 1$.

## Files

| File | Role |
|---|---|
| `fc_power_search.cpp` | Multi-threaded exact 128-bit enumerators: `p5_p5` ($j,k \ge 5$), `p6_p6` ($j,k \ge 6$), `p4_p5` ($j=4, k \ge 5$), `p3_pk` (6-prime CRT Mordell-curve siever), and `p3_pk_deep` (division-free 9-prime CRT Mordell-curve siever, $Q_9 = 32 \cdot 27 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 \cdot 19 \cdot 23 = 32{,}125{,}373{,}280$). |
| `fc_descent_search.cpp` | Algebraic-descent enumerators: `d24k` (all $(2, 4, k)$, $k \ge 5$, up to $H \le 240$) and `d23_2r` (all $(2, 3, 2r)$, $r \ge 4$, up to $H \le 120$). |
| `fc_p2_except_search.cpp` | Exact enumerators for Proposition D2: `two_yr` ($b^k \pm a^k = 2 y^r$, $1 \le a < b$ odd, $y$ odd, $k \ge 5, r \ge 3$), `two_yr_full` (strict pairs $1 \le U < V < 2^H$, $U \pm V = 2W$ in odd $4$-full/$3$-full integers, excluding the trivial $U=V=1$ case $1+1=2\cdot 1$), and `gauss_2iyr` ($x^2 + y^{2r} = z^k$, $r \ge 3, k \ge 5$ over $\mathbb{Z}[i]$ up to $|\alpha|^k < 2^{H_\alpha}$, $z^k < 2^{2 H_\alpha}$). |
| `DESCENTS.md` | Complete proofs of Lemmas D1, D3, D4 and Proposition D2 (including Paper 1 Corollary 7.3 eliminations and order-$2$-free reductions over $\mathbb{Z}$ and $\mathbb{Z}[i]$). |
| `crosscheck_small.py` | Independent zero-sieve brute-force Python cross-checker (with `python -O` refusal) verifying set cardinalities by inclusion–exclusion, raw and primitive hit counts, and tight odd-$H$ boundaries. |
| `replay.sh` | Clean-room build, UBSan+ASan self-test, Python cross-check, and byte-for-byte integer replay of every locked certification log. |
| `logs/*.log` | Recorded outputs for all locked certifications (checksummed in `SHA256SUMS`). |
| `SHA256SUMS` | SHA-256 digests of all source files, scripts, documentation, and certification logs. |

## Locked Certification Table (Apple M5 Max, 18 threads)

Every row strictly exceeds the corresponding certified bound in `covers/certified_cutoffs.json` (including the $+1$-bit margin $H_{\mathrm{sgn}} + 1$ for signed Theorem C):

| Theorem / Case | Certified Spectral Cutoff | Required $M$-Bound | Certified Run ($H$) | Log File | Work Checked | Time | Primitive Hits |
|---|---|---|---:|---|---|---:|---|
| **Thm A1**: $b^k \pm a^k = 2y^r$ ($a,b,y$ odd, $r\ge 3, k\ge 5$) | $H' < 68.534$ | $M' < 2^{69}$ | `two_yr 90` | `logs/thmA1_two_yr_H90.log` | $8.73 \times 10^9$ pairs | $10.72\text{ s}$ | **0** |
| **Thm A2**: $x^2 + y^{2r} = z^k$ ($\mathbb{Z}[i]$, $r\ge 3, k\ge 5$) | $H_\alpha < 46.883$ | $|\alpha|^k < 2^{47}$ ($z^k < 2^{94}$) | `gauss_2iyr 80 5` (and `50 5`) | `logs/thmA2_gauss_H80.log` (`H50`) | $7.02 \times 10^8$ $\mathbb{Z}[i]$ pts | $3.29\text{ s}$ ($0.009\text{ s}$) | **0** |
| **Thm B**: all $\{2, j, k\}$ ($j, k \ge 6$, all 3 orientations) | $H < 97.311$ | $M < 2^{98}$ | `p6_p6 100` (and `99`) | `logs/thmB_p6_p6_H100.log` (`H99`) | $8.97 \times 10^9$ pairs | $0.34\text{ s}$ ($0.28\text{ s}$) | **0** |
| **Thm C** ($k = 14, 16, 18$ even) | $H_{\mathrm{sgn}} < 106.690$ | $M < 2^{107.690}$ | `d23_2r 108` | `logs/thmC_d23_2r_H108.log` | $2.41 \times 10^{10}$ pairs | $4.62\text{ s}$ | Only $2r = 8$ ($1^8{+}2^3{=}3^2$, $33^8{+}\dots$, $43^8{+}\dots$); **0** non-Catalan for $2r \ge 10$ |
| **Thm C** ($k \ge 19$) | $H_{\mathrm{sgn}} < 90.568$ | $M < 2^{91.568}$ | `p3_pk_deep 92 19 91` | `logs/thmC_kge19_H92.log` | $7.81 \times 10^{11}$ eff. pairs | $1.69\text{ s}$ | Only $1^k + 2^3 = 3^2$ |
| **Thm C** ($k = 17$) | $H_{\mathrm{sgn}} < 94.902$ | $M < 2^{95.902}$ | `p3_pk_deep 96 17 17` | `logs/thmC_k17_H96.log` | $4.23 \times 10^{11}$ eff. pairs | $0.39\text{ s}$ | Only $1^{17} + 2^3 = 3^2$ |
| **Thm C** ($k = 15$) | $H_{\mathrm{sgn}} < 101.663$ | $M < 2^{102.663}$ | `p3_pk_deep 103 15 15` | `logs/thmC_k15_H103.log` | $4.95 \times 10^{12}$ eff. pairs | $3.67\text{ s}$ | Only $1^{15} + 2^3 = 3^2$ |
| **Thm C** ($k = 13$) | $H_{\mathrm{sgn}} < 113.664$ | $M < 2^{114.664}$ | `p3_pk_deep 115 13 13` | `logs/thmC_k13_H115.log` | $3.13 \times 10^{14}$ eff. pairs | $57.16\text{ s}$ | Only $1^{13} + 2^3 = 3^2$ |

*(Note: `logs/` also preserves earlier intermediate runs at $H = 90, 91$ for $k \ge 19$, $H = 95$ for $k = 17$, $H = 101, 102$ for $k = 15$, and $H = 112, 113, 114$ for $k = 13$, all yielding only $1^k + 2^3 = 3^2$.)*

### Additional Measured Calibration / Reference Runs

- `p5_p5` ($j,k \ge 5$): $H = 90$ ($4.69 \times 10^{10}$ pairs, $2.00\text{ s}$, $0$ hits).
- `d24k` (all $(2, 4, k)$, $k \ge 5$): $H = 160$ ($7.02 \times 10^8$ $\mathbb{Z}[i]$ pts + $2.07 \times 10^9$ pairs, $8.04\text{ s}$, exact $2$ known hits $2^5+7^2=3^4$ and $3^5+11^4=122^2$).
- `two_yr_full` ($1 \le U < V < 2^{65}$, $U \pm V = 2W$ odd $4$-full outside $3$ / odd $3$-full): $H = 65$ ($1.77 \times 10^{10}$ pairs, $8.93\text{ s}$, $0$ primitive hits).

## Replay and Checksum Verification

From `finite/`:

```sh
shasum -a 256 -c SHA256SUMS
bash replay.sh all
```

(`bash replay.sh fast` skips only the ~57 s `k = 13, H = 115` run and finishes in ~18 s.)
