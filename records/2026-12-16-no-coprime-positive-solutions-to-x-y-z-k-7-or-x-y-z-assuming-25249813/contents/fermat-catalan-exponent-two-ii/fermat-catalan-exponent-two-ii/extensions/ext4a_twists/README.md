# Exact Classification of Coprime $x^2 \pm 2^a 3^b = z^k$ ($2^a 3^b \le z^k$) (`extensions/ext4a_twists/`)

> **Not part of the paper's results.** These computations are kept because `replay.sh` exercises them. For $x^2 - 2 = z^k$, D. Lombardo (arXiv:2609.23899v2, abstract) determines all solutions unconditionally for every odd prime exponent, and the abstract also states a complete solution of $y^2 - 3 = x^p$; the conditional statements below are not needed for these equations.


Clean-room, strictly exact 256-bit integer C++17 enumerator (`twists_23_search.cpp`), independent brute-force Python cross-checker (`crosscheck_twists.py`), and complete certification log (`twists_23_exact.log`) proving that **no coprime positive integer solution exists to either**
$$x^2 - 2^a 3^b = z^k \qquad \text{or} \qquad x^2 + 2^a 3^b = z^k$$
with $x, z \ge 1$, $a, b \ge 0$, $\gcd(2^a 3^b, z) = 1$, and $2^a 3^b \le z^k$ across the certified height regimes of `extensions/covers_ext/certified_ext.json` (`Target_4a_twists`):

1. **General $\{2, 3\}$-smooth twists (`minus_LN`, all $a, b \ge 0$) for all $k \ge 13$:** certified cutoff $H_{\mathrm{sgn}} \le 176.1066 < 177$ ($z \le 11{,}966$), strictly covered by `scan both 13 0 177` (**0 solutions**).
2. **Pure power-of-$2$ twists (`minus_2pow`, $b = 0$, $x^2 \pm 2^a = z^k$, including $x^2 - 2 = z^k$) for all $k \ge 11$:** certified cutoff $H_{\mathrm{sgn}} \le 167.8668 < 168$ ($z \le 39{,}255$), strictly covered by `scan both 11 0 168` (**0 solutions**; in fact checked for all $a, b \ge 0$ below $2^{168}$).

Combined with the interval-certified cutoffs in `extensions/covers_ext/certified_ext.json` (conditional on Hypothesis (H) of the paper (cited statements of two unrefereed OpenAI preprints of 14 December 2026)), this establishes exact determinations:
- **0 coprime solutions** to $x^2 - 2^a 3^b = z^k$ ($2^a 3^b \le z^k$, $a, b \ge 0$) for **all** $k \ge 13$;
- **0 coprime solutions** to $x^2 - 2^a = z^k$ ($2^a \le z^k$, $a \ge 0$) for **all** $k \ge 11$.

## Scope & Completeness

- **$z = 1$**: $2^a 3^b \le 1^k = 1$ forces $a = b = 0$, reducing to $x^2 = 2$ (minus sign, no integer solution) or $x^2 = 0$ (plus sign, no $x \ge 1$ solution) for every $k \ge 11$. Checked explicitly in code.
- **$z \ge 2$**: $2^k \le z^k < 2^H$ forces $k \le H - 1$ ($13 \le k \le 176$ for $H = 177$; $11 \le k \le 167$ for $H = 168$; $13 \le k \le 136$ for $H = 137$).
- **Arithmetic**: exact 256-bit unsigned integer (`u256`, zero floating-point), with exact quadratic-residue pre-filter (mod $64, 63, 65, 11, 17, 19, 23, 29, 31$) followed by exact Newton integer square root (`is_square_u256`).

## Certified Runs (`twists_23_exact.log`)

Apple M5 Max, `clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread`:

| Command | Covered cutoff in `certified_ext.json` | $\max z$ | $(k, z)$ checked | Triples tested | Solutions | Wall time |
|---|---|---:|---:|---:|---:|---:|
| `scan both 13 0 137` | `minus_2pow["13"]` ($H_{\mathrm{sgn}} \le 136.22$, $z \le 1426$) | $1{,}487$ | $4{,}842$ | $7{,}112{,}217$ | **$0$** | $0.180\text{ s}$ |
| `scan both 11 0 168` | `minus_2pow["11"]` ($H_{\mathrm{sgn}} \le 167.87$, $z \le 39255$) | $39{,}586$ | $75{,}806$ | $189{,}670{,}937$ | **$0$** | $4.982\text{ s}$ |
| `scan both 13 0 177` | `minus_LN["13"]` ($H_{\mathrm{sgn}} \le 176.11$, $z \le 11966$) | $12{,}549$ | $30{,}288$ | $81{,}060{,}943$ | **$0$** | $2.240\text{ s}$ |

## Verification & Self-Tests

- Compiles with `-Wall -Wextra -Werror` and passes UBSan+ASan (`-fsanitize=undefined,address`) `selftest` (180-bit `u256` square/non-square checks plus exact calibration hits in both signs: $3^2 - 1 = 2^3$, $5^2 - 3^2 = 2^4$, $5^2 + 2 = 3^3$, $7^2 + 2^5 = 3^4$, $11^2 + 2^2 = 5^3$).
- `python3 crosscheck_twists.py` (refuses `python -O`) verifies exact brute-force Python match on `minus` ($k \in [3, 18], H = 18$, 11 hits), `plus` ($k \in [3, 18], H = 18$, 11 hits), `both` ($k \ge 3, H = 18$, 22 hits), and `both` ($k \ge 13, H = 50$, 0 hits), plus nonzero exit under `python3 -O`.

## Feasibility Note on Full $\{2, 3\}$-Twisted $(2, 3, k)$

For $u x^2 \pm v y^3 = z^k$ ($|v y^3| \le z^k$) with squares absorbed into $x^2$ ($u \in \{1, 2, 3, 6\}$) and cubes absorbed into $y^3$ ($v \in \{1, 2, 4, 3, 6, 12, 9, 18, 36\}$), at $k \ge 19$ (`H_sgn <= 140.89`, $z \le 170$), $\sum_{z=1}^{170} z^{19/3} \approx 3.1 \times 10^{15}$ per $(u, v, \pm)$ family; across the twisted families this requires a dedicated multi-hour CRT sieve and is left at the explicit single-exponential height cutoffs in `certified_ext.json`.

## Replay Commands

```bash
clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread twists_23_search.cpp -o twists_23_search
clang++ -std=c++17 -O2 -g -fsanitize=undefined,address -Wall -Wextra -Werror -pthread twists_23_search.cpp -o twists_23_search_ubsan
./twists_23_search_ubsan selftest
python3 crosscheck_twists.py
./twists_23_search scan both 13 0 137
./twists_23_search scan both 11 0 168
./twists_23_search scan both 13 0 177
shasum -a 256 -c SHA256SUMS
```
