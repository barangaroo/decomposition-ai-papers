# Exact Classification of Positive Primitive $x^2 + y^3 = z^{11}$ (`extensions/ext1_k11/`)

Clean-room, strictly exact 256-bit integer C++17 Mordell-curve CRT siever (`k11_sieve.cpp`), brute-force Python cross-checker (`crosscheck_k11.py`), reproducible replay script (`replay.sh`), benchmark log (`k11_bench.log`), and complete 5-chunk certification logs (`logs/chunk1_1_2000.log` through `logs/chunk5_4681_5055.log`) proving that **no positive primitive integer solution exists to**
$$x^2 + y^3 = z^{11}, \qquad x, y, z \in \mathbb{Z}_{>0}, \quad \gcd(x, y, z) = 1, \quad 1 \le z \le 5055.$$

Combined with the interval-certified cutoff in `extensions/covers_ext/certified_ext.json` (`Target_1_k11`: $H_{\mathrm{pos}}(11) \le 135.333135 \implies z \le 5053$, since $11\log_2(5053) \approx 135.3322 < 135.3331 < 135.3353 \approx 11\log_2(5054)$, conditional on Hypothesis (H) of the paper (cited statements of two unrefereed OpenAI preprints of 14 December 2026)), this establishes an exact determination of all positive primitive integer solutions to $x^2 + y^3 = z^{11}$: **0 solutions**.

## Environment Assessment

Installed CAS tools check on this host (Apple M5 Max, 18 cores, 128 GB RAM, Apple clang 21.0.0):
- `gp`, `pari`, `sage`, `magma`, `flint`: **not installed**.
- Available exact toolchain: `clang++` (C++17 with `-O3 -mcpu=native -Wall -Wextra -Werror -pthread`, plus `-fsanitize=undefined,address`) and `python3` (`sympy`, `mpmath`, `numpy`, `scipy`).

## Why 256-Bit Arithmetic Is Required

For $k = 11$, $3183^{11} < 2^{128} < 3184^{11}$, while the tightened Ext 1 cutoff reaches $z \le 5053$ ($5053^{11} \approx 2^{135.33}$, 136 bits; scanned through $z \le 5055$). Native 128-bit arithmetic overflows at $z = 3184$; `k11_sieve.cpp` therefore uses exact 256-bit unsigned arithmetic (`u256`, 4 $\times$ `u64` limbs) for all $z^k$, $y^3$, $z^k - y^3$, and exact Newton integer square-root checks, with zero floating-point arithmetic anywhere.

## Algorithm

For each fixed $z$, `k11_sieve.cpp` enumerates all $1 \le y \le \lfloor (z^k - 1)^{1/3} \rfloor$ satisfying $x^2 \equiv z^k - y^3 \pmod{Q_L}$ and $\gcd(y, z, p) = 1$ for every prime $p \mid Q_L$:
1. **Adaptive division-free CRT**: uses moduli $Q_5 = 665{,}280$, $Q_7 = 147{,}026{,}880$, $Q_9 = 64{,}250{,}746{,}560$, $Q_{10} = 1{,}863{,}271{,}650{,}240$ (covering $64, 27, 5, 7, 11, 13, 17, 19, 23, 29$), and $Q_{11} = 57{,}761{,}421{,}157{,}440$ (adding $31$). The last three CRT levels execute in a flat non-recursive 3-deep loop; the prefix is sharded across threads when the batch size is small.
2. **L1-resident incremental secondary QR filters**: $S_1 = 37 \cdot 41$ (1,517 bytes) and $S_2 = 43 \cdot 47$ (2,021 bytes) are maintained incrementally with zero divisions in the hot loop, followed by lazy checks modulo $S_3 = 53 \cdot 59$, $S_4 = 61 \cdot 67$, $S_5 = 71 \cdot 73$, $S_6 = 79 \cdot 83$.
3. **Exact 256-bit square test**: candidates passing $Q_L$ and $S_1 \dots S_6$ pass an exact 12-prime quadratic-residue pre-filter (`mod_const` on primes $89 \dots 149$, rejecting all but a $2^{-12}$ fraction of non-squares with zero false negatives), followed by exact `is_square_u128_fast` (for $z^k - y^3 < 2^{128}$) or exact 256-bit Newton `isqrt` (`is_square_u256`) and exact `gcd(y, z) == 1`.

## Complete Certified Sweep ($1 \le z \le 5055$, 16 threads, M5 Max)

Executed via `replay.sh full 16` (`clang++ -std=c++17 -O3 -mcpu=native -Wall -Wextra -Werror -pthread`), producing five contiguous non-overlapping chunk logs under `logs/`:

| Log file | Range $[z_{\mathrm{lo}}, z_{\mathrm{hi}}]$ | Exact effective pairs $\sum \lfloor (z^{11}-1)^{1/3}\rfloor$ | CRT steps | Exact tests | Solutions | Wall time |
|---|---|---:|---:|---:|---:|---:|
| `logs/chunk1_1_2000.log` | $[1, 2000]$ | $544{,}886{,}943{,}681{,}702$ | $345{,}913{,}461{,}456$ | $104{,}511{,}261$ | **$0$** | $137.738\text{ s}$ |
| `logs/chunk2_2001_3500.log` | $[2001, 3500]$ | $6{,}872{,}772{,}831{,}398{,}256$ | $2{,}657{,}026{,}868{,}518$ | $817{,}590{,}964$ | **$0$** | $932.236\text{ s}$ |
| `logs/chunk3_3501_4200.log` | $[3501, 4200]$ | $9{,}949{,}594{,}000{,}188{,}836$ | $3{,}911{,}462{,}093{,}060$ | $1{,}198{,}754{,}854$ | **$0$** | $714.397\text{ s}$ |
| `logs/chunk4_4201_4680.log` | $[4201, 4680]$ | $11{,}408{,}300{,}842{,}620{,}186$ | $4{,}436{,}538{,}602{,}598$ | $1{,}341{,}784{,}281$ | **$0$** | $727.405\text{ s}$ |
| `logs/chunk5_4681_5055.log` | $[4681, 5055]$ | $12{,}455{,}623{,}312{,}864{,}712$ | $4{,}822{,}960{,}358{,}328$ | $1{,}535{,}044{,}641$ | **$0$** | $720.375\text{ s}$ |
| **Total** | **$[1, 5055]$** | **$41{,}231{,}177{,}930{,}753{,}692$** | **$16{,}173{,}901{,}383{,}960$** | **$4{,}997{,}686{,}001$** | **$0$** | **$3{,}232.151\text{ s}$ ($53.87\text{ min}$)** |

Every chunk's logged `eff_pairs` matches the independent exact Python sum $\sum_{z=z_{\mathrm{lo}}}^{z_{\mathrm{hi}}} \lfloor (z^{11} - 1)^{1/3} \rfloor$ to the last integer. Note that $z = 1$ gives $x^2 + y^3 = 1$, which has no positive integer solutions (and contributes $0$ to `eff_pairs`).

## Verification & Self-Tests

- Compiles cleanly with `-Wall -Wextra -Werror` and passes UBSan+ASan (`-fsanitize=undefined,address`) `selftest` (checking $>128$-bit `u256` squares/non-squares, $13^2 + 7^3 = 2^9$, $2213459^2 + 1414^3 = 65^7$, $15312283^2 + 9262^3 = 113^7$, and $k = 11, z \le 150$).
- `python3 crosscheck_k11.py` (refusing `python -O`) passes all checks:
  - Exact brute-force Python match (both `eff_pairs` and solution set) on $k=5, z \in [1,35]$ (1 hit), $k=7, z \in [1,120]$ (2 hits: $65^7, 113^7$), $k=9, z \in [1,15]$ (1 hit: $2^9$), and $k=11, z \in [1,15]$ (0 hits).
  - Exact `eff_pairs` boundary verification across every CRT level and across the 128-bit overflow transition $z = 3183$ (128 bits) $\to z = 3184$ (129 bits), $z = 5040$ (136 bits), and $z = 6135$ (139 bits).
  - Subprocess `python3 -O crosscheck_k11.py` exits nonzero.
- Measured throughput benchmarks across 8-consecutive-$z$ windows up to $z = 6135$ are preserved in `k11_bench.log`.

## Replay Commands

```bash
bash replay.sh verify       # rebuild -O3 + UBSan, run selftest + crosscheck_k11.py + SHA256SUMS
bash replay.sh full 16      # re-execute all 5 chunks covering 1 <= z <= 5055 (~54 min on 16 threads)
```
