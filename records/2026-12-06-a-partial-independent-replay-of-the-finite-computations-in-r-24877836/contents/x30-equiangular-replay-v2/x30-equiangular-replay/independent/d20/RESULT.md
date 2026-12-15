# Dimension 20 (arXiv:2611.34855v1, Section 4): what was re-verified

Rewritten 2026-11-28 after the referee pass (`00_INBOX/swarm-targets/scrutiny_2026-11-28_x30.md`). It replaces the earlier version, which reported Table 13 as re-checked when it was sampled and printed Table 12 without asserting it.

**Scope in one line:** every finite computation that the upper bound `N(20) <= 90` and the 90-line construction use is recomputed exhaustively in exact arithmetic; the prose arguments and two classical results are read or cited, not machine-checked.

## Run

```sh
python3 independent/d20/run_all.py
```

Needs Python 3.12 with `numpy`. Nothing is read from `upstream/`; a run writes no file. Last referee run: exit 0, seven scripts, 123.2 s on an Apple M5 Max.

## What the runner computes

| Script | Part of the paper | Result |
|---|---|---|
| `check_lower.py` | Section 4.6 | 276 Leech axes; nested sections of sizes (276, 176, 126, 90) and ranks (23, 22, 21, 20); the 90×90 Gram matrix is positive semidefinite of rank 20 (exact LDLᵀ and Bareiss); the stored `lines90_*.txt` equal the freshly built witness |
| `check_golay.py` | Section 4.4 (facts used) | `G24`: 4,096 words, weights 0, 8, 12, 16, 24; `S(5,8,24)`: all 42,504 five-sets covered once; the ten-entry partition table. The exclusion argument itself is prose |
| `check_niemeier20.py` | Sections 4.3.1–4.3.3, Table 11 | 20 lattice models from Cartan matrices with glue found by search and theta-series shell counts; 1,885 scalar profiles (1,464 by the envelope, 421 by refinement); every per-model count and maximum equals Table 11; largest bound 87 ≤ 90 (`A4^6`) |
| `check_rooted.py` | same, different method | direct global enumeration for `E8^3`, `D24`, `D16E8`: maxima 36, 31, 43, equal to Table 11 |
| `check_global_a4_6.py` | same, different method | global shell enumeration for `A4^6`: 540 profiles, 666 dominant markings, maximum 87 |
| `check_small2.py` | Section 4.3.4, Table 12 | `A2^12`: 3,840 profiles; `A3^8`: 1,256 profiles; all ≤ 90. The product bounds 5 (of 16 axes) and 8 (of 36 axes) are computed by exhaustive clique search. 14 of 15 Table 12 entries are asserted equal |
| `check_leech.py` | Section 4.5, Table 13 | 196,560 minimal vectors, 276 axes, all 2²³ words of the code `C`; `d1 = 100`, `d2 = 150`, `d3 ≥ 186` (655,776 lines of minimum words, smallest weight sum 744 > 740, no frame of four minimum words); Table 13 over all 2²³ lifts |

## Differences from the manuscript (none affects the bound)

- **Table 12, `A2^12` pattern `(24, 6^5)`:** our deletion order ends at 75, the table lists 65. The text does not fix the order; over all admissible orders the final value is 65 or 75. Both are ≤ 90.
- **Table 13:** cell `(8,3,0)` lists 112, 128, 144 and only 112 and 144 occur; cell `(11,3,1)` lists 112, 128, 144 and only 128 and 144 occur. The other 32 cells are equal. The paper says its rules "may overcount the possibilities".
- **Load-bearing prose:** without the product bound 8 the `A3^8` pattern `(64, 32)` ends at 91 under every deletion order (asserted), and the `A2^12` three-root case closes by `31·9 = 279 > 273 = 91·3`, which needs Lemma 4.3.

## Not covered

- Prose: Lemmas 1.2, 1.3, 4.2–4.8, 4.10, Proposition 4.9 and the `A1^24` exclusion argument of Section 4.4. Read (Lemmas 4.3, 4.4, 4.6, 4.7, 4.10 re-derived), not machine-checked.
- Cited: the Niemeier classification; transitivity of `Co_0` on norm-6 Leech vectors.
- `check_niemeier20.py` and `check_small2.py` implement the paper's own algorithm; only 4 of the 20 general models have a different-method cross-check.
