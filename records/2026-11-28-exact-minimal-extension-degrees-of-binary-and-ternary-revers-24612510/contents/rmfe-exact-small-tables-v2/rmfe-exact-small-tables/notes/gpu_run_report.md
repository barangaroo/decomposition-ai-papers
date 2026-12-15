# X-14 GPU Search Results: Exact `(7,14)_2` & Frontier SA Hunt

**Date:** 2026-11-27  
**Hardware:** Google Colab `Tesla T4` (15,360 MiB, compute cap 7.5; provisioned via `colab --config /tmp/x14_colab.json` and `/tmp/x14_colab_finish.json` after H100 `503 Service Unavailable` and A100/L4 `412 Allocation refused`)  
**Total GPU runtime:** ~22.1 min main campaign (`1,327.7s` in-VM) + ~3.7 min `(7,14)_2` continuation (`223.1s` in-VM), both strictly capped by `EXIT` traps (`colab stop -s x14gpu` / `x14fin`) — verified 0 orphaned sessions on teardown.  
**Files produced in `gpu/`:**
- `rmfe_exact_gpu.cu` — Exact symmetry-reduced CUDA solver (Frobenius canonicalization + register-only `CompactBasis` + gap-1 9-intersection algebraic reduction + exact host DFS rare buffer)
- `rmfe_sa_gpu.cu` — Massively parallel GPU Simulated Annealing hunter (uniform, polynomial, Artin–Schreier elliptic, and subfield-coset seeds; symmetric + asymmetric bilinear modes)
- `verify_witnesses.py` — Independent Python exhaustive $2^{2k}$-pair verifier (symmetric + asymmetric)
- `witnesses.json` — All verified witnesses with explicit `psi_basis`
- `gpu_run.log`, `gpu_summary.json`, `exact_7_14.ckpt`, `exact_7_14_part2.log`, `exact_7_14_part2.ckpt` — Full raw logs, structured summary, and both `(7,14)_2` partition checkpoints

---

## 1. Exact GPU Solver (`rmfe_exact_gpu.cu`)

### 1.1 Controls (3/3 PASS)

| Control | Parameters | Poly | Expected | Verdict | Elapsed (T4) | Triples | Rare (host DFS) | Witness |
|---|---|---|---|---|---:|---:|---:|---|
| Positive | `(5, 10)_2` | `0x409` | `EXISTS` | **`EXISTS`** | `0.00s` | `427,316` | `0` | `u=[1, 2, 377, 640, 961]` (1,024/1,024 pairs) |
| Negative | `(6, 12)_2` | `0x1053` | `IMPOSSIBLE` | **`EXHAUSTIVELY IMPOSSIBLE`** | `8.24s` | **`963,247,339`** | `2,604` | Independent GPU replay matches CPU Gate 0 `963,247,339` triples identically (2× faster than 18-core M-series CPU) |
| Positive (gap-1 path) | `(6, 13)_2` | `0x201b` | `EXISTS` | **`EXISTS`** | `0.02s` | `649,765` | `0` | `u=[1, 2, 42, 86, 1950, 6235]` (4,096/4,096 pairs) — directly exercises the `max_dimV = 7` gap-1 9-intersection codepath |

### 1.2 Exact `(7, 14)_2` over $\mathbb{F}_{2^{14}}$ (`poly = 0x402b`, $\dim V \le 7$)

- **Exact Frobenius representative count in $\mathbb{F}_{2^{14}} \setminus \{0,1\}$:** `1,180` (1,161 degree-14 orbits + 18 degree-7 subfield $\mathbb{F}_{128}$ orbits + 1 degree-2 subfield $\mathbb{F}_4$ orbit; total ordered Frobenius-canonical triples = `52,706,365,516`).
- **Algebraic reduction (100% exact, zero false negatives):**
  - Case 1 ($\dim V_3 = 6, \dim U_3 = 4$, >99.6% of triples): every remaining $u_j$ ($j \in \{4,5,6\}$) satisfies $\dim((V_3 + u_j U_3)/V_3) \le 1 \implies \dim\ker(x \mapsto u_j x \bmod V_3) \ge 3$, forcing $u_j \in \bigcup_{a \in \{1,u_1,1\oplus u_1\}} \bigcup_{b \in \{u_2,u_3,u_2\oplus u_3\}} a^{-1}(V_3 \cap (a b^{-1}) V_3)$. Candidate overflow (>64) falls back to the exact host-DFS rare buffer.
  - Case 2 ($\dim V_3 = 6, \dim U_3 = 3$): exact scan of $\bigcup_{a \in \{1,u_1,1\oplus u_1\}} a^{-1} V_3$ ($\le 192$ elements).
  - Case 3 ($\dim V_3 = 5, \dim U_3 = 4$): exact scan of $\bigcup_{a \in \mathrm{span}(1,u_1,u_2)\setminus\{0\}} a^{-1} V_3$ ($\le 217$ elements).
  - Case 4 ($\dim V_3 \le 4$ or $\dim V_3 = 5, \dim U_3 = 3$): exact recursive DFS on host via `d_rare` buffer.
- **100% Exhaustive Result (2 contiguous partitions, covering all 1,180/1,180 Frobenius reps):**
  - **Part 1 (`[0, 520)`, `gpu_run.log` + `exact_7_14.ckpt`):** `43,430,356,900` triples, `7,173` host-DFS rares, `702.55s` GPU time — **0 solutions**.
  - **Part 2 (`[520, 1180)`, `exact_7_14_part2.log` + `exact_7_14_part2.ckpt`):** `9,134,904,033` triples, `1,618` host-DFS rares, `164.86s` GPU time — **0 solutions**.
  - **Combined (`[0, 1180)` = 1,180 / 1,180 reps = 100.00% of $\mathbb{F}_{2^{14}}$):**
    - **Triples checked:** **`52,565,260,933`** (52.57 billion; remaining 0.27% of the `52,706,365,516` Frobenius-canonical ordered triples pruned at depth 2 by $V_2$ square-dependence).
    - **Rare host-DFS triples:** **`8,791`** (all checked exhaustively).
    - **Total GPU time:** **`867.41s`** (`14.46 min`) on a single Tesla T4 (~60.6M triples/sec).
    - **FINAL VERDICT:** **`(7, 14)_2` IS 100% EXHAUSTIVELY IMPOSSIBLE!** Therefore **$m_{\min}(7) \ge 15$** (and combined with `ag-and-theory`'s verified genus-3 `(7, 16)_2`, $m_{\min}(7) \in \{15, 16\}$).

*(Note: `gpu_summary.json` recorded `total_triples=11030729634` for Part 1 due to a regex matching the first `[batch]` line per 20-rep call; the authoritative sum of all 26 Part 1 `RESULT` lines in `gpu_run.log` is `43,430,356,900` triples / `7,173` rares, plus Part 2 `9,134,904,033` triples / `1,618` rares in `exact_7_14_part2.log` = `52,565,260,933` triples / `8,791` rares total.)*

---

## 2. Massively Parallel GPU Simulated Annealing (`rmfe_sa_gpu.cu`)

Each run splits chains evenly across 4 seed families (uniform random, polynomial subspace $\mathrm{span}(1, g, \dots, g^{k-1})$, Artin–Schreier elliptic curve $y^2 + y = x^3 + x$ over $\mathbb{F}_{2^m}$, and largest proper subfield cosets) with diverse temperature schedules and 2-cycle reheating.

| Run | Mode | Target | Poly | Chains | Steps/chain | Total Evals | Elapsed (T4) | Result | Best `(def, dimV)` (hits) |
|---|---|---|---|---:|---:|---:|---:|---|---|
| `ctrl_sym_5_10` | sym | `(5, 10)_2` | `0x409` | 16,384 | 20,000 | 0.33B | `0.09s` | **FOUND** | `u=[1,830,819,408,325]` (1,024/1,024 pairs) |
| `ctrl_sym_6_13` | sym | `(6, 13)_2` | `0x201b` | 32,768 | 40,000 | 1.31B | `0.64s` | **FOUND** | `u=[1,4307,5464,5409,3673,1234]` (4,096/4,096 pairs) |
| `sym_7_15_r1` | sym | `(7, 15)_2` | `0x8003` | 65,536 | 120,000 | 7.86B | `46.85s` | not found | `def=1, dimV=9` (15 hits; threshold `dimV <= 8`) |
| `sym_7_15_r2` | sym | `(7, 15)_2` | `0x8003` | 131,072 | 150,000 | 19.66B | `124.06s` | not found | `def=1, dimV=9` (27 hits; threshold `dimV <= 8`) |
| `sym_8_16_r1` | sym | `(8, 16)_2` | `0x1002d` | 65,536 | 100,000 | 6.55B | `57.80s` | not found | `def=2, dimV=10` (1 hit; threshold `dimV <= 8`) |
| `sym_8_17_r1` | sym | `(8, 17)_2` | `0x20009` | 65,536 | 120,000 | 7.86B | `74.15s` | not found | `def=2, dimV=11` (2 hits; threshold `dimV <= 9`) |
| `sym_8_18_r1` | sym | `(8, 18)_2` | `0x40081` | 65,536 | 120,000 | 7.86B | `77.12s` | not found | `def=2, dimV=12` (5 hits; threshold `dimV <= 10`) |
| `asym_7_15_r1` | asym | `(7, 15)_2` | `0x8003` | 65,536 | 100,000 | 6.55B | `62.84s` | not found | `def=3, dimV=11` (7 hits) |
| `asym_8_17_r1` | asym | `(8, 17)_2` | `0x20009` | 65,536 | 100,000 | 6.55B | `103.36s` | not found | `def=5, dimV=14` (1 hit) |

**Key empirical takeaway:** While GPU SA finds `(5,10)_2` in `0.09s` and `(6,13)_2` in `0.64s`, **62.9 billion** SA evaluations across `(7,15)_2`, `(8,16)_2`, `(8,17)_2`, `(8,18)_2` (both symmetric and asymmetric) found **zero** RMFEs beating the AG curve bound $m_{\mathrm{AG}}(k) = 2k + g_2(k) - 1$ (`16` for $k=7$, `19` for $k=8$). Notice the sharp structural pattern in symmetric SA near-misses:
- `(7, 15)_2` stalls at `def=1, dimV=9` (exact 1D gap to `m - k = 8`, consistent with $m_{\min}(7) = 16$).
- `(8, 16)_2`, `(8, 17)_2`, `(8, 18)_2` all stall at `def=2` (`dimV = m - 6`, consistent with $m_{\min}(8) = 19$ or $18$).

---

## 3. Verification Status

All 4 witnesses in `gpu/witnesses.json` (both exact and SA controls for `(5,10)_2` and `(6,13)_2`) passed `verify_witnesses.py` with explicit $\psi$ construction and exhaustive $2^{2k}$-pair verification (`1,024/1,024` and `4,096/4,096` pairs), both remotely on Colab and locally.
