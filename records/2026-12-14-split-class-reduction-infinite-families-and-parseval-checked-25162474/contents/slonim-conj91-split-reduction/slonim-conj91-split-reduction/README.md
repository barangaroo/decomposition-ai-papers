# Split-Class Reduction, Infinite Families, and Parseval-Checked Verification ($3 \le m \le 13$) for Conjecture 9.1 of Slonim (2026) on $A_{m(m+1)/2}$ (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25162474. Preprint, not peer reviewed.

## What this archive contains

For $m \ge 3$, let $N_m = \binom{m+1}{2}$, $\rho_m = (m, m-1, \dots, 1) \vdash N_m$, and $S^{\rho_m}|_{A_{N_m}} \cong U^+ \oplus U^-$. Conjecture 9.1 of Slonim (arXiv:2612.02906v2, Section 9.2) asserts that each of $(U^+)^{\otimes 2}$, $(U^-)^{\otimes 2}$, and $U^+ \otimes U^-$ contains every nontrivial irreducible complex representation of $A_{N_m}$. This preprint does not prove Conjecture 9.1 for all $m$; instead, it establishes:

1. Explicit four-case closed-form multiplicity formulas on $A_{N_m}$ for $(U^+)^{\otimes 2}$, $(U^-)^{\otimes 2}$, and $U^+ \otimes U^-$ across all $m \ge 3$ assembling known alternating-group split-class identities (Bessenrodt--Kleshchev, Bessenrodt--Behns, Pak--Panova--Vallejo, Pak--Panova, Bessenrodt, Homma, and Bessenrodt--Bowman; Theorem 1), reducing Conjecture 9.1 for every nontrivial $\nu \vdash N_m$ to the strict inequality $g(\rho_m, \rho_m, \nu) > |\chi^\nu(h(\rho_m))|$ (Corollary 2).
2. Universal lower bounds $g(\rho_m, \rho_m, \rho_m) \ge 5$ and $g(\rho_m, \rho_m, \nu) \ge 2$ for nontrivial $\nu$ with $\nu_1 + \ell(\nu) \ge 2m$ (Theorem 5), combinatorial upper bounds on $|\chi^\nu(h(\rho_m))|$ via decreasing-length rim-hook removals (Theorem 6), unconditional proofs of Conjecture 9.1 for all $m \ge 3$ on all nontrivial partitions with $|\chi^\nu(h(\rho_m))| \le 1$ (including all nontrivial partitions for $3 \le m \le 6$ purely analytically), all nontrivial hook partitions $(N_m - b, 1^b)$ (combining an analytic proof for $m \ge 58$ with exact finite checks for $3 \le m \le 57$ and $58 \le m \le 71$), and all nontrivial partitions with $\ell(\nu) \le 4$ or $\nu_1 \le 4$ (Theorem 7), plus a Hook-Plus-Inner-Schur Factorization inequality (Lemma 8).
3. Exhaustive verification of Conjecture 9.1 for every nontrivial irreducible representation across all $3 \le m \le 13$ (up to $A_{91}$, $p(91) =$ 64,112,359 partitions at $m = 13$, 390,442 cumulative shapes with $|\chi^\nu(h(\rho_m))| \ge 2$ across $3 \le m \le 13$, including 299,426 at $m = 13$, with all 5,748,577 signed nonzero entries independently cross-checked in `verify/stress.py`; Computational result 9).
4. The uncovered boundary for $m \ge 14$, super-exponential growth of $\max_\nu |\chi^\nu(h(\rho_m))|$, and a conditional reduction to hook-wrapping containment `(B)` for all $m \ge 7$ (Proposition 10), with finite verification of `(B)` ($m = 3, 4, 5$) and strict outer-hook containment `(C)` (75 pairs, $6 \le n \le 10$; Computational observation 11).

| Path | Content |
|---|---|
| `paper/` | The preprint: Markdown source (`slonim-conj91-split-reduction.md`) and compiled PDF (`slonim-conj91-split-reduction.pdf`). |
| `verify/verify.py` | Main exact integer/rational verifier (pure Python 3.9+ stdlib, zero floats, `-B -I` compatible, refuses `-O`): checks Theorem 1 on $A_3, A_6, A_{10}$ and $m = 3..100$ parity, Theorems 5--6 witnesses and upper bounds, Theorem 7(2) nontrivial hooks (32,395 direct checks $3 \le m \le 57$ + 14 base cases $58 \le m \le 71$ & step inequality), identity (2) (535 checks) and Lemma 8 (144 checks), Parseval-checked exhaustive verification for nontrivial irreps across $3 \le m \le 13$ (390,442 cumulative shapes with $\lvert\chi\rvert \ge 2$, including 299,426 at $m = 13$), and `(B)`/$m=3..5$ + `(C)`/75 pairs. |
| `verify/stress.py` | Stress and mutation suite (pure Python 3.9+ stdlib, zero floats, `-B -I` compatible, refuses `-O`; imports `verify.py` for direct function tests and shared helpers while implementing independent from-scratch routines for key primitives): independent $A_6$ ($360$ permutations) conjugacy classes and $16$-dim polytabloid trace computation on $S^{(3,2,1)}$, brute-force Pieri ($m = 3..5$), column-height $\le 4$ SSYT witnesses ($m = 3, 4$), MN vs. Maya cross-checks ($m = 3..6$), exact $\mathbb{Q}(\sqrt{-231}, \sqrt{-35})$ check of Theorem 1 across all $408$ irreps of $A_{21}$ ($m = 6$, $\varepsilon_6 = -1$) on the $61$ $A_{21}$ classes ($59$ even $S_{21}$ cycle types) supporting $U^\pm$, independent from-scratch candidate generation and exact $g(\rho_m, \rho_m, \nu) \ge \mathrm{lb} > \lvert\chi\rvert$ checks across all $4$ ($m = 7$) and $48$ ($m = 8$) $\lvert\chi\rvert \ge 2$ shapes, independent row-length rim-hook addition generator matching all $5{,}748{,}577$ signed nonzero entries across $3 \le m \le 13$ via a strict 1-to-1 bijection, boundary/negative cases, and 19 live adversarial mutations (M1--M19, including a Parseval-preserving $m = 13$ signed-entry swap and a decoder-collision test at $m = 11$) with exact failure-reason assertions. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log (external online queries run on 2026-12-14; not offline-reproducible). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (code in `verify/`) and CC BY 4.0 (original text and logs). |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Expected output from `verify.py`:

```text
verified Theorem 1: exact A_3 (boundary fail, 3 irreps), A_6 (7 irreps, all nontrivial pos), A_10 (24 irreps, all nontrivial pos), and m=6/3..100 parity law
verified Theorems 5 & 6: Yamanouchi fillings (m=3..20), square-case betas (75 shapes, m=3..7), and exact H(3..13)
verified Theorem 7 & Lemma 8: nontrivial hook checks (32395 direct checks m=3..57 + 14 base cases m=58..71 & step inequality); hook identity (535) & inner-Schur factorization (144)
verified Computational result 9: Conjecture 9.1 certified for all nontrivial irreps across 3 <= m <= 13 (390442 cumulative shapes with |chi|>=2, Parseval exact)
verified Computational observation 11: Hook-wrapping (B) + Sym^2/Alt^2 verified for m=3,4,5 (partitions [11, 42, 176]); strict (C) verified on 75 pairs (n=6..10)
all verification checks completed with 0 failures (exact integer/rational arithmetic, zero floats).
```

Expected output from `stress.py`:

```text
verified independent A_6 (360 perms) conjugacy classes & 16-dim polytabloid trace check
verified independent brute-force Pieri (m=3..5), col<=4 SSYT witnesses (m=3,4), and MN vs Maya (m=3..6)
verified Theorem 1 over Q(sqrt(-231), sqrt(-35)) across 61 A_21 classes (59 S_21 types) for ALL 408 irreps of A_21 (m=6, eps_6=-1, g(rho_6^3)=24891165)
verified independent exact g(rho_m, rho_m, nu) >= lb > |chi| on all 4 (m=7, min margin 2892648) and 48 (m=8, min margin 1875920) |chi|>=2 shapes
verified independent row-length rim-hook generator matches all 5748577 signed nonzero entries across 3 <= m <= 13 (1-to-1 bijection)
verified boundaries (m=2 fail, all 4 residues mod 4, interior/high-Durfee vanishing, non-strict (C) counterexamples, alg_quad)
verified 19/19 adversarial mutation tests caught (M1..M19, exact intended failure reasons, incl. -O refusal, Parseval, swap, decoder collision, (B), hooks, and Pieri)
all stress checks completed: 19 mutations rejected, 0 failures (exact integer/rational arithmetic, zero floats).
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`; runtimes vary by hardware): `verify.py` 6.41 s (Python 3.12.13) / 10.03 s (Python 3.9.6); `stress.py` 31.02 s (Python 3.12.13) / 53.69 s (Python 3.9.6).

## What the programs do and do not check

All mathematical computations in `verify/` use exact integer and rational arithmetic with zero floating-point operations. Every summary line is printed only after assertions on the verified conditions and exact deterministic counts succeed, both scripts run cleanly under `python3 -B -I` (tested under Python 3.12.13 and macOS Python 3.9.6) and refuse `-O`, and all 19 live adversarial mutations in `stress.py` are asserted to fail with their exact intended error substrings. Full row-and-column character-table orthogonality checks in `verify.py` cover $m = 2, 3, 4$ ($A_3, A_6, A_{10}$); for the smallest $m \ge 3$ with $\varepsilon_m = -1$ ($m = 6$, $A_{21}$), `stress.py` verifies Theorem 1 and $\langle U^a, U^b \rangle_{A_{21}} = \delta_{ab}$ over $\mathbb{Q}(\sqrt{-231}, \sqrt{-35})$ across all $408$ irreps on the $61$-class ($59$ even $S_{21}$ cycle types) support of $U^\pm$, independently computes exact Kronecker coefficients $g(\rho_m, \rho_m, \nu)$ for all $|\chi| \ge 2$ shapes at $m = 7, 8$, and independently reproduces and matches all $5{,}748{,}577$ signed nonzero entries $\chi^\nu(h(\rho_m))$ across $3 \le m \le 13$. The scripts do not formally check the algebraic paper proofs (Theorems 1, 5, 6, 7, Lemmas 4, 8, Corollary 2, Proposition 10), do not verify Slonim's cyclic-submodule theorems (Theorem 3, imported from arXiv:2612.02906v2), do not run a full $408 \times 408$ orthogonality table check on $A_{21}$ or compute exact $g$ for $m \ge 9$, and do not check Conjecture 9.1 for $m \ge 14$ outside Theorem 7.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
